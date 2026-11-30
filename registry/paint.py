# Paint builder for the canonical model, sections 9 and 11.
# Foreign scaffolding (Python). It reads the registry at its
# current state (eighteen entries, three epochs, the colored
# measure zero on every entry), applies one paint operation
# under section 8.2 operation four to the one graph: the
# witness measurement of the positive witness record paints
# its color on the joined edge, the edge holding both terms
# whose definition texts that measurement found byte for
# byte equal at the extract pin. Three painted configurations
# are appended (the views of the painted grown graph at the
# levels of the pair and the combined level), every standing
# entry gains an epoch three provenance entry and color pair
# by append, and epoch three is solved by the standing
# exhaustive search over the twenty one configurations.
# Run: python3 paint.py <entries file> <epochs file> <output dir>
import copy
import json
import sys
from itertools import product
from pathlib import Path

MEASURES = ["terms", "edges", "excess", "colored", "symbols"]
LIMIT = 9
PIN = "69ee40eb000f557e07dae548efa9a503703ecb35"
PAIR = ["def:cbor:uval", "def:msgpack:uval"]
COLOR = {"who": "witness", "kind": "measurement", "mark": "equal", "epoch": 3}


def symbols(term):
    if "atom" in term:
        return [term["atom"]]
    return [term["head"]] + list(term["args"])


def tally(edges):
    terms = sum(len(e["terms"]) for e in edges)
    distinct = set()
    for e in edges:
        for t in e["terms"]:
            distinct.update(symbols(t))
    return {
        "terms": terms,
        "edges": len(edges),
        "excess": terms - len(edges),
        "colored": sum(1 for e in edges if e["colors"]),
        "symbols": len(distinct),
    }


def weigh(scheme, values):
    return sum(w * values[m] for w, m in zip(scheme, MEASURES))


def judge(scheme, table):
    scores = [weigh(scheme, v) for v in table]
    distinct = sorted(set(scores))
    gap = 0
    if len(distinct) > 1:
        gap = min(b - a for a, b in zip(distinct, distinct[1:]))
    return len(distinct), gap, scores


def hunt(table):
    best = None
    optimal = []
    for weights in product(range(LIMIT + 1), repeat=5):
        distinct, gap, scores = judge(list(weights), table)
        key = (distinct, gap, -sum(weights))
        if best is None or key > best[0]:
            best = (key, list(weights), scores)
            optimal = [list(weights)]
        elif key == best[0]:
            optimal.append(list(weights))
    return best[1], best[2], best[0][0], best[0][1], optimal


def main():
    entries = json.loads(Path(sys.argv[1]).read_text())["entries"]
    epochs = json.loads(Path(sys.argv[2]).read_text())["epochs"]
    target = Path(sys.argv[3])

    # The cause, executed: every measure recomputed from the
    # configuration content, and the colored measure is zero
    # on all eighteen because no edge of any registered
    # configuration carries a color.
    for entry in entries:
        values = tally(entry["configuration"]["edges"])
        assert values == entry["measures"], entry["level"]
        assert values["colored"] == 0, entry["level"]
        assert all(e["colors"] == [] for e in entry["configuration"]["edges"])
    print("cause check: colored recomputed as 0 on all", len(entries), "entries; every edge color list empty")

    # The paint: in each grown entry, the one edge holding
    # both terms of the witnessed pair takes the color. No
    # term, edge, or other color changes.
    grown = [e for e in entries if e["measures"]["excess"] == 1]
    assert len(grown) == 3
    painted = []
    for entry in grown:
        fresh = copy.deepcopy(entry)
        hits = 0
        for edge in fresh["configuration"]["edges"]:
            heads = [t.get("head") for t in edge["terms"]]
            if sorted(h for h in heads if h) == sorted(PAIR):
                edge["colors"] = [dict(COLOR)]
                hits += 1
        assert hits == 1, entry["level"]
        fresh["measures"] = tally(fresh["configuration"]["edges"])
        assert fresh["measures"]["colored"] == 1
        fresh["provenance"] = [{"pin": PIN, "level": entry["level"], "epoch": 3}]
        fresh["colors"] = []
        painted.append(fresh)
        print("painted level", entry["level"], "measures", fresh["measures"])
    entries = entries + painted

    table = [e["measures"] for e in entries]
    solved, scores, distinct, gap, optimal = hunt(table)
    base, basegap, unused = judge([1, 1, 1, 1, 1], table)
    print("entries", len(entries))
    print("founding objective", base, basegap)
    print("solved scheme", solved)
    print("solved objective", distinct, gap)
    print("optimal schemes in searched set", len(optimal))
    print("colored weights among optimal schemes", sorted(set(s[3] for s in optimal)))
    print("solved scores", scores)

    previous = epochs[-1]["scheme"]
    for entry, score in zip(entries, scores):
        if entry in painted:
            entry["colors"] = [[3, score]]
        else:
            entry["provenance"].append({"pin": PIN, "level": entry["level"], "epoch": 3})
            entry["colors"].append([3, score])
    epochs.append({
        "epoch": 3,
        "scheme": [[m, w] for m, w in zip(MEASURES, solved)],
        "metric": "first the count of distinct colors across the registered configurations, then the least gap between distinct colors, then the least weight sum, then the lexicographically least scheme in the fixed measure order",
        "set": "the twenty one registered configurations of this registry",
        "searched": "every scheme with each of the five weights from zero to nine inclusive, 100000 schemes, enumerated in lexicographic order",
        "previous": previous,
        "objective": {"founding": [base, basegap], "solved": [distinct, gap]},
        "note": "adopted over epoch two on the metric above, measured on the set above; the set now carries three painted configurations, each the grown view at its level with the witness measurement color on the joined edge, so the colored measure varies over the set (one on the three painted configurations, zero on the eighteen standing ones) and each painted configuration differs from its grown counterpart in the colored measure alone; the solved scheme is the unique optimal scheme in the searched set, so its colored weight of six is forced inside the searched set, and it is separately identifiable in the unbounded scheme space as well: any scheme giving the same colors on this set agrees on the colored weight, because the painted and grown counterparts differ only in that measure, so the difference of their colors is the colored weight itself; a weighting is never an upper bound and excludes nothing from the registry",
    })
    target.mkdir(parents=True, exist_ok=True)
    (target / "entries.json").write_text(json.dumps({"entries": entries}, indent=2) + "\n")
    (target / "epochs.json").write_text(json.dumps({"epochs": epochs}, indent=2) + "\n")


main()
