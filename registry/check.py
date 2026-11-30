# Independent validator for the paint append, in the pattern
# of the validation record. Foreign scaffolding (Python).
# It recomputes every measure from the configuration content
# of all twenty one entries, recomputes every recorded color
# under all four epochs, checks uniqueness by content, checks
# the paint (exactly three painted entries, exactly one
# painted edge in each, that edge holding exactly the two
# terms of the witnessed pair and the one named color, and
# each painted entry differing from its grown counterpart in
# that color alone), and re-solves epoch three by the same
# exhaustive search, counting every optimal scheme.
# Run: python3 check.py <entries file> <epochs file>
import json
import sys
from itertools import product
from pathlib import Path

MEASURES = ["terms", "edges", "excess", "colored", "symbols"]
PAIR = ["def:cbor:uval", "def:msgpack:uval"]
COLOR = {"who": "witness", "kind": "measurement", "mark": "equal", "epoch": 3}
checks = []


def note(ok, name):
    checks.append((ok, name))
    print(("PASS" if ok else "FAIL"), name)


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


def score(scheme, values):
    return sum(w * values[m] for w, m in zip(scheme, MEASURES))


def main():
    entries = json.loads(Path(sys.argv[1]).read_text())["entries"]
    epochs = json.loads(Path(sys.argv[2]).read_text())["epochs"]
    schemes = [[w for m, w in e["scheme"]] for e in epochs]

    note(len(entries) == 21, "twenty one entries")
    note(len(epochs) == 4, "four epochs")
    note(all(tally(e["configuration"]["edges"]) == e["measures"] for e in entries),
         "every measure recomputed from content")
    note(all(e["measures"]["colored"] == 0 for e in entries[:18]),
         "colored zero on the eighteen standing entries")
    note(all(e["measures"]["colored"] == 1 for e in entries[18:]),
         "colored one on the three painted entries")

    ok = True
    for e in entries:
        last = -1
        for pair in e["colors"]:
            if pair[0] <= last or pair[0] >= len(epochs):
                ok = False
            last = pair[0]
            if pair[1] != score(schemes[pair[0]], e["measures"]):
                ok = False
    note(ok, "every recorded color recomputed under its epoch scheme")

    seen = set()
    for e in entries:
        seen.add(json.dumps(e["configuration"], sort_keys=True))
    note(len(seen) == 21, "uniqueness by content, twenty one of twenty one")

    painted = entries[18:]
    grown = entries[15:18]
    ok = True
    for p, g in zip(painted, grown):
        if p["level"] != g["level"]:
            ok = False
        diffs = 0
        for pe, ge in zip(p["configuration"]["edges"], g["configuration"]["edges"]):
            if pe["terms"] != ge["terms"]:
                ok = False
            if pe["colors"] != ge["colors"]:
                diffs += 1
                heads = sorted(t.get("head") for t in pe["terms"] if t.get("head"))
                if heads != sorted(PAIR) or pe["colors"] != [COLOR] or ge["colors"] != []:
                    ok = False
        if diffs != 1:
            ok = False
        rest = {k: v for k, v in p["measures"].items() if k != "colored"}
        want = {k: v for k, v in g["measures"].items() if k != "colored"}
        if rest != want:
            ok = False
    note(ok, "paint form: one color, on the joined edge alone, nothing else changed")

    table = [e["measures"] for e in entries]
    best = None
    optimal = []
    for weights in product(range(10), repeat=5):
        scores = [score(list(weights), v) for v in table]
        distinct = sorted(set(scores))
        gap = min((b - a for a, b in zip(distinct, distinct[1:])), default=0)
        key = (len(distinct), gap, -sum(weights))
        if best is None or key > best:
            best = key
            optimal = [list(weights)]
        elif key == best:
            optimal.append(list(weights))
    note(optimal == [schemes[3]], "epoch three solve reproduced, unique optimal scheme")
    note(best == (21, 6, -30), "epoch three objective: 21 distinct, least gap 6, weight sum 30")
    note(schemes[3][3] == 6, "colored weight is 6 in the solved scheme")
    ok = True
    for p, g in zip(painted, grown):
        ps = score(schemes[3], p["measures"])
        gs = score(schemes[3], g["measures"])
        if ps - gs != schemes[3][3]:
            ok = False
    note(ok, "painted minus grown color equals the colored weight on all three pairs")

    failed = [n for ok2, n in checks if not ok2]
    print("checks", len(checks) - len(failed), "of", len(checks), "pass")
    if failed:
        sys.exit(1)


main()
