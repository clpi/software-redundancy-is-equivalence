# The paint

This record is the provenance of the first painted
color in this registry: one color, painted under
operation four of section 8.2 of the specification by
the witness measurement of the positive witness
record, on the joined edge of the grown graph, and
the three painted configurations and the fourth epoch
that the paint produces. Four states are kept
distinct: the specification is settled intent, this
record and the registry files are measured behavior
at the pins named, at exactly that strength.

## The cause, executed

The colored weight stood unmeasured through epoch
two because the colored measure was constant zero on
all eighteen registered configurations. The builder
of this append re-ran the measure from the
configuration content of every entry at the registry
head a4529276: the colored count is the number of
edges holding at least one color, and every edge of
every registered configuration carries an empty color
list, so the measure recomputes as zero on all
eighteen. The cause is in the construction, not in
the measure and not in the subject: the founding
builder entered every edge with no colors, and the
one witnessed join that grew the registry painted no
color, as its own record states. The measure itself
is not degenerate: the same recomputation over a
configuration with one painted edge reads one, with
every other measure unchanged, which the validator
of this append checks on the real painted entries
below.

## The painter and the color

A color is one painted fact on an edge, of four
fields (section 9.1 of the specification): the
painter, the kind, the mark, and the epoch at which
it was painted. The painter here is a measurement,
one of the painters the specification names: the
witness measurement of the positive witness record —
the direct comparison, at the extract pin
69ee40eb000f557e07dae548efa9a503703ecb35, of the two
definition texts of the records with identities
"def:cbor:uval" and "def:msgpack:uval", found byte
for byte equal. That measurement speaks about
exactly the two terms of the witnessed pair, and
about no other term. Its color:

- who: witness
- kind: measurement
- mark: equal
- epoch: 3

The mark is the measurement's own verdict in its own
vocabulary: the two texts are equal. No qualification
mark of section 9.2 is painted: no mark of intended
is derived here, from observation or from anything
else.

## The construction

One paint operation is applied to the one graph, in
its grown state: the joined edge — the one edge
holding both terms of the witnessed pair — takes the
color above. No term is admitted or removed, no edge
changes, no other color is painted, and painting
alters no measure but the colored count. Three
configurations of the painted graph are appended as
new entries, each the view of the painted grown graph
at its level, each edge whole:

- Level cbor, painted: 33 terms, 32 edges, excess 1,
  colored 1, 37 distinct symbols.
- Level msgpack, painted: 45 terms, 44 edges,
  excess 1, colored 1, 50 distinct symbols.
- Level all, painted: 321 terms, 320 edges, excess 1,
  colored 1, 329 distinct symbols.

The eighteen standing entries are not edited: each
gains only an epoch three provenance entry and an
epoch three color pair, by append. The registry now
holds 21 entries, 21 unique configurations by
content, and 4 epochs. Each painted configuration
differs from its grown counterpart in the colored
measure alone — the same terms, edges, excess, and
symbols, one colored edge in place of none. That
pairing is the design that identifies the weight,
and it is a property of the executed data, checked
by the validator.

## The solved fourth epoch

Epoch three is appended and solved over the twenty
one configurations by the standing objective and the
standing searched set (every scheme with each weight
from zero to nine inclusive, 100000 schemes,
exhaustive). Solved scheme, in the fixed measure
order (term count, edge count, excess, colored edge
count, distinct symbol count): weights 9, 2, 8, 6, 5.
Objective: 21 distinct colors, least gap 6. The
coloring is one to one on the registered set. The
unit founding scheme reads 20 distinct colors, least
gap 1, on this set.

## The colored weight, identified

The colored weight of the solved scheme is 6. It is
identified at two strengths, both executed:

- Inside the searched set, it is forced. The
  exhaustive search finds exactly one optimal scheme
  over the twenty one configurations — the solved
  scheme above — so every optimal scheme in the set
  carries colored weight 6. (Through epoch two, by
  contrast, the optimal schemes carried every value
  the least sum rule then minimised to zero, because
  no configuration varied the measure.)
- In the unbounded scheme space, it is separately
  identifiable, which the excess weight provably is
  not. Any scheme that gives the same colors as the
  solved scheme on this set agrees with it on the
  colored weight: a painted configuration and its
  grown counterpart differ only in the colored
  measure, by one, so the difference of their colors
  under any scheme is that scheme's colored weight
  times one — and the solved colors of each pair
  differ by exactly 6, as the validator recomputes.
  No alias scheme can move the colored weight and
  keep the colors, because there is no identity among
  the measures for it to hide in: the pairs exhibit
  the colored measure varying with every other
  measure fixed.

The cell therefore moves from unmeasured to
measured: colored weight 6, at the strength above —
the weight of the epoch three solved scheme, over
the twenty one registered configurations, in the
searched set of the standing objective.

## Validation

This change touches registry data, prose, and the
two Python scaffolding files beside the data (the
paint builder and its validator); no Lean file
changes. The independent validator of this append
was run over the appended registry: it recomputes
every measure from the configuration content of all
twenty one entries, recomputes every recorded color
under all four epochs, checks uniqueness by content
at twenty one of twenty one, checks the paint form
(exactly three painted entries, exactly one painted
edge in each, that edge holding exactly the two
terms of the witnessed pair and the one named color,
each painted entry differing from its grown
counterpart in that color alone), re-solves epoch
three by the same exhaustive search and counts the
optimal schemes, and checks that the painted minus
grown color equals the colored weight on all three
pairs: 12 of 12 checks pass. The ground of the paint
— the byte for byte equality of the two definition
texts at the extract pin — stands on the positive
witness record's validator, re-run in full at the
witness execution of 2026-11-29 (17 of 17 checks
pass at pin de7adecc, which reproduced the landed
figures of this registry exactly); this append's
validator checks the paint against the registry
content, and does not re-read the library sources.
The cold Lean gate of the repo was also run at the
landing pin, since the tree carries it, and passes;
no theorem state changes by this landing.
