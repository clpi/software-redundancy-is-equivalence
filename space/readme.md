# The approach space register

This directory is the register of the approach space
specified in `space.md`, built by the discipline of the
registry in `registry/` and of section 11 of `spec.md`.
Four states are kept distinct: `space.md` is settled
intent, a proposed reading or verdict here is proposed
semantics at exactly that strength, the files here are
the register's implemented form, and what the validator
checks at the landed pin is verified behavior of the
register's form only — no reading's truth is verified by
the validator; each reading stands at the strength of
the record and pin it cites.

## Form

- `entries.json` holds the axis list, one entry per
  approach (its family, its contract, and exactly one
  reading per axis — a measured value with its record
  and pin, a proposed reading, or an explicit unmeasured
  mark), and the verdict list. Entries and verdicts are
  appended, never edited, never removed.
- `epochs.json` holds the weighting epochs in append
  order. Epoch zero is the founding epoch: no weighting,
  the frontier alone. An adopted epoch names its metric,
  its instance set, its searched space, and both
  schemes, as section 11.3 of `spec.md` requires. A
  weighting excludes nothing from the space.
- `build.py` is the validator: foreign scaffolding in
  Python, beside the data, so the check can be repeated.
  It validates form and discipline only — completeness
  of every reading vector, provenance on every measured
  reading, contract and pin on every measured verdict,
  epoch form — and prints the counts. Run it with
  `python3 build.py` in this directory.

## Counts at founding

As the validator prints them at the founding landing:
28 axes, 18 entries, 504 readings, 30 measured readings,
474 explicit unmeasured marks, 9 verdicts (8 measured,
1 proposed), 2 epochs. The full census, the families,
and what stands unmeasured across the whole space are
stated in `space.md` section 8.

## Counts after the dominance measurement append

Appended 2026-11-29 (record:
~/workspace/research/dominance-measurement-2026-11-29.md;
executed pin 91d396df of the reversible home): 18 new
entry versions and 6 measured verdicts. The validator now
prints: 28 axes, 18 entries (36 versions), 504 readings
over the latest versions, 83 measured readings, 5 proposed
readings, 416 unmeasured marks — each remaining mark
naming its exact blocker — 15 verdicts (14 measured,
1 proposed), 2 epochs. Axes carrying at least one measured
reading: 11 of 28. The validator's counting reads entry
versions by position, as section 6.1 of `space.md`
defines; on the founding file it prints the founding
counts unchanged.

## What is not entered, by rule

- The named gaps of `space.md` section 5 (workspacing,
  payoff) appear in no reading, epoch, or verdict; the
  validator fails if one does.
- No reading is entered from a suspended ranking: the
  candidate space round two ranking, suspended as
  steering input in its home record, contributes no
  reading and no verdict here.
- No speed reading is entered anywhere at founding: no
  timed run under any of these contracts stands in the
  cited records, so the speed axis carries unmeasured
  marks throughout, printed, not filled.

## Counts after the round 17 setup append

Appended 2026-12-01 (record:
~/workspace/research/round17-lane5-dominance-spaces-2026-12-01.md):
18 new entry versions carrying one new measured reading
each, on the setup axis, counted from the per approach
manifests landed in space/manifests.json at 216840ea
(each manifest read whole: 1 pinned external input, the
interpreter pin). No other reading changed. Counts over
the latest versions: 28 axes, 18 entries (54 versions),
504 readings, 101 measured, 5 proposed, 398 unmeasured;
axes carrying at least one measured reading: 12 of 28.
