# Article-First Lean Property Coverage

First-pass inventory for the goal: **Lean-proof all properties, prioritizing
properties required by or related to articles**.

Status legend:
- `checked` — Lean declaration exists and is checked.
- `partial` — some Lean declarations exist; article/model bridge incomplete.
- `pending` — no Lean proof yet.
- `conditional` — depends on explicit external input.
- `open` — article states estimate/open problem; not a theorem target.

This is an inventory document, not proof of article completion.

## Priority 1 — Chapter 6: Gap Dynamics

Article: `articles/chapter6/gap-dynamics.md`
Ticket: `tickets/active/lean-gap-dynamics-foundations-2026-12-07.md`
Coverage: `lean/GapDynamicsCoverage.md`

| Article section | Property / obligation | Lean status | Notes / Lean reference |
|---|---|---|---|
| §3.1 | Accepted residues / 2-gap starts, CRT global count | pending | Finite CRT/count bridge still needed. |
| §3.2 | Exact copy-index law (2 destroyed, r-2 survive, finite bound) | partial | Nat-index finite law checked in `TwoGapCopyFilters.lean`; actual expansion/cyclic bridge pending (`CopyGapSurvival.lean` partial). |
| §3.3 | Batched survival / no new 2-gaps | partial/pending | Linear no-new-2-gap adjacency checked (`GapFilterAdjacency.lean`); CRT/lift/actual sieve bridge pending. |
| §3.4 | (2,4,2) cluster count | pending | Needs endpoint classes, base wheel, merge exclusions, recurrence. |
| §3.5 | Rotation invariance | partial | `RotationInvariance.lean` checked for list-count model; Scala/sieve refinement bridge pending. |
| §3.6 | Absence stability | partial | `AbsenceStability.lean` checked abstract model; actual prime-filter realization pending. |
| §4.1 | Safe-window primality | pending | Needs small-divisor/installed-prime/bounds bridge. |
| §4.2 | Isolation + destruction-count bound | partial | `TwoGapIsolation.lean` arithmetic/counting checked; actual population/window/transition identification pending. |
| §4.3 | Exact accepted local strikes | pending | Local strike-cardinality/window conventions pending. |
| §4.4 | Local survivor threshold | pending/conditional | Conditional finite accounting; no unconditional abundance claim. |
| §5.1-5.2 | Weighted conservation / terminal criterion | pending | Finite recurrence/telescoping/weights/CS argument pending. |
| §6 / App. C | Capacity exhaustion algebra | pending | Finite envelope algebra pending; PNT/Mertens inputs external. |
| §7 | Exact filter-seven localization | pending | Ordered residues/discrepancy range/interval decomposition pending. |
| §8 | Discrepancy / collision-energy estimates | open/conditional | Keep estimates open; formalize only stated conditional reductions. |
| §9 | Copy-block energy bridge | pending | Histogram/energy/collision identities pending. |
| §10-11 | Route classification / almost-prime program | open/conditional | Preserve external hypotheses and open-status claims. |

## Priority 2 — Chapter 6: Sieve Sequence (adjacent)

Article: `articles/chapter6/sieve-sequence.md` (detailed companion: `sieve-sequence-detailed.md`)

First-pass mapping (Scala references to refine against article evidence map / OBJECTS.md):

| Article section | Property / obligation | Lean status | Scala/Stainless reference (initial) |
|---|---|---|---|
| §3.1 | Accepted values / completeness / membership-exclusion | pending | `v1.chapter6.sieve.seq.SpecSieveSequence`, `CycleIntegralProperties` |
| §3.2 | Strict increase | pending | `SpecSieveSequence` ordering/strict-increase lemmas |
| §4.1 | Canonical block shift | pending | `SieveSequenceNextLevel`, `SpecSieveSeqPeriodProperties` |
| §4.2 | Gap-cycle reconstruction | pending | `SieveSequenceNextLevel`, `GapCycle` / cycle-gap reconstruction lemmas |
| §4.3 | Repetition invariance | pending | list/cycle repetition properties (`ListRepeatProperties`, repeated-cycle lemmas) |
| §5.1 | Exact survivor count | pending | `SpecSieveSeqSurvivorCountProperties`, `CycleIntegralFilterProperties`, `SieveUtils` |
| §5.2.1 | Two forbidden lift offsets distinct | pending | `SpecSieveSeqTwoGapProperties.assertForbiddenLiftOffsetsDistinct` |
| §5.2.2 | Exactly two lifted copies destroyed | pending | `SpecSieveSeqTwoGapProperties.assertExactlyTwoDestroyedCopies` |
| §5.2.3 | Exactly p-2 lifted copies keep both endpoints | pending | `SpecSieveSeqTwoGapProperties.assertExactlyHeadMinusTwoCopiesSurvive` |
| §5.3 | Copy-or-merge gap dynamics | partial | Lean abstract model: `PrimeNumbers.AbsenceStability`; Scala-side gap dynamics/copy-merge facts; actual sieve transition bridge pending |
| §5.4 | Filtering repeated cycle preserves semantic result | pending | `CycleIntegralFilterProperties` / spec-cycle equivalence lemmas |
| §6.1 | Square-bound successor primality | pending | `SpecSieveSeqHeadIsPrime` |
| §6.2 | First successor is next prime | pending | `SpecSieveSeqHeadIsPrime.assertApplyOneEqualsNextPrime` (and related head-is-prime lemmas) |
| §6.3 | Semantic pipeline agreement | pending | `SpecSieveSeqNextProperties` / `SpecDerivedSieveSequence.assertNextPipelineGapsIsNextRotatedGaps` |
| §6.4 | Conditional next-cycle reconstruction | pending | `SpecSieveSeqNextProperties`, `SpecSieveSeqPeriodProperties` |
| §7 | Proof boundary items | pending/open | must mirror article boundary honestly; do not promote boundary items to checked claims |

## Priority 2 — Chapter 6: Other articles

- `articles/chapter6/relaxed-almost-prime.md`: inventory pending.
- `articles/chapter6/draft-continuous-divisor-sieve.md`: draft; inventory pending after stable claim extraction.

## Priority 2 — Chapter 7

- `articles/chapter7/survival-frontiers.md`: inventory pending.
- `articles/chapter7/survival-frontiers-detailed.md`: inventory pending.
- `articles/chapter7/draft-batched-twin-survival.md`: draft; inventory pending.

## Priority 2 — Chapters 2-5

- `articles/chapter2/modulo.md`: inventory pending (likely maps to Chapter 2 Div/Mod Scala properties).
- `articles/chapter3/list.md`: inventory pending.
- `articles/chapter4/cycle.md`, `integral-cycle.md`, `integral.md`: inventory pending.
- `articles/chapter5/euclid-theorem.md`: inventory pending.

## Next Inventory Pass

1. Fill Chapter 6 `sieve-sequence.md` rows with exact Scala object/method names from `OBJECTS.md` and article evidence map.
2. Inventory `relaxed-almost-prime.md` and Chapter 7 survival-frontiers articles.
3. Inventory Chapters 2-5 article-required properties (foundational dependencies).
4. Convert each `pending/partial` row into a ticketed Lean target with explicit validation command.
