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

## Priority 2 — Chapter 6: Relaxed Almost-Prime (adjacent)

Article: `articles/chapter6/relaxed-almost-prime.md`

First-pass inventory (needs refinement to exact theorem/lemma objects):

| Article section | Property / obligation | Lean status | Notes |
|---|---|---|---|
| §2 | Relaxed candidate weight / setup definitions | pending | Definitions first; should mirror article notation carefully. |
| §3 | Relaxed positivity implies prime-plus-almost-prime production | pending | Finite/logical implication target once definitions exist. |
| §4 | Exact divisor local factor and boundary remainder | pending | Finite arithmetic/combinatorial identity target. |
| §5 | Shifted divisor discrepancy | pending/conditional | Split exact finite identities from asymptotic/estimate inputs. |
| §6 | Exact bilinear character decomposition | pending | Algebraic decomposition target; verify finite hypotheses explicitly. |
| §7 | Refuted route: scalar-density Type-II orthogonality | n/a (negative result) | Do not prove as positive theorem; record as refuted route/boundary note. |
| §8 | Correct remaining program | open/conditional | Program/obligations, not theorem claims. |
| §9 | Claim boundary | n/a | Must remain explicit in Lean coverage. |

## Priority 2 — Chapter 6: Other articles

- `articles/chapter6/draft-continuous-divisor-sieve.md`: draft; inventory pending after stable claim extraction.

## Priority 2 — Chapter 7: Survival Frontiers

Article: `articles/chapter7/survival-frontiers.md` (detailed companion: `survival-frontiers-detailed.md`)

First-pass inventory (model/probability claims; classify finite vs analytic/probabilistic assumptions explicitly):

| Article section | Property / obligation | Lean status | Notes |
|---|---|---|---|
| §2 | Companion model definitions/notation | pending | Lean definitions needed before theorems. |
| §3.1 | Global persistence independent of allocation | pending | Finite/product argument candidate. |
| §3.2 | Local destruction relative to random | pending | Define hazard/targeting terms precisely. |
| §3.3 | General cumulative local-hazard law | pending | Finite/cohort law candidate; check assumptions. |
| §3.4 | Every fixed finite worsening factor survives | pending | Asymptotic/product-threshold statement; separate finite lemmas. |
| §3.5 | Logarithmically growing worsening has two thresholds | pending/conditional | Needs explicit asymptotic assumptions. |
| §3.6 | Relative-to-random phase diagram | pending/conditional | Derived from previous laws; not a separate primitive proof target. |
| §4.1-4.5 | Adversarial/random absolute-share boundaries/phase diagram | pending | Mix of finite and asymptotic claims. |
| §4.6-4.7 | Percentage-specification caveats | n/a (conceptual) | Boundary/definition guidance, not theorem. |
| §5 | Protective-parent allocation results | pending | Several finite/allocation lemmas; map individually. |
| §6 | Allocation mechanisms and local damage | pending | Definitions + finite hazard comparisons. |
| §7 | Exact-quota companion processes / logarithmic skew frontier | pending/conditional | CRT/quota model plus asymptotic frontier. |
| §8 | Relation to real sieve (empirical) | n/a (empirical) | Keep empirical; do not convert to theorem claim. |
| §9-11 | Limitations/future work | n/a | Not proof targets. |
| Appendix A | Selected proof records | pending | Good source for finite Lean theorem candidates. |

Draft: `articles/chapter7/draft-batched-twin-survival.md` — inventory pending after stable claim extraction.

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
