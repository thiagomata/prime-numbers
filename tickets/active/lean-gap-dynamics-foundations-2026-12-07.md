# Lean Foundations for Gap Dynamics

**Created:** 2026-12-07
**Updated:** 2026-12-09
**Status:** In progress

## START HERE

User resumed proof development after commit4fe18edb and draft PR67. Baseline51
build is green. Current micro-goal: specialize the checked actual linear
filtering criterion to divisibility, then connect it with copy-phase counts.
Keep cyclic/expansion realization and CRT/global-count obligations explicit.

## Goal

Develop a readable checked dependency closure for Gap Dynamics, distinguishing
article claims, supporting lemmas, model/sieve bridges, external inputs and open
estimates. Do not equate helper counts with article completion. Keep article
Markdown/LaTeX/PDF updates deferred until the later combined publication batch.

## Strategy

Inventory all numbered claims and appendices. Verify the finite arithmetic
spine first: copy-index phases/counts/slice bound, CRT global/batched counts,
cluster count and square-safe certification. Then tackle weighted conservation,
finite energy bounds and exact filter-seven localization, retaining analytic
input hypotheses honestly. Evaluate pinned Mathlib v4.19.0 rather than rebuild
CRT, ZMod, finite sets, primes or real arithmetic from scratch. No dependency
change before a separate exact reviewed proposal and green34-proof baseline.
One declaration per direct/full green cycle. Human clarity takes priority.

## Related Tickets

- [Lean pilot](../done/lean-math-articles-pilot-2026-12-07.md): pinned Lean4.19.
- [Readable code](../done/lean-readability-first-2026-12-07.md): durable conventions.
- [Matching batch](../done/lean-close-pair-matching-attrition-2026-12-07.md): current
  34 checked declarations; matching work is no longer the next target.
- [Deferred Scala representations](add-draft-scala-three-representations-2026-08-03.md):
  earlier finite CRT plans; read current lemmas before duplicating them.
- [Sieve proof](sieve-sequence-proof.md): maintained sequence implementation.

## Current State

Baseline is green on current HEAD (`just verify-lean` with isolated elan:
`ELAN_HOME=/private/tmp/prime-lean-elan`). Current source has 79 checked
`theorem` declarations (`grep -R "^theorem " lean/PrimeNumbers | wc -l`).
`CopyGapSurvival.lean` includes the concrete internal-family discharge:
`concrete_expansion_of_internal_two_gap_has_filter_minus_two_surviving_starts`.

Cyclic boundary case is now discharged by small lemmas:
`cyclicBoundaryCopyRightEndpointMatchesShiftedLeftEndpoint` (endpoint arithmetic),
`rangeDecompositionAroundTwoConsecutiveCopies` (range split),
`twoConsecutiveCopyBlocksAreAdjacentInExpansion` (adjacent blocks infix in flatten),
`cyclicBoundaryTwoGapCopyOccursInConcreteExpansion` (boundary occurrence),
`everyCopiedBoundaryGapOccursInConcreteExpansion` (complete-run occurrence),
`concrete_expansion_of_cyclic_boundary_two_gap_has_filter_minus_two_surviving_starts`
(premise-based count), and
`concrete_expansion_of_cyclic_boundary_two_gap_has_filter_minus_two_surviving_starts_from_source_boundary`
(composed count from source boundary premise). The boundary case uses an
augmented expansion with `nextFilter + 1` blocks.

The unified occurrence statement
`cyclic_two_gap_copy_occurs_in_concrete_expansion` now covers both families with
one explicit source premise: either the start is internal
(`gapStart ∈ linearTwoGapStarts originalValues`) or it is the last value with the
wrapping condition `last + 2 = first + oldPeriod`. The start window is explicit:
`copyIndex + 1 < numberOfCopies` ensures the right endpoint of a boundary pair
lies in the next copy block.

Remaining gap for §3.2: the explicit start-window restriction is now expressed
by the `copyIndex + 1 < numberOfCopies` hypothesis rather than a separate
windowed Finset; decide whether the article needs a separate windowed statement
or whether this hypothesis suffices.

§3.1 has started in `GlobalGapCount.lean` with four checked building blocks:
`odd_endpoint_residue_count_in_one_period` (exactly `period - 2` residues keep
both endpoints indivisible for any modulus greater than two),
`odd_prime_two_gap_start_residue_count` (odd prime factor count),
`two_two_gap_start_residue_count` (factor two contributes one class), and
`two_gap_start_residue_count_multiplies` (two-factor CRT multiplicativity via
the `ZMod.chineseRemainder` ring equivalence). Remaining: induction over the
prime list/primorial, the empty odd-prime product, and the bridge from the
actual accepted-values list to the coprime-residue count. No source-sieve Scala
refinement or full article verification is claimed.

## Article Dependency Plan

- §3.2: explicit left/right copy phases, distinctness, exactly two strikes in
  a complete run, r−2 survivors, and finite-run at-most2*ceil(L/r) bound.
- §3.1: coprime accepted residues ↔ cyclic two-gap starts, primewise allowed
  count, CRT bijection and product cardinality, including empty odd-prime case.
- §3.3: batch CRT count, injective lifts and no newly created two-gaps.
- §3.4: four distinct cluster endpoint classes, base wheel, no creation of2/4
  gaps under merging, recurrence and product; do not silently assume these bridges.
- §§3.5/3.6/4.2: reuse checked rotation/absence/isolation; retain missing actual
  sieve realization/eligibility bridges as separate obligations.
- §§4.1/4.3/4.4: square-safe primality, exact accepted-strike count and local
  survivor threshold with actual window/population correspondence.
- §§5/6/9 and Appendix C: weighted conservation, terminal criterion, capacity
  exhaustion identities/inequalities and copy-block residue-energy bridge.
- §7: exact filter-seven interval bound from ordered residues.
- §§8/10/11: prove stated reductions/obstructions; open arithmetic estimates
  remain explicitly conditional, not custom axioms. Audit external analytic inputs.

## Expected State

A Lean-local article dependency inventory with checked/pending/conditional
statuses and directly mapped declarations. Immediate executable milestone is
§3.2's complete finite copy-index law, followed by CRT dependencies it unlocks.

## Validation

- Baseline/final `lake build`, all34 existing axiom sets, and25 frozen article
  package/Markdown/PDF/archive SHA256 values preserved.
- Read full existing .holds and library lemma bodies before any new lemma.
- Exact dependency pin/manifest; import-only baseline before new library proofs.
- One definition/theorem edit, direct module check and full build per cycle.
- Headline axiom audits; no proof holes/custom axioms/native_decide/operator token.
- Lean-only ecosystem; do not run Scala/Stainless/Python regressions unless changed.
- New article inventory stays under lean/, not in frozen publication editions.

## Alternatives and Risks

Core-only re-proofs of finite field/CRT foundations would distract from article
closure. Mathlib needs network/cache installation and pinned source inspection.
Using only abstract affine permutations could conceal missing coprimality/prime
bridges; prove those explicitly. Exact finite-domain bounds are not local-window
survival estimates. No proof of the article's open estimates is promised.

## What is Learned

The user now prioritizes completing one article's dependency set over accumulating
independent property groups. Existing34 results are reusable but not full article
coverage. Gap Dynamics is the first math-only article in the discussed series.
Official Mathlib4.19 matches the project toolchain. Bundled Git2.56 supports
fresh exact-SHA clones; Lake matching-HEAD materialization skips fetch/checkout.
The complete finite §3.2 proof now uses actual natural-index populations, with
explicit canonical-residue/run bridges. The hypotheses generalize to coprime
filters greater than two; primality is unnecessary for this finite law.
Durable frontend/binder lessons and exact checked scopes are in lean/README.md
and lean/GapDynamicsCoverage.md; all ten new declarations are in OBJECTS.md.

## Failed Paths

Expansion strict-order attempt1 left map lambda applications opaque to omega in the inner block. Explicit change to translated additions and Nat.add_lt_add_right fixed it; direct/full64 green. Retrying the opaque tactic needs changed frontend normalization; the direct order lemma is preferred.

Cyclic boundary endpoint-arithmetic attempt1 (`cyclicBoundaryCopyRightEndpointMatchesShiftedLeftEndpoint`) used `omega` directly on an equation containing `copyIndex * sourcePeriod`; omega failed because the multiplication is nonlinear in Nat. Fixed by naming `copiedPeriodOffset := copyIndex * sourcePeriod`, rewriting `(copyIndex + 1) * sourcePeriod` with `Nat.add_mul`/`Nat.one_mul`, then letting omega solve the linearized goal. Direct/full green. Do not give omega Nat variable products unless generalized to a linear variable first.

Cyclic boundary adjacency-occurrence attempt1 (`cyclicBoundaryTwoGapCopyOccursInConcreteExpansion`) failed to close in one lemma. Issues: (1) `simp` looped when `originalValuesDecomposition` and `lastSourceValue` let were both in simp set; fixed pattern is `simp only [block]; rw [originalValuesDecomposition]; simp [lastCopiedValue, List.map_append]`. (2) Used `<+:+` infix notation but this environment expects `List.IsInfix` (parse error: unexpected token '+'). (3) After fixes, proof still left unsolved goals around flatten/range/IsInfix decomposition; reverted the broken theorem to restore green. Needs a clean readable decomposition strategy for adjacent mapped blocks in `expandAcceptedValuesByPeriod`.

Concrete internal-copy attempt1 failed direct and prematurely launched full gates: native Infix equality associates (before++pair)++after. Adding append_assoc before cons_append/nil_append fixed both conversions. Direct attempt2 was inspected green before full63 passed. Never launch dependent build before inspecting direct completion; retry old normalization only if the underlying representation changes.

Adjacency attempt1 used reserved binder prefix; renamed to valuesBeforeGap/valuesAfterGap. A subsequent command used repository root rather than lean/ and found no default toolchain; correct-directory invocation passed without proof changes. Neither issue required a mathematical change.

No new proof attempts. Do not replace library searches with hand-built CRT or
mistake two phase formulas alone for the entire §3.2 finite-run theorem.
Ordinary Lake update was preempted: its materializer can run prohibited checkout
or delete mismatched packages. Fresh exact-revision clones and a standard lock
avoid that path; reconsider update only if its actual execution is compliant.
Ordinary cache get was preempted by Critic/Monitor: it prunes generated
ProofWidgets lib/ir, removes temporary files and deletes corrupted archives.
Omitting the corruption flag is insufficient: leantar0.1.15 defaults deletion
to true. A genuinely non-deleting extractor requires a separate reviewed tool;
cargo is unavailable. User explicitly approved a narrow dependency-cache
cleanup exception: "Allow dependency-cache cleanup". This permits the inspected
standard cache installer for its own cache/generated outputs, not project sources.
Cache attempt1 built but native executable aborted on macOS dyld SG_READ_ONLY.
Attempt2 interpreted Cache.Main successfully, then release discovery failed:
fresh exact-SHA ProofWidgets clone lacked its release tag. Attempt3 added only
official tag v0.0.57, verified peeled tag equals unchanged pinned HEAD, then
interpreted get succeeded. Native retry needs a repaired linker; untagged
release retry needs the exact official tag. Do not repeat either failed setup.
Modular strike iff attempt1 used unavailable `ring` macro (Ring.Basic exposes
ring1); attempt2 replaced the purely additive step with associativity and
negative cancellation rewrites, direct/full green. A ring macro retry would
require its actual defining module, but no ring tactic is needed here.
Complete-run bridge attempt1 inferred a cast lambda's domain as ZMod rather
than Nat, causing the interval/map type mismatch. Attempt2 annotated all natural
source binders, direct/full green. Keep Nat annotations on future cast-domain
lambdas; retry without them only if elaborator context makes the domain explicit.
Block-cover attempt1 treated named Nat.div and HDiv quotient heads as different
omega atoms. Pinned Omega Frontend263 recognizes HDiv.hDiv. Attempt2 used
definitionally equal typed HDiv goals for the two local arithmetic steps;
direct/full green. Keep the public named Nat.div formula, normalize tactic goals
explicitly; retry unnormalized goals only if the frontend support changes.
Finite strike bound attempt1 omitted filter_subset_filter's explicit predicate
argument. Attempt2 supplied copyIsStruck before runIsCovered; direct/full green.
Check section-variable arguments in actual signatures before future use; retry
the shorter application only if that API changes.

## Open Concerns

Selected Mathlib imports check. The user-approved cleanup exception
is narrow: repository source and publication artifacts remain protected.
Coverage beyond the finite spine requires explicit external-input
and open-estimate boundaries; no implementation bridge may be skipped silently.
Checked indices are Nat. No statement here formalizes signed copy indices or
the Scala implementation. No new publication citations were added.

## Next Action

§3.1 partial results are checked (one-period count, odd prime count, factor
two, two-factor CRT multiplicativity). Next small lemma: extend the product
count from two factors to a list of pairwise coprime factors by induction,
using `two_gap_start_residue_count_multiplies` as the step and the empty-list
case as the base. Then instantiate on the primorial `∏ q in primesBelow p, q`
and prove the empty odd-prime product case. Keep the actual accepted-values
list bridge as a separate explicit obligation.

Validation: `just verify-lean PrimeNumbers/<Module>.lean` then `just verify-lean`
(with isolated elan env) green after each single lemma.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User narrowed focus to first mathematical-only article. Read scope, copy-law math and current Scala proofs; bootstrap and dependency roadmap reviewed. | Capture baseline and evaluate pinned library before proof edits. |
| 2026-12-07 | Baseline34 green; frozen25 publication hashes and existing axiom sets captured. Mathlib tag matches Lean4.19; Lake update can checkout/delete. | Critic/Monitor PASS for additive exact-SHA clones and standard lock; no update. |
| 2026-12-07 | All9 exact clones/config/lock verified; old34 build and axiom reports unchanged. Standard cache installer deletes generated files; leantar defaults to deleting corrupt archives. | Cache command preempted, narrow exception asked asynchronously; coverage map added independently. |
| 2026-12-07 | Core endpoint-exclusion proof checked first attempt, total35; all prior axiom sets and25 article hashes preserved. User approved dependency-cache cleanup. | Continue reviewed selective cache setup, then copy phases; no article edits. |
| 2026-12-07 | Cache native loader and missing-tag failures diagnosed; final allowed attempt succeeded1024/1024. Selected imports and full35 build green. | Interpreted official Cache.Main plus verified ProofWidgets tag resolves setup; proceed to modular strike iff. |
| 2026-12-08 | Coprime modular strike iff checked; unavailable ring macro replaced by explicit additive cancellation. Total36, direct/full1044targets green. | Specialize at both endpoints and prove forbidden phases distinct. |
| 2026-12-08 | Endpoint phases distinct checked first attempt; canonical representative plus endpoint exclusion, no primality assumption. Total37 green. | Count struck residue classes; do not skip the later translated-run bridge. |
| 2026-12-08 | Exactly two struck residue classes checked first attempt by explicit two-phase set equality. Total38 green. | Complement partition gives survivor count; translated runs remain separate. |
| 2026-12-08 | Residue survivor count r−2 checked first attempt using struck/complement partition. Total39 green. | Prove cast-to-residue bijection on translated complete natural runs. |
| 2026-12-08 | Translated complete-run bijection checked after fixing Nat lambda annotations. Total40 green. | Specialize to actual endpoint divisibility; finite-slice ceiling still pending. |
| 2026-12-08 | Actual strike count2 in every translated complete run checked first attempt by proved predicate transport. Total41 green. | Derive actual survivor count, then finite-run bound. |
| 2026-12-08 | Actual survivor count r−2 in every translated complete run checked first attempt. Total42 green. | Cover finite runs by rounded-up many complete blocks. |
| 2026-12-08 | Finite block cover checked after normalizing Nat.div/HDiv goal heads for omega. Total43 green. | Use filtered cover and at most2 strikes per full block for the final finite-run bound. |
| 2026-12-08 | Final finite-run bound checked after supplying explicit filter predicate; unused Ring.Basic import removed green. Total44, all prior34 axiom sets and25 frozen hashes preserved;9 pinned packages clean. | §3.2 finite Nat law complete; broader ticket remains active for §3.1 CRT/global-count dependencies. |
| 2026-12-08 | All44 declarations catalogued; local links, documented axiom-command names, prose/source whitespace and diff checks PASS. | Milestone documentation matches checked scope; publication editions remain frozen. |

| 2026-12-08 | Actual filtering preserves a retained consecutive pair; direct/full45 green, propext only. | Linear bridge remains distinct from expansion/cyclic/no-new-gap obligations. |

| 2026-12-08 | Sum-two block must be singleton [2], checked first attempt;46 green. | Prove actual ordered-value adjacency converse next. |

| 2026-12-08 | Separated values between two-gap endpoints must form the empty list;47 green. | Derive adjacent source occurrence from ordered Sublist pair. |

| 2026-12-08 | Source adjacency from separated ordered pair checked first attempt;48 green. | Compose with actual filter_sublist for no-new-two-gap converse. |

| 2026-12-08 | Actual linear filter no-new-two-gap converse checked;49 green. | Combine with endpoint survival into exact iff. |

| 2026-12-08 | Exact original-gap/endpoint-survival iff checked first attempt;50 green. | Establish separation from strict ordering and filter-two eligibility. |

| 2026-12-08 | Sorted filter-two survivors are separated;51 green. Full51 audit and prior34/25-hash preservation PASS. | User requested commit/push/draft PR; pause new proofs, preserve unrelated ticket, document next steps. |

| 2026-12-08 | Divisibility-filter adjacency specialization checked first attempt;52 green. | Add concrete linear population scanner, keeping cyclic and multiplicity obligations explicit. |

| 2026-12-08 | Concrete linear scanner definition checks;52 theorems, no cyclic closing edge. | Prove source Sublist containment; standard Sublist.nodup supplies later distinctness without redundant lemma. |

| 2026-12-08 | Scanner source-Sublist theorem checked first attempt;53 green. | Prove prepending retains scanner occurrences, then exact adjacency membership. |

| 2026-12-08 | Prepending retains scanner Sublist checked first attempt;54 green. | Prefix induction gives explicit adjacent-pair scanner inclusion. |

| 2026-12-08 | Literal adjacent-pair scanner inclusion checked first attempt;55 green. | Prove scanner membership supplies an actual adjacent source occurrence. |

| 2026-12-08 | Scanner membership converse checked first attempt;56 green. | Combine checked directions into membership iff, then actual-filter population criterion. |

| 2026-12-08 | Exact scanner membership iff checked;57 green, propext only. | Apply actual filtering criterion, then sorted extensionality with proved order and distinctness. |

| 2026-12-08 | Actual scanner/filter membership criterion checked;58 green. | Prove list equality via strict sorting, with prior58 axiom audit before adding Sort import. |

| 2026-12-08 | Actual filtered-scanner list equality checked;59 green, prior58 axiom sets preserved. | Apply copy-count theorem to actual indexed gap membership, preserving source/expansion premises. |

| 2026-12-08 | Conditional actual copied-gap index count checked;60 green. | Prove distinct image count; retain expansion/source occurrence premises explicitly. |

| 2026-12-08 | Distinct surviving copied-start image count checked first attempt;61 green. | Prove concrete translated/expanded source occurrence instead of assuming every copy. |

| 2026-12-08 | Actual translation preserves adjacent two-gap occurrence checked;62 green. | Define concrete flattened copy blocks; handle internal and cyclic-boundary occurrences separately. |

| 2026-12-08 | Concrete flattened expansion definition checks;62 theorem declarations. | Use actual block/pair Infix witnesses for internal copy occurrence; wrap-boundary case remains pending. |

| 2026-12-08 | Internal-copy adjacency constructed;63 green after append association correction. Both failed gates and orchestration lesson recorded. | Prove expanded source ordering from canonical bounds, then oddness/separation and cyclic seams. |

| 2026-12-08 | Expansion strict order checked after explicit additive-order correction;64 green. | Prove source oddness propagates through even-period translations, then derive separation. |

| 2026-12-08 | Concrete expansion filter-two eligibility checked first attempt;65 green. | Compose actual expanded strict order and oddness into separation, then discharge internal-copy survival premises. |

| 2026-12-08 | Concrete expanded separation checked by order/parity composition;66 green. | Discharge actual copied-family source premises for internal old gaps; cyclic augmented-block case next. |
| 2026-12-08 | Baseline reconfirmed on current HEAD with isolated elan (`ELAN_HOME=/private/tmp/prime-lean-elan`, `just verify-lean`) green; source now has 67 theorem declarations and the internal-family concrete discharge theorem already exists. | Ticket state refreshed; next micro-goal is one cyclic-boundary adjacency lemma in `CopyGapSurvival.lean`. |
| 2026-12-08 | Cyclic boundary endpoint arithmetic is linear after generalizing `copyIndex * sourcePeriod`; raw omega failed on the Nat product. | Added `cyclicBoundaryCopyRightEndpointMatchesShiftedLeftEndpoint` in `CopyGapSurvival.lean`; direct module check and full `just verify-lean` green (68 theorem declarations). Next step is the actual boundary adjacency occurrence lemma. |
| 2026-12-08 | Small-lemma decomposition closed the cyclic boundary case: range split, adjacent blocks, boundary pair, complete-run occurrence, and count discharge all checked; committed as `d479fe5e`. | Docs updated to 74 declarations; §3.2 boundary family complete. |
| 2026-12-09 | Unified occurrence lemma `cyclic_two_gap_copy_occurs_in_concrete_expansion` checked first attempt by case split on the disjunctive source premise; the boundary branch is `cyclicBoundaryTwoGapCopyOccursInConcreteExpansion` with the range hypothesis. | Direct module check and full `just verify-lean` green (75 theorem declarations). Next: §3.1 global count, starting with the accepted-endpoint characterization. |
| 2026-12-09 | New module `GlobalGapCount.lean`: one-period endpoint count `period - 2` checked by transporting the ZMod complete-run count to `Finset.range`; odd-prime unit-pair count checked via a `card_bij` between ZMod phases and filtered range residues; factor two closed by kernel `decide`; two-factor CRT multiplicativity checked with `ZMod.chineseRemainder`, `Prod.isUnit_iff` and `Finset.card_bij`. | Direct module check and full `just verify-lean` green (79 theorem declarations). Next: list-induction product count and primorial instantiation; document that `norm_num` is not imported and core `map_ofNat` is the substitute. |
