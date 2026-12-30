# Lean Foundations for Gap Dynamics

**Created:** 2026-12-07
**Updated:** 2026-12-17
**Status:** In progress

## START HERE

Current local checkpoint174: three new FilterSevenEnergy declarations pass
selected/full Docker and standard-only axioms. The signed square bound, natural
numerator-scale energy inequality and conditional CommRing coefficient identity
are checked. Aggregate audit/save/PR update are next. Actual chain relations
and rational-scale transport remain pending; CI ticket and articles untouched.

Resumption baseline: committed90e50ba1 contains171 checked declarations, including
the signed integer interval theorem. The unrelated untracked CI validation
ticket is preserved. Fresh Docker171 baseline passes (1032 targets). Next prove the signed
interval sum's natural absolute value squared is at most324, then derive the
cross-multiplied natural energy bound. Coefficient identities relating alpha_1,
P_m and the scaled observable remain separate obligations. Keep articles frozen.

Historical Section7 progression:
§7 finite natural-interval localization is green at169 public declarations
(`FilterSevenIntervalBound.lean`): period 210, complete-period cancellation,
cumulative-sum range [-8, 10], residue reduction, and the sharp [-18, 18]
interval bound. Full Docker green; axiom audit of all 169 reports only
propext, Classical.choice, Quot.sound or fewer. Next micro-goal (2026-12-25): signed integer intervals (article's "arbitrary
finite integer interval I"). Add `filterSevenIntWeight : Int -> Int` and prove
the pointwise bridge `filter_seven_int_weight_matches_nat_weight` for
`start : Int`, `offset : Nat`, reducing Int residue tests to the Nat weight at
`(start % 210).toNat + offset` via `Int.ediv_add_emod`, `Int.ofNat_emod` and
`Int.add_mul_emod_self_left`. Then prove the [-18, 18] bound for every
`(start : Int, length : Nat)` interval by applying the natural theorem. After
that: §7 alpha_1 energy inequality in cross-multiplied natural form (no Rat).
One declaration per green Docker cycle; keep articles frozen.
Readability checkpoint (2026-12-25): user flagged compressed one-line `rw`
chains and anonymous `ih` in recent Lean proofs. Re-read
`lean/README.md` "Readability comes first" and
`tickets/done/lean-readability-first-2026-12-07.md`: name every intermediate
fact with an explicit type, one mathematical step per line, descriptive
binders, no inline `show ... by decide` inside rewrite lists, short tactics
only for obvious local arithmetic. Apply to all new and recently added proofs.

Worker plan (signed intervals step 1): define `filterSevenIntWeight (value : Int)`
with Int residue tests and prove `filter_seven_int_weight_matches_nat_weight`
for `start : Int`, `offset : Nat`, so Int intervals inherit the Nat interval
bound by residue translation.
Critic review: PASS — `Int.ediv_add_emod`, `Int.toNat_of_nonneg`,
`Int.ofNat_emod`, `Int.add_mul_emod_self_left` verified present via probe;
preconditions (nonnegative residue, block factorisations 210 = 30*7 = 7*30)
accounted for; no prior failed Int translation; no protected names.
Monitor verdict (pre-execution): PASS.

§7 localization is green at160 public declarations
(`FilterSevenLocalization.lean`): 21 admissible residues, explicit centered-weight
list, complete-period cancellation, and cumulative-sum range [-8, 10]. The
cumulative-sum lemma's 4 failed attempts had ONE root cause: `partial` is a
reserved Lean keyword. Renaming it to `accumulated` and restoring the closed
`∀ cumulativeValue ∈ ...` statement made plain `decide` pass; no `unfold` or
`+revert` is needed. User requested adding a repo rule forbidding protected
names. Next micro-goal: arbitrary integer interval decomposition for §7.
Keep one declaration per green Docker cycle; keep articles frozen.

§5.1 algebraic weighted deletion conservation is checked at156: one-step
identity, finite-chain telescoping sum, and terminal-weight-one boundary form in
`CommRing` (`WeightedDeletionConservation.lean`). Next micro-goal: a cache-safe
§5.2 algebraic terminal-criterion reduction (only if representable without
Rat/Real cache), otherwise continue with §6/§7 finite reductions. Keep one
declaration per green Docker cycle; keep articles frozen.

§3.4 accepted-position cluster proportion is checked at153 public
declarations in `lean/PrimeNumbers/ClusterProportion.lean`: prime and
coprime-period accepted-position counts plus the cross-multiplied scaling law
`C(M*r)*A(M)*(r-1) = C(M)*A(M*r)*(r-4)`. Selected/full Docker and standard-only
axiom audits pass; docs and PR67 need the153 refresh. §3.3 exact lifted-copy
partition and §§4.3–4.4 conditional local survival are also checked. Keep
committing and pushing each green checkpoint; publication editions remain frozen.

Exact §3.3 lifted-copy partition is checked at150 public declarations in
`BatchedGapSurvival.lean`: combined-period two-gap starts equal the biUnion of
endpoint-surviving lifted copies of old-period starts. Selected/full Docker and
standard-only axiom audits pass; docs and PR67 need the150 refresh. The
installed-prime multi-batch count was already checked in GlobalGapCount, so
§3.3's finite count and partition dependencies are now closed. Keep committing
and pushing each green checkpoint as requested.

Section4.4 conditional local survival threshold is checked at149 public
declarations in `lean/PrimeNumbers/LocalWindowSurvival.lean`: coprime-to-
installed-primes eligibility and pre-filter separation, the exact local strike
list/Finset count bridge, and `G_local > A(r,Q) => G_surviving > 0` for
pre-/post-filter accepted values in `[Q, Q^2)` with Bertrand explicit. Selected/
full Docker and standard-only axiom audits pass; commit/push and PR67 refresh
to149 are next. The local-abundance antecedent remains open. Keep publishing
editions frozen and keep committing/pushing green checkpoints as they land.

Section4.3 exact accepted local strikes is checked at145 public declarations
in `lean/PrimeNumbers/LocalFilterStrikes.lean`: multiplier bounds under the
explicit external Bertrand hypothesis Q < 2*r, prime-at-least-cutoff
coprimality, the accepted-multiplier iff characterization, and the bijection
counting struck values in `[Q, Q^2)` by prime multipliers in `[r, K]`.
Selected/full Docker and standard-only axiom audits pass; docs and PR67 need
the145 refresh. STOP-AND-ASK before starting the §4.4 conditional threshold:
the final bijection proof needed three failed mechanical attempts (see Failed
Paths). Bertrand's postulate and Mathlib's prime-counting module are absent
from the pinned proof cache, so Bertrand stays an explicit external premise
and pi(K)-pi(r-1) is expressed as a Finset cardinality. Keep articles frozen.

Actual finite-window deletion/counting for §4.4 is checked at139 public
declarations in `lean/PrimeNumbers/LocalWindowDeletion.lean`: window-restricted
divisibility filtering plus the deletion capacity
`oldWindowGaps.length <= newWindowGaps.length + struckWindowValues.length`
via the checked isolation counting theorem, for both endpoints inside an
arbitrary half-open window (specializes to `[Q, Q^2)`). Selected/full Docker
and standard-only axiom audits pass; docs and PR67 need the139 refresh.
Next mathematics: §4.3 exact accepted local prime strikes (Bertrand external
input, prime-multiplier characterization, `A(r,Q)`), then the §4.4 conditional
threshold. Publication editions remain frozen.

Saved and pushed the human-readability-audited137-declaration checkpoint as
424384d5; draft PR67's body was refreshed from130 to137. Both readability
improvements in CyclicGapIsolation.lean are green (named first-period
restriction/survival equivalence; HMod normalization comment), validated one
change at a time by selected/full Docker checks and the standard axiom audit.
Next mathematics: actual finite-window deletion/counting with both endpoints
inside the eligible window, then incoming-prime strikes.

Latest local source137: actual periodic filtering survival equivalence and
disappearance capacity pass selected/full Docker and standard axioms. The
article's Section4.4 explicitly includes both endpoints inside the eligible
window, so the suspected local boundary omission is not present there. No
mathematical defect established in this audited step. Next formalize actual
finite-window deletion/counting with that condition, then incoming-prime strikes.

Current local source135: actual canonical cyclic isolation, modular endpoint
uniqueness and endpoint-hit removal capacity pass direct/full Docker and standard
axioms. Next identify hit selection with actual periodic filtering disappearance,
then local/window counting. The Markdown argument guides this formalization;
the recent parser/arithmetic-head issues were translation issues, not math defects.

Latest checkpoint:130 declarations, saved and pushed as56241747; PR67's exact
130 body, draft status and base are confirmed. Supplied-pair certification is
checked; survivor existence is not. Current micro-goal: promote coprime acceptance
to filter-two/three eligibility, then connect it to actual cyclic-gap isolation
and destruction counting. Fresh Docker130 baseline passes before source edits.

Current 2026-12-17 (America/Sao_Paulo) checkpoint: 127 checked declarations,
including 15 new cluster theorems after committed baseline a5b04c20/112.
The actual consecutive cyclic cluster model, base six, endpoint criterion,
surviving copied-family counts, full disjoint population partition, recurrence,
finite prime product, strict stage specialization, positivity and conditional
growth all pass selected/full Docker checks and standard-only axiom audits.
The five-file checkpoint is committed and pushed as a6ed0d25; PR67's reviewed
127-declaration body is confirmed, with draft status/base unchanged. Next prove
the square-safe small-prime-divisor dependency. Native temporary binaries are absent, so this
batch uses the existing public Docker runner. Accepted-position proportions,
remaining batching refinements, safe-window/local/weighted/energy work and
Scala realization remain separate. Keep Markdown/LaTeX/PDF unchanged until
sufficient dependencies allow one synchronized publication batch.

Current 2026-12-25 checkpoint: 171 checked declarations. Section 7 signed
intervals are checked in FilterSevenIntervalBound.lean
(filter_seven_int_weight_matches_nat_weight,
filter_seven_int_interval_weight_stays_between_minus_eighteen_and_eighteen);
all thirteen module theorems were rewritten to the human-first readability
standard (named typed facts, one rewrite per line, descriptive binders). Full
Docker build green; axiom audit of all 171 shows only the standard three
axioms. Remaining Section 7 item: the alpha_1 = 49 P_m / 30 energy estimate in
cross-multiplied natural form.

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
change before a separate exact reviewed proposal and a fresh current baseline.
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

Final174 checkpoint audits pass: full1033 Docker, all174 axiom reports standard
only, exact unique source/catalog inventory, local documentation links,
whitespace and new-source proof-hole/operator scans. Articles, Scala, runner and
dependency pins are unchanged; unrelated CI ticket is excluded. Both reviewers
approve the six-file checkpoint and precise174 PR body after staged-content audit.

Latest local source174: Energy module's three readable theorems pass selected607/
full1033 Docker and axiom audit (standard3,standard3,propext). No new proof
failures. Preserve unrelated CI ticket. Before any new lemma, complete the
reviewed aggregate audit and save this six-file checkpoint. Then derive actual
chain-weight relations and nonnegative rational/denominator transport.

Current local source153: `ClusterProportion.lean` defines acceptedPositionCount
and proves the prime count, coprime multiplicativity via ZMod.chineseRemainder,
and the §3.4 cross-multiplied proportion scaling law. Selected/full Docker
checks pass (1029 targets), standard-only axioms. Docs updated; commit/push and
PR67 refresh to153 next.

Current local source150: `combined_period_two_gap_starts_equal_surviving_lifted_old_starts`
in BatchedGapSurvival.lean closes the exact lifted-copy partition over
endpoint-surviving copies. Selected/full Docker checks pass (1028 targets),
standard-only axioms. Docs updated; commit/push and PR67 refresh to150 next.

Current local source149: `LocalWindowSurvival.lean` defines
`preFilterAcceptedValuesBelow`, proves installed-primes survival of filters2/3
and pairwise separation by2, bridges local struck list length to
`acceptedStrikeValues.card`, and derives the §4.4 conditional threshold from
checked deletion capacity and §4.3 strike count. Selected/full Docker checks
pass (1028 targets) with standard-only axioms and no warnings. Docs updated;
commit/push and PR67 refresh to149 are next.

Current local source145: `LocalFilterStrikes.lean` adds six public theorems
and two Finset definitions (`acceptedStrikeValues`,
`acceptedStrikeMultipliers`). Selected/full Docker checks pass (1027 targets),
all six axiom reports use only propext/Classical.choice/Quot.sound. OBJECTS.md,
lean/README.md, lean/GapDynamicsCoverage.md and the root import are updated;
commit/push and PR67 body refresh to145 are next. Then stop and ask before the
§4.4 conditional threshold step.

Current local source139: new `LocalWindowDeletion.lean` defines actual two-gap
starts with both endpoints inside `[windowLowerBound, windowUpperBound)` and
accepted struck values in that window. Two public theorems are checked:
window/divisibility-filter commutation and local deletion capacity, plus one
private length-partition helper. Selected-module and full Docker checks pass
(1026 targets), both axiom reports use only propext/Classical.choice/Quot.sound.
OBJECTS.md, lean/README.md, lean/GapDynamicsCoverage.md and the root import are
updated; commit/push and PR67 body refresh to139 are next.

Human-readability audit complete on all seven CyclicGapIsolation theorems:
named the first-period restriction/survival conjunction step in the periodic
removal equivalence, and documented the HMod.hMod omega prerequisite in
modular endpoint uniqueness. Selected-module and full Docker checks pass
(1025 targets), the seven axiom reports remain standard-only, and declaration
count is137. Saved and pushed as424384d5 with PR67 refreshed to137.

Resumed from clean56241747/130. The safe-window checkpoint and PR update are
complete. No public coprime-to-filter-two/three eligibility bridge exists;
ClusterGapCount contains the reusable argument only as a local helper. Next add
one public bridge in CyclicGapIsolation after the fresh baseline.

Current source130: SafeWindowPrimality checks the strict square divisor bound,
coverage certificate and exact two-endpoint article criterion. All new proofs
pass selected/full Docker and standard axioms; final checkpoint audits follow.

Resumption baseline: clean committed a5b04c20, 112 declarations. Current local
work has127 checked declarations; selected/full Docker and new axiom audits pass.
The new cluster recurrence/product and finite global positivity/growth are
complete within the actual canonical cyclic model. Aggregate127 audit and
reviewed five-file commit/push/PR checkpoint are next; publications are untouched.
Aggregate127 axiom audit now passes (standard axioms only), along with exact
unique source/catalog inventory, all checked local documentation links,
proof-hole/custom-axiom/new-operator scans, whitespace, and byte-preservation
checks for article, Scala and runner sources. Critic and Monitor approve saving
the exact five-file checkpoint; cached-content audit precedes the commit.

Historical progression and validation evidence:
The earlier native checks below are historical evidence; the fresh Docker
baseline passes (1023 build targets, exit0). Native binaries remain unavailable.
The concrete cyclic cluster-start definition passes selected/full Docker checks:
actual accepted values in the nine-value window equal the four consecutive
cluster endpoints. The exact period-six list `[5]` passes kernel decide and uses
only propext. Intermediate-offset rejection now passes attempt2 after adding its
explicit existing TwoGapIsolation import (axioms propext/Quot.sound). Actual
cluster membership iff four endpoint coprimality conditions now passes attempt3,
using standard axioms. Next reuse the existing lift bound for copied-cluster
membership in the combined period. Its explicit BatchedGapSurvival import passes
selected/full Docker checks; the aggregate audit of all115 declarations reports
only propext, Classical.choice and Quot.sound (or fewer axioms).
No current proof is in a failed compilation state.

Prior agent recorded a green baseline on HEAD6450a985 (`just verify-lean` with isolated elan:
`ELAN_HOME=/private/tmp/prime-lean-elan`). Current source has 79 checked
`theorem` declarations at that checkpoint. Current2026-12-11 source has112.
Resumed on2026-12-10: fresh native `just verify-lean` PASS79. Natural-range
endpoint-coprimality definition and its ZMod unit-pair cardinality bridge now
pass direct/full checks, as does binary multiplication of the natural count.
Both new theorems use standard axioms only. The existing pinned
product-coprimality helper is now explicitly imported; direct/full81 and the
known API check pass, with all81 axiom reports unchanged. Finite-factor
induction now passes direct/full82 first attempt, including the modulus-one
empty-list base. Prime-factor evaluation now passes direct/full83 as well:
factor2 contributes1, any other prime contributes prime-minus-two. New proofs
use only standard axioms. Distinct prime-Finset product now passes direct/full84
on attempt2 after a definitional identity rewrite fix. Next: erase factor2's
unit contribution (now checked85, including empty odd-prime products) and
instantiate primes below the stage head (checked86, standard axioms). Next:
scanner membership iff both endpoint memberships in a two-separated source
(now checked87 first attempt, standard axioms). Next define actual ordered
coprime survivors across two periods (definition direct/full87 now checked),
then restrict scanned starts to the first (both definitions direct/full87 pass).
Actual source separation from an even period now passes direct/full88 first
attempt with standard axioms. Next prove the exact cyclic membership criterion
under period≥2 and evenness, including the single-residue period2 boundary
(now checked89, warning-free and standard axioms). Next prove scanned starts
have no duplicates (now checked90 first attempt, standard axioms). Next convert
the actual scanner list length to canonical residue cardinality using membership
(now checked91 first attempt, standard axioms). Next compose the installed-prime
formula, deriving evenness and period≥2 from actual membership of filter2
(now checked92 first attempt, standard axioms). Actual kernel examples confirm
period2 has start[1] and period30 has starts[11,17,29], including the wrap.
Strict stage-cutoff specialization of actual cyclic count now passes direct/
full93 first attempt with standard axioms. All14 new theorems were checked
individually. Current batch is uncommitted and has not been Docker-revalidated.
Installed-filter/coprimality equivalence direct/full94 and standard axiom audit
pass first attempt after resumption, as does actual cyclic global positivity95.
All new proof axiom reports use only standard axioms. BatchedGapSurvival module
and root import now check96: actual affine residue map bijection from unit
multiplication/translation, no NeZero premise needed until finite counts.
Residue survivor count97 direct/full passes on attempt2 after normalizing a
surjection-witness equality; standard axioms only. Natural translated run
transport98 passes direct/full first attempt with explicit cast identities;
standard axioms. Simultaneous odd-prime batch endpoint product99 now passes
direct/full first attempt, including empty batch; standard axioms. Actual lifted
start window now checks100 (propext only); actual scanner family and global
population bridges remain.
No article edits.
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
the `ZMod.chineseRemainder` ring equivalence). General factor-list and prime-set
products, odd-prime-only presentation and strict arithmetic stage instantiation
are now checked, with empty products handled. The actual canonical cyclic
population bridge and installed-prime count are checked92. Remaining: direct
explicit prime-filter/coprimality semantics and positivity corollaries. The
cyclic stage specialization is checked93.
No source-sieve Scala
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

The actual cluster model enumerates the full nine-value span at each canonical
start; a two-period accepted list would truncate the period-six cluster starting
at five. Four endpoint coprimality conditions imply adjacency only after the
five intermediate exclusions are derived using the installed factors two/three.
Exact full population coverage, distinct lifted families and list Nodup are all
needed before summing family counts into the global recurrence. This closure,
finite prime product and positivity/growth are now checked, with proportion and
local-window assertions deliberately separate.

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

Energy coefficient research: Nat.cast_mul was unknown under the interval-only
import closure. The pinned Mathlib.Data.Nat.Cast.Basic lemma body was inspected;
reuse it through an explicit import rather than reproving numeral algebra.
This was a symbol probe, not a source-proof attempt. Retry after the import
gate passes and confirm the exact API before adding the coefficient theorem.

PR67 body refresh twice piped `gh pr view --json body --jq` through a
transformation into `gh pr edit --body-file -`; `--jq` emits a raw string
(not JSON quotes), so parsing failed and `gh pr edit` wrote an empty body.
Restored via a full body file with `gh pr edit --body-file <path>`. Never pipe
a transforming command into `gh pr edit --body-file -`; write the full body to
a file first.

§3.4 proportion153 attempt1/2 were mechanical: acceptedPositionCount needs
`[NeZero period]` at statement elaboration; ZMod unit transport requires
`castValIsUnit` via `ZMod.natCast_zmod_val`, injectivity via congrArg of the
natural cast instead of nonexistent `ZMod.ext`, surjective equality via
`ZMod.val_cast_of_lt`, and three repeated `by_contra` positivity blocks were
replaced by a constructive private `coprime_to_prime_is_positive` helper.
Attempt3 green.

§3.3 partition150 attempt1 failed only on `simpa only [combinedStartDecomposition]`
reaching simp's maximum recursion depth; `rw [← combinedStartDecomposition]`
followed by `exact actualCombinedStart` checked cleanly. No mathematical defect.

§4.4 threshold149: struck-count bridge needed two mechanical fixes (nested
List.Nodup.filter application over three filters resolved by a named coprime
Nodup hypothesis; the third window filter had been omitted from the Nodup
chain), and `change ... at ident` required the identifier on the same line.
No mathematical defect.

§4.3 bijection145 attempt1 failed because Finset definitions were not unfolded
before `rw [Finset.mem_filter, ...]`; attempt2 failed because the target still
held `value / incomingPrime` rather than the multiplier, requiring an explicit
quotient equality rewrite before constructing membership; attempt3 failed only
on a leftover rewrite line after `exact` ("no goals to be solved"). Attempt4
green. All three were mechanical translation issues, not mathematical defects.

§4.3 characterization143 attempt1 failed on parenthesization
`(installedPrimes.prod id)` in method-argument position, `by_contra` requiring
a Decidable prime instance, and a multiplication commutativity atom mismatch
in omega; attempt2 failed on the missing Q >= 2 boundary premise for deriving
`r*ell < Q^2` from `r*ell <= Q^2 - 1` (added `cutoffPrime.Prime`). Attempt3
green and warning-free after referencing `cutoffPrimeIsPrime.two_le`. Reused
the constructive `coprime_value_below_square_is_prime_when_smaller_primes_are_installed`
instead of any classical contradiction on primality.

Isolation134 attempt1 failed on a multiline simp-at location clause; keep the
location binders on the tactic's line. Attempt2 left explicit Nat.mod atoms
opaque to omega. Changing only the local equality to typed HMod.hMod aligned
the existing remainder hypotheses and fixed attempt3. Use supported HMod heads;
do not retry opaque Nat.mod arithmetic without frontend normalization.

2026-12-17 installed-prime product attempt1 failed only when simplifying the
nonmembership of two in insert-three-large: the remaining disjunction was
False-or-membership, whereas or_false had been supplied. Explicit mem_insert
case analysis fixed attempt2. Use actual membership branches; retry automatic
simplification only with its exact false_or normal form understood.

2026-12-17 cluster-membership attempt1 left positive Boolean decision branches;
attempt2 normalized decisions but positive Coprime conditions remained. Positive
Coprime hypotheses are reducible gcd equalities, so simp indexes their gcd side
rather than the whole condition. Explicit `if_pos` rewrites for each of the four
endpoint facts fixed attempt3. Keep negative-filter simplification and use direct
branch proofs; retry broad simp only if its predicate normal form is changed.

2026-12-17 intermediate-offset helper attempt1 could not resolve the eligibility
definition or remainder-five theorem: the root's sibling import does not make
TwoGapIsolation visible inside ClusterGapCount. Adding that explicit acyclic
module import fixed attempt2. Reuse requires importing the defining module;
do not duplicate the remainder theorem to avoid an import.

2026-12-10 batch residue-count attempt1 failed only because the surjection
witness equality retained a lambda application while the rewrite target was
beta-reduced. `dsimp only at copyIndexMapsToStart` fixed the same proof on
attempt2; direct/full97 and standard axiom report pass. Normalize such witness
equalities before rw; retrying the unnormalized form needs changed frontend behavior.

2026-12-10 resume ticket patch failed atomically on an unmatched long Learning
Log row; no files changed. Retried using the stable table header after reading
the actual file, without changing the already verified source.

2026-12-10 a completed tool session was polled again and returned unknown process
id. No source changed; a fresh stage-theorem axiom report passed. Track consumed
session IDs and do not poll completed processes.

2026-12-10 inventory patch failed atomically on unmatched ticket text, then on
out-of-order hunks (Failed Paths appeared after Next Action in the patch).
No files changed. Read exact context and order hunks by their file position.
Runtime proof gates remained green85 throughout; this was patch bookkeeping.

2026-12-10 prime-Finset theorem attempt1 failed only because `rw` did not match
`prod id` against `prod (fun prime => prime)`. An explicit definitionally equal
`change` fixed the same theorem; attempt2 direct/full84 and axiom report pass.
Keep the normalization when transporting Finset.toList products.

2026-12-10 research probe: `List.prod_pos` and
`Nat.coprime_list_prod_right_iff` are not available under current imports.
The source bridge compiled first attempt; only a subsequent #check probe failed.
Corrected known-only probe/axiom report passed. Use available `List.prod_ne_zero`
and explicit product coprimality induction rather than silently adding imports.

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
§7 cumulative-sum boundary lemma failed 4 attempts (stop-and-ask; ONE root
cause): `partial` is a reserved Lean keyword (`partial def`) and appeared both
as the `List.scanl` lambda binder and as the theorem binder. (1) `∀ partial ∈
filterSevenCumulativeSums, ...` gave `unexpected token '∈'; expected 'lemma'` —
collateral damage after the parser derailed at `partial`. (2) Renaming only the
theorem binder still left `partial` in the lambda, so the same parse error
persisted. (3) Renaming both theorem binders to `cumulativeValue` but rewriting
the theorem with explicit parameters created a self-inflicted free-variable
`decide` error. (4) `decide +revert` then reported `Reduction got stuck at
List.decidableBAll ... filterSevenCumulativeSums` because the malformed `def`
had failed to parse. Fixed at160 by renaming the lambda binder `partial` ->
`accumulated` and restoring the closed `∀ cumulativeValue ∈
filterSevenCumulativeSums, ... := by decide`; no `unfold` or `+revert` required.
Lesson: always inspect the FIRST error column, not just the last; a bogus
`unexpected token` often points to an earlier reserved word.
§7 complete-period Finset sum: `decide` hit `maximum recursion depth`; `native_decide`
passed but introduced the nonstandard axiom `Lean.ofReduceBool` (axiom audit
rejected it). Fixed with `set_option maxRecDepth 100000 in decide`, which keeps
only standard axioms. Do NOT use `native_decide` in this project.
§7 cumulative boundary reduction: `rw [decomposition]` rewrote `boundary` on both
sides, including inside `boundary % 210`; fixed with `conv_lhs => rw [decomposition]`.
§7 cumulative shift induction: unqualified `rw [Finset.sum_range_succ, ...]` peeled
two successors from the left-hand sum via unification (`boundary + 210` as
`(boundary + 209) + 1`); fixed by naming `lhsStep`/`rhsStep` with explicit bounds.
§7 interval difference: `omega` treated `∑ x ∈ Finset.range start, f x` and
`(Finset.range start).sum f` as distinct atoms; fixed by rewriting with
`Finset.sum_range_add` and `add_sub_cancel_left` instead of `omega`.
§7 axiom audit at 171: running it as `lake env lean <mounted file>` failed
silently (exit 1, log containing only search-path noise) because in the pinned
image the freshly built oleans are not on the search path for file-mode runs
("unknown module prefix 'PrimeNumbers'"). A sed backreference escaping mistake
also generated literal `#print axioms PrimeNumbers.\1` lines in the script.
Fixed by piping the whole script (import plus one `#print axioms` line per
theorem) through `lake env lean --stdin` after `lake build` inside the same
container; the audit then ran green over all 171 declarations.
§7 signed-interval bridge attempt (compressed one-line proofs) failed 3 times
and broke the human-first standard: `Nat.cast_add` does not rewrite
`Int.ofNat` casts (use `Int.ofNat_add`); `Int.natCast_inj` does not match
literal numerals such as `(11 : Int)` (use `omega` or `change` to
`Int.ofNat` + `Int.ofNat.injEq`); `rw` on an iff inside an `if` condition
fails the Decidable motive (use `simp only`). Rewrote the theorem with
named typed facts, one step per line, and explicit cast-equivalence facts;
green. Do not compress rewrites into tactic chains.

## Open Concerns

2026-12-10 resumed: Critic review is available again and approved the ticket/
baseline refresh; fresh native93 passes. The prior resource error is historical,
not a mathematical failure or an active blocker. Continue the three-actor protocol.
Latest batch remains local/uncommitted; native full93 passes, new batch Docker
validation and PR refresh have not run yet. Publication files are untouched.

Selected Mathlib imports check. The user-approved cleanup exception
is narrow: repository source and publication artifacts remain protected.
Coverage beyond the finite spine requires explicit external-input
and open-estimate boundaries; no implementation bridge may be skipped silently.
Checked indices are Nat. No statement here formalizes signed copy indices or
the Scala implementation. No new publication citations were added.

## Next Action

Latest action: aggregate174/catalog/source/link/whitespace/preservation audit,
then exact six-file commit/push and reviewed draftPR67 refresh. Next mathematics
is actual chain-weight coefficient relations and nonnegative rational-scale
transport; the full article alpha_1 energy assertion is not yet closed.

Cast import is green: selected607/full1033 pass; both existing energy axiom
reports remain standard-only and Nat.cast_mul is available. Add the exact
reviewed conditional coefficient identity174, then audit before metadata.

Immediate prerequisite for174: import pinned Mathlib.Data.Nat.Cast.Basic alone,
check selected/full173 and unchanged energy axiom reports, then add the reviewed
CommRing coefficient identity as a separate declaration.

Latest operative target174: cleared coefficient identity in CommRing, from
3*layerWeight=7*populationScale and10*energyCoefficient=7*layerWeight derive
30*energyCoefficient=49*populationScale. Natural energy inequality173 passes
selected/full Docker and standard axioms; actual rational P_m transport pending.

Latest operative target: scale checked signed interval-square bound172 into
the denominator-cleared energy inequality. Direct591/full1033 Docker and
standard-only axiom audit pass. The Nat scale represents a nonnegative numerator;
it must not silently replace rational P_m. Coefficient/denominator transport
remains explicit pending work. Existing CI ticket remains untouched.

Current action: establish fresh Docker171 baseline, inspect pinned natAbs APIs,
then prove one signed interval-square bound in FilterSevenEnergy. After green,
scale the bound to the denominator-cleared Section7 energy estimate. Do not
stage or alter the unrelated CI ticket.

Save the reviewed153 checkpoint (ClusterProportion module, root import,
OBJECTS.md, lean/README.md, lean/GapDynamicsCoverage.md, ticket), push normally,
refresh PR67 to153, then continue with incoming-prime/common-period
reconciliation and §§5-9 finite reductions. Keep external analytic inputs and
open estimates explicit; keep article/PDF editions frozen until a sufficient
synchronized batch.

Save the reviewed150 checkpoint (BatchedGapSurvival partition, OBJECTS.md,
README.md, GapDynamicsCoverage.md, ticket), push normally, refresh PR67 to150,
then continue remaining first-article dependencies: accepted-position cluster
proportion law, incoming-prime/common-period reconciliation, and §§5-9 finite
reductions. Preserve external analytic inputs and open estimates explicitly;
keep article/PDF editions frozen until a sufficient synchronized batch.

Save the reviewed149 checkpoint (LocalWindowSurvival module, root import,
OBJECTS.md, lean/README.md, lean/GapDynamicsCoverage.md, ticket), push normally,
refresh PR67 body from145 to149, then continue with remaining first-article
dependencies: incoming-prime/common-period reconciliation, multi-batch/two-gap
partition refinements and accepted-position cluster proportion law. Keep
external analytic inputs and open estimates explicit; no article/PDF updates
until a sufficient synchronized batch.

Save the reviewed145 checkpoint (LocalFilterStrikes module, root import,
OBJECTS.md, lean/README.md, lean/GapDynamicsCoverage.md, ticket), push
normally, and refresh PR67 body from139 to145. Then STOP AND ASK before
starting §4.4 conditional threshold `G_local > A(r,Q) => G_surviving > 0`,
which now has both checked deletion capacity and exact strike count available.

Save the reviewed139 checkpoint (new LocalWindowDeletion module, root import,
OBJECTS.md, lean/README.md, lean/GapDynamicsCoverage.md, ticket), push normally,
refresh PR67 body from137 to139, then prove §4.3 exact accepted local strikes:
Bertrand next-prime bound, prime-multiplier characterization of accepted
multiples of r in `[Q, Q^2)`, and `A(r,Q) = pi(K) - pi(r-1)`. Keep the Bertrand
dependency explicit as an external input and do not assume local abundance.

Save the reviewed137 checkpoint (six files: new CyclicGapIsolation module,
import, OBJECTS.md, README.md, GapDynamicsCoverage.md, ticket), push normally,
and refresh PR67's body from130 to137 with the §4.2 actual periodic-removal
scope. Then resume actual finite-window deletion/counting with both endpoints
inside the eligible window, and incoming-prime strikes.

Current target: actual finite-window deletion/counting preserving Section4.4's
two-endpoints-inside condition, then exact accepted local prime strikes. Actual
periodic-filter disappearance137 is checked, but does not by itself identify a
new-prime operation on the old cyclic period. Use an expanded old population
where a complete-period application needs one; do not change acceptance to
coprimality with the new period before the filter has been applied.

Current micro-goal136: actual scanner after removal periodic modulo the chosen
period iff old cyclic membership and both endpoint residues retained. This does
not identify next-prime filtering with removal periodic modulo the old period;
that application requires a common expanded period. Audit article assumptions
against this boundary before claiming a missing formal bridge is math-only work.

Latest target: identify endpoint-hit selection with actual periodic-filter gap
disappearance. Actual canonical residue-removal capacity135 passes direct/full
Docker and standard axioms, including wraparound; local/window accounting pending.

Current isolation target: actual cyclic two-gaps sharing a literal natural endpoint
have equal starts, using checked endpoint eligibility132 and existing arithmetic
uniqueness. Direct/full Docker132 and standard axiom audit pass; work local.

Current execution target: save the verified130 safe-window checkpoint and refresh
PR67, then continue actual isolation/population correspondence and local strikes.
The exact two-endpoint certification130 passes selected/full Docker and standard
axiom audit. Article editions remain unchanged.
The127 checkpoint audit/commit/push/PR tasks below are completed; continued
work starts from their green state.

Current micro-goal (2026-12-17): finish the aggregate127 axiom/catalog/link/source/
preservation audits, commit/push the exact reviewed five-file checkpoint and
refresh draft PR67. Then continue safe-window primality certification (§4.1),
retaining remaining batching/proportion work as explicit coverage gaps.

Historical progression:
Historical progression follows.

§3.1 partial results are checked (one-period count, odd prime count, factor
two, two-factor CRT multiplicativity). Natural/ZMod count bridge now checks.
Binary, factor-list, prime-set and odd-prime-only product formulas now check.
Strict stage-cutoff specialization and scanner endpoint-membership equivalence
are checked87, as is the actual two-period survivor-list definition. Next one
definition for scanning and retaining first-period starts is checked too. Next
theorem is complete93: actual cyclic count for primes below stageHead>2. Required
Critic review is available again. Installed-filter equivalence94 and strict
global positivity95 and batch endpoint/window prerequisites through100 check.
The scanner-membership iff theorem is now checked101 after closing its final
conjunction explicitly (the `simp only` step did not fire; explicit projections
were used). Per-family batched survival is checked102: in one complete batch run
exactly the product of prime-minus-two lifted copies of a fixed old cyclic
two-gap survive as actual combined-period cyclic starts. Lifted copy families
from distinct old starts are checked103 to be disjoint by residue equality
modulo the old period. The global recurrence is now checked104:
`cyclic_two_gap_count_multiplies_by_prime_batch` proves
`G(oldPeriod * batch) = G(oldPeriod) * prod (p - 2)` by composing the cyclic-start/coprime-endpoint
count identity, the ZMod unit-pair multiplicativity, and the odd-prime-batch product.
The lifted-copy partition is now half-checked: decomposition into old start plus
in-range copy index (105) and the subset half of the partition identity (106).
Remaining for §3.3: the surviving-copy partition equality (the full family is not
contained in the combined starts; only the endpoint-surviving copies are) and its
cardinality consequence, then the multi-batch iteration. §3.4 has started:
`prime_filter_at_least_five_does_not_divide_cluster_offset_differences` is checked107
(the arithmetic core of four distinct (2,4,2) endpoint classes). The four strike
phases are now checked108 distinct (`cluster_endpoint_strike_phases_are_distinct`).
Exactly four struck copies (109) and `r - 4` surviving residue classes (110) are now checked.
The no-new-cluster core is now checked: among three consecutive offsets one is divisible by three (111), so with three dividing the period three consecutive values cannot all be coprime (112). Next: a cyclic cluster-start list and the `C_{rM} = (r - 4) C_M` recurrence, then the product over stages and the modulo-six base wheel.
Before publishing this batch, run Docker regression and the final aggregate
audit, commit/push and refresh draft PR67. Do not update articles until the
planned sufficient proof batch is ready for synchronized Markdown/LaTeX/PDF.

Validation: `just verify-lean PrimeNumbers/<Module>.lean` then `just verify-lean`
(with isolated elan env) green after each single lemma.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| Resumption at90e50ba1 | Aggregate174 axiom reports and all scoped passive/preservation audits pass; concrete PR174 body reviewed with rational/chain transport still pending. | Audit exact staged six files, commit/push normally and verify existing draft PR readback; preserve CI ticket. |
| Resumption at90e50ba1 | Conditional coefficient identity174 passes direct/full Docker first attempt; axiom audit propext only. Critic audited all3 Energy proofs: explicit typed facts/readability and scope pass. | Audit/save exact six-file checkpoint, then actual-chain and rational-scale transport. |
| Resumption at90e50ba1 | Cleared natural numerator-scale energy bound173 passes selected/full Docker first attempt and standard axioms; Critic actual-code readability audit passes. | Derive coefficient algebra, preserving rational-scale/denominator boundary rather than claiming the full article estimate. |
| Resumption at90e50ba1 | Signed squared-magnitude theorem172 passes direct/full Docker first attempt and standard axioms. | Multiply the natural bound by numerator scale and five, retaining the article coefficient transport boundary. |
| Resumption at90e50ba1 | Actual171 checkpoint supersedes earlier137 context and stale169 ticket instructions; signed interval bound is complete. | Preserve intervening work and unrelated CI ticket; verify baseline and continue Section7 energy arithmetic. |
| 2026-12-24 | §3.4 accepted-position proportion153 green: CRT unit transport gives coprime-period multiplicativity, and cross-multiplied natural arithmetic avoids needing the uncached Rat/Totient modules. Constructive positivity helper replaced repeated by_contra blocks. | Save and push153 checkpoint, refresh PR67, continue remaining finite reductions. |
| 2026-12-24 | §3.3 exact lifted-copy partition150 closes the second half of the split dependency; avoid `simp` with an equation whose left side is a variable (recursion depth), prefer explicit `rw [← equation]`. | Save and push150 checkpoint, refresh PR67, continue with accepted-position cluster proportion or remaining article dependencies. |
| 2026-12-24 | §4.4 conditional threshold149 green: pre-filter coprime values below cutoff are separated by at least two, local struck list length equals acceptedStrikeValues.card, and deletion capacity plus exact strike count yield `G_local > A(r,Q) => G_surviving > 0` with local abundance explicitly open. Selected/full Docker and standard-only axioms pass. | Save and push checkpoint, refresh PR67 to149, then continue remaining article dependencies with one lemma per green cycle. |
| 2026-12-24 | §4.3 exact accepted strikes145 green with Bertrand as explicit external premise; Bertrand.olean and PrimeCounting.olean are absent from the pinned Mathlib cache, so the strike count is a Finset cardinality of prime multipliers in [r, K]. Constructive SafeWindowPrimality certificate replaced by_contra on primality. Bijection needed three mechanical fixes. | Save145 checkpoint, refresh PR67, then STOP AND ASK before §4.4 threshold rather than retrying past the three-failure limit. |
| 2026-12-24 | Local window deletion capacity139 checked via checked adjacency/partition lemmas; private length-partition helper needed Nat.add_assoc/comm/left_comm in simp, and `List.Pairwise.nodup` requires an `IsIrrefl` instance (use strict `<` pairwise directly, not `!=`). Selected/full Docker and standard-only axioms pass. | Save139 checkpoint and refresh PR67; next prove §4.3 accepted local strikes with Bertrand explicit. |
| 2026-12-24 | Human-first readability pass on CyclicGapIsolation: naming the conjunction-reordering intermediate fact and documenting the HMod.hMod frontend requirement changed no proof content; selected/full Docker and all seven standard-only axiom reports stayed green. | Save the six-file137 checkpoint, push normally, update PR67 body to137; keep naming explicit intermediate facts for subsequent proofs. |
| 2026-12-17 | Actual periodic disappearance bound passes selected/full Docker137 first attempt and standard axioms. Article4.4 lines831 onward explicitly retain both endpoints inside the window, resolving the suspected boundary omission for that statement. | Build the finite-window population correspondence; keep incoming-prime/common-period assumptions explicit rather than claim every formal gap is mathematical. |
| 2026-12-17 | Actual periodic-removal scanner iff passes selected/full Docker136 first attempt and standard axioms. | Convert disappeared old starts to endpoint-hit selection, then apply the checked injection bound; keep incoming-prime expansion separate. |
| 2026-12-17 | User correctly challenged treating all formalization difficulty as translation. Periodic removal and an incoming prime filter have different periods. | Prove the exact periodic scanner bridge, then explicitly reconcile common-period and window hypotheses with the article. |
| 2026-12-17 | Actual canonical cyclic endpoint-hit capacity passes selected/full Docker135 first attempt and standard axioms. User asked about Markdown sufficiency: no flaw found in this argument; unformalized correspondence is distinct from missing mathematics. | Continue actual periodic removal/disappearance bridge, then local strike/window accounting. |
| 2026-12-17 | Modular actual cyclic isolation passes selected/full Docker134 and standard axioms after supported HMod normalization. | Inject endpoint-hit starts into removed residues without a two-period overcount proxy. |
| 2026-12-17 | Actual cyclic-gap literal endpoint uniqueness passes selected/full Docker133 first attempt and standard axioms. | Prove modular endpoint uniqueness using remainder-five starts and explicit offset cases. |
| 2026-12-17 | Actual cyclic gap endpoint eligibility passes selected/full Docker132 first attempt and standard axioms. | Prove shared natural-endpoint uniqueness; keep modular endpoint identification separate. |
| 2026-12-17 | Public coprime-to-filter-two/three bridge passes selected/full Docker131 first attempt with propext/Quot.sound. Missing historical Scala search path resolved via rg --files; existing local helper was the only Lean match. | Derive eligibility for actual cyclic gap endpoints, then isolate shared endpoints and count destroyed gaps. |
| 2026-12-17 | User resumed first-article completion; saved130 checkpoint confirmed. Existing isolation arithmetic needs actual-population eligibility transport. | Fresh Docker baseline, then one reusable coprime acceptance bridge before population/count proofs. |
| 2026-12-17 | Exact safe-window pair certificate passes selected1014/full1024 Docker130 first attempt; all3 safe proofs use only standard axioms. | Save reviewed six-file checkpoint; next actual isolation/local strike dependencies. |
| 2026-12-17 | Covered-prime safe-square certificate passes selected/full Docker129 first attempt and standard axioms. | Certify both endpoints using actual primes-below-cutoff product and strict right-endpoint bound. |
| 2026-12-17 | Small-prime-divisor below strict square bound passes selected1014/full1024 Docker128 first attempt and standard axioms. | Combine actual installed-prime coverage and product coprimality for primality certification. |
| 2026-12-17 | Saved a6ed0d25 and exact reviewed PR127 body confirmed after app restart; connector write403 required approved gh fallback, readback succeeded. | Start square-safe divisor dependency using minFac prime/divisor/square bound; publications remain frozen. |
| 2026-12-17 | Aggregate127 standard-only axioms and source/catalog/link/whitespace/preservation audits pass; Critic and Monitor approve exact five-file checkpoint. | Audit staged content, commit and normal-push, then update existing draft PR67 with reviewed progress/remaining work. |
| 2026-12-17 | Conditional actual cluster growth passes selected/full Docker127 first attempt and standard axioms. Critic audited the actual source diff: no semantic/readability blocker. | Aggregate all127 audits and save the reviewed checkpoint before safe-window certification; keep articles frozen. |
| 2026-12-17 | Actual complete-period cluster positivity passes selected/full Docker126 first attempt and standard axioms, including the base wheel. | Prove finite stagewise strict growth for incoming primes above five; retain explicit old-positive premise outside installed-prime representations. |
| 2026-12-17 | Strict primes-below-stage actual cluster product passes selected/full Docker125 first attempt and standard axioms; only3<head required, no head primality. | Prove explicit complete-period positivity, then growth and the next certification dependencies. |
| 2026-12-17 | Installed-prime actual cluster product passes selected/full Docker124 and standard axiom audit after explicit insert-membership proof. | Specialize strict article cutoff and prove complete-cycle positivity, keeping local abundance separate. |
| 2026-12-17 | Actual finite prime-batch product passes selected/full Docker123 first attempt and standard axiom audit. Monitor resource error followed a valid gate; normal retry after user continuation restored review. | Derive installed-prime factorization and exact article product, then strict stage specialization. |
| 2026-12-17 | Actual global cyclic cluster recurrence passes selected/full Docker122 first attempt and standard axioms; full population, family sizes, disjointness and multiplicity all derived. | Iterate from exact base6 over finite incoming prime sets, then specialize to installed primes/stage cutoffs. |
| 2026-12-17 | Actual cyclic cluster Nodup passes selected/full Docker121 and standard axioms. Finset.card_biUnion/sum_const_nat exact imported APIs confirmed. | Prove global recurrence from full union, actual distinct-family sizes, canonical-family disjointness and occurrence-preserving counts. |
| 2026-12-17 | Full combined-period cluster family union equality passes selected/full Docker120 first attempt and standard axiom audit, including all four endpoint projections. | Prove duplicate freedom, use existing disjoint-lift theorem, and sum the checked per-family counts. |
| 2026-12-17 | Distinct actual per-family cluster-start count passes selected/full Docker119 first attempt and standard axiom audit; period positivity derived from occurrence. | Prove every new cluster projects to an old cluster by quotient/remainder decomposition, then sum disjoint surviving families. |
| 2026-12-17 | Actual old cluster family has exactly filter-minus-four surviving copy indices; selected/full Docker118 first-attempt green and standard axioms. | Prove distinct actual start count by affine-map injectivity, then global population partition. |
| 2026-12-17 | Four-endpoint natural complete-run survivor count passes selected/full Docker117 first attempt and standard axiom audit. | Compose with actual copied-cluster occurrence; preserve index-count versus distinct-start distinction. |
| 2026-12-17 | Copied actual cyclic cluster occurrence iff four batch endpoint conditions passes selected/full Docker116 first attempt and standard axiom audit. | Transport the existing four-strike residue count to natural copy runs before actual-family composition. |
| 2026-12-17 | Existing BatchedGapSurvival import passes selected1017/full1023; aggregate115 axiom reports contain only standard axioms. | Reuse the lift-window bound and explicit product-coprimality projections for actual copied-cluster occurrence. |
| 2026-12-17 | Actual cyclic cluster membership iff four endpoints passes selected/full Docker115 and standard axiom audit after explicit positive if_pos closure. | Reuse lift-window bound, retain old endpoint coprimality under copying, then count actual surviving families. |
| 2026-12-17 | Intermediate-offset rejection passes selected1016/full1023 Docker and standard axiom audit114 after explicit module import. | Prove exact-window cluster membership iff four endpoint conditions under6-divisibility. |
| 2026-12-17 | Exact period-six cluster list `[5]` passes selected/full Docker and axiom audit [propext];113 declarations checked. | Reuse the existing eligible-two-gap remainder-five theorem to rule out intermediate survivors; recurrence remains pending. |
| 2026-12-17 | Concrete cyclic cluster definition passes selected1014/full1023 Docker gates; theorem count112 unchanged. | Prove exact base6 enumeration. Two metadata patches failed atomically: out-of-order hunks and incomplete table-row context; retry only with complete matching lines in file order. |
| 2026-12-17 | Actual HEAD includes later agent work through112; stale100/local-uncommitted summary was superseded. Temporary native binaries are absent. | Preserve committed work; establish fresh baseline using the reviewed Docker runner before the cluster model. |
| 2026-12-10 | Lifted canonical-start combined-period bound direct/full PASS100 first attempt, propext only. | Prove actual copied cyclic scanner membership iff batch endpoint survival, deriving every window/parity premise. |
| 2026-12-10 | Simultaneous odd-prime batch endpoint survivor product direct/full PASS99 first attempt, standard axioms; empty batch retained. | Bound lifted starts in the new period, then connect actual cyclic scanner family survival and cardinalities. |
| 2026-12-10 | Natural translated complete batch-run endpoint count direct/full PASS98 first attempt, standard axioms; explicit casts proved before transport. | Evaluate simultaneous odd-prime batch filters, then actual copied-gap population. |
| 2026-12-10 | Copied residue survivor count direct/full PASS97 on attempt2; only failure was unnormalized lambda in surjection equality, fixed locally. Standard axioms. | Transport to complete natural copy runs with explicit cast/endpoint equivalence. |
| 2026-12-10 | Affine copied-residue permutation direct/full PASS96 first attempt; propext/Quot.sound only. Root import added after direct module green. | Transport finite copied-survivor count under the actual bijection, then evaluate the prime-batch product. |
| 2026-12-10 | Complete-period global positivity direct/full PASS95 first attempt, standard axioms; empty odd-prime product included. | Begin batched per-family count with affine residue permutation under coprimality. |
| 2026-12-10 | Installed-filter/coprimality equivalence direct/full PASS94 first attempt, standard axioms. Unit-multiplication and additive-translation equivalence APIs available for upcoming batch proof. | Prove finite global positivity, then modular copy-index permutation for a composite batch modulus. |
| 2026-12-10 | Resumed native93 baseline passes unchanged. Product-coprimality and per-prime nondivisibility library bodies inspected. | Prove exact installed-filter equivalence before batched survival. |
| 2026-12-10 | User confirmed credits and requested continuation; Critic resume review passes and required reviewer is available again. Resume patch context corrected after atomic failure. | Refresh93 baseline, then formalize installed-filter/coprimality equivalence and continue batched survival. |
| 2026-12-10 | User requests continued readable first-article proof dependencies, then one synchronized article batch. HEAD6450a985 has79 declarations and two-factor CRT. | Refresh stale handoff, establish fresh baseline, research finite-product count with endpoint coprimality. |
| 2026-12-10 | Fresh79 baseline and natural-range count definition direct/full checks pass; composite moduli use coprimality at both endpoints. | Prove explicit ZMod bridge before reusing CRT and list induction. |
| 2026-12-10 | Natural/ZMod cardinality bridge direct/full PASS80 first attempt, standard axioms only. Two queried product helper names are not imported; corrected known-only probe green. | Transport binary CRT to natural count, then use available product facts for induction. |
| 2026-12-10 | Binary natural count multiplicativity direct/full PASS81 first attempt, standard axioms only. Re-read pinned product-coprimality library proof. | Reuse it via one explicit import before finite-list induction; do not duplicate the library lemma. |
| 2026-12-10 | Pinned product-coprimality import direct/full81 passes; known API available and all81 axiom reports byte-identical. | Prove general nonzero pairwise-coprime factor-list count by induction, with empty product1. |
| 2026-12-10 | General factor-list count direct/full PASS82 first attempt; period-one empty-product case kernel-checked. | Evaluate prime factors including2, then specialize to distinct prime products and actual gap populations. |
| 2026-12-10 | Prime-factor formula direct/full PASS83 first attempt; standard axioms. Inspected and checked APIs for Finset.toList, pairwise coprimality of distinct primes, and product transport. | Specialize generic factor counting to a finite prime set; then remove the unit contribution of factor2. |
| 2026-12-10 | Prime-set product direct/full PASS84 on attempt2; only failure was rw's id/lambda mismatch, fixed with explicit change. Standard axioms. | Express the odd-prime-only product, then stage primorial and actual cyclic population bridge. |
| 2026-12-10 | Odd-prime-only article-form count direct/full PASS85 first attempt, standard axioms; factor2 and empty products explicit. Inventory patch corrected after two atomic context/order failures. | Instantiate strict stage cutoff, then prove actual cyclic gap correspondence. |
| 2026-12-10 | Strict primes-below-stage formula direct/full PASS86 first attempt, standard axioms; all cutoffs and empty products covered. Completed-session poll corrected by fresh audit. | Prove scanner endpoint-membership equivalence, then actual cyclic population count with factor2 explicit. |
| 2026-12-10 | Scanner membership iff both endpoints in a two-separated source direct/full PASS87 first attempt, standard axioms. | Construct actual ordered coprime survivors over two periods, scan and retain first-period starts to include the cyclic boundary. |
| 2026-12-10 | Actual coprime accepted list in range(2*period) definition direct/full87 passes. | Define first-period cyclic scanner window, then prove even-period source separation and membership criterion. |
| 2026-12-10 | Concrete first-period cyclic scanner definition direct/full87 passes, with second-period right endpoints retained. | Derive source separation from evenness, then prove exact cyclic membership/count under period≥2. |
| 2026-12-10 | Actual survivor separation direct/full PASS88 first attempt, standard axioms; range ordering and odd eligibility derived. | Prove exact cyclic scanner membership iff canonical coprime endpoints, with explicit period≥2 bound. |
| 2026-12-10 | Actual cyclic membership direct/full PASS89, standard axioms. Initial direct proof had an unused-bound warning; explicit three-step endpoint bound uses the public premise and checks cleanly. | Prove actual scanner Nodup before list-length/residue-cardinality correspondence. |
| 2026-12-10 | Actual cyclic scanner Nodup direct/full PASS90 first attempt, standard axioms. | Convert list length to the canonical endpoint-residue count, preserving occurrence multiplicity. |
| 2026-12-10 | Actual cyclic list length equals canonical residue count direct/full PASS91 first attempt, standard axioms. | Compose installed-prime count while deriving evenness/nonzero/lower-bound premises from actual factor2 membership. |
| 2026-12-10 | Installed-prime actual cyclic count direct/full PASS92 first attempt, standard axioms. Kernel examples period2=[1], period30=[11,17,29] include wrapping starts. | Specialize actual count to strict stage cutoff, then continue remaining article dependencies. |
| 2026-12-10 | Actual strict-stage cyclic count direct/full PASS93 first attempt, standard axioms. User requested summary; Critic reported usage limit after its93 approval. | Record verified local checkpoint; new proof edits await required reviewer availability. Articles remain unchanged. |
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
| 2026-12-24 | §7 residue list, centered-weight list, and complete-period cancellation checked (158 declarations, green full Docker, commits `04d7fe7e`, `40d73a82`). Cumulative-sum boundary lemma then failed 4 attempts (reserved `partial` keyword; `decide` with free variables; `decide +revert` stuck on opaque def). | STOPPED per stop-and-ask rule; need user decision before touching `FilterSevenLocalization.lean` again. Candidate fix recorded in Failed Paths. |
| 2026-12-24 | User asked for explanation; single root cause identified as reserved `partial` keyword, all other errors collateral. Renamed lambda binder to `accumulated`, restored closed `∀ cumulativeValue ∈ ... := by decide`; full Docker green at160, standard axioms only. | Committing green §7 checkpoint; adding repo rule forbidding protected/reserved names next. |
| 2026-12-24/25 | Added `no-protected-names` rule to AGENTS.md and LEARNINGS.md §9.5 (commits `7a1cb42f`, `a50df910`). Then checked §7 finite natural-interval localization in `FilterSevenIntervalBound.lean`: period 210, complete-period cancellation, boundary range [-8,10], residue reduction, and [-18,18] interval bound; full Docker green at169, axiom audit standard only. | Next: signed integer intervals via period-210 translation; record `native_decide` axiom pitfall and omega notation-atom pitfall (done in Failed Paths). |
| 2026-12-25 | User flagged compressed one-line proofs in recent module; reviewed durable human-first guideline (`lean/README.md`, readability ticket). Rewrote `filter_seven_int_weight_matches_nat_weight` with named typed intermediate facts, one rewrite per line, explicit cast-equivalence facts and descriptive binders; green at170 (selected module). | Add signed integer interval bound next; then clean compressed chains in the earlier part of `FilterSevenIntervalBound.lean` in separate green cycles. |
| 2026-12-25 | Diagnosed the silent axiom-audit failure (file-mode `lake env lean` lacks fresh oleans in the pinned image; plus a sed backreference bug) and re-ran it via the `--stdin` pattern: all 171 declarations depend only on propext, Classical.choice, Quot.sound. Finished the human-first cleanup of all compressed proofs in FilterSevenIntervalBound.lean (period lemma, both inductions, residue dependence, interval difference, interval bound) — each green; full Docker build and docs (OBJECTS.md, lean/README.md, GapDynamicsCoverage.md) updated to 171. | Commit/push the 171 checkpoint and refresh PR #67 body; then Section 7 alpha_1 = 49 P_m / 30 in cross-multiplied natural form. |
