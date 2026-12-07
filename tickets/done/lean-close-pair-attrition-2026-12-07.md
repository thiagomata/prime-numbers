# Lean Raw Close-Pair Attrition

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete

## START HERE

Completed: actual ordered-subsequence and filtering attrition bounds, threshold
monotonicity, advertised subtraction form, and sharpness. Nine new theorems;
twenty-two total. Article updates remain deferred.

## Goal

For old gap starts and an ordered retained subsequence after H removals,
prove that a nondecreasing strict distance threshold leaves at least the old
qualifying adjacent-pair count minus 2H. Include executable filtering and the
sharp three-start example without assuming actual sieve abundance.

## Strategy

Define the actual linear-path adjacent-pair count. Prove head-extension bounds,
then arbitrary single-start removal loses at most two pairs. Strengthen the
subsequence theorem by quantifying a common prefix; this makes List.Sublist
induction work when a shared first start is retained. Prove threshold monotonicity
and compose the inequalities. Use a Nat additive bound before deriving truncated
subtraction. Reuse the core filter_sublist bridge, not a custom transition model.
One reviewed declaration per direct-check/full-build cycle. Readability first.

## Related Tickets

- [Readability](../done/lean-readability-first-2026-12-07.md): naming standards,
  thirteen unchanged proofs/axiom sets, frozen article hashes.
- [Gap invariant batch](../done/lean-gap-invariants-batch-2026-12-07.md): isolation
  and deletion counting facts; preserve their checked meanings.
- [Property catalog](../active/sieve-sequence-property-catalog.md): canonical raw close-pair
  attrition property and matching-attrition counterpart.
- [Cumulative shot review](../active/cumulative-max-shot-survival-proposal-2026-10-23.md):
  conditional capacity results do not prove their abundance premises.

## Related Property

`properties/sieve-sequence/filtering-attrition-bound-raw-close-pairs.md`.
Read it fully, including strict thresholds, sorted-start domain, sharpness,
and absence of any monotonicity or reconstruction conclusion.

## Current State

Complete. Nine new readable theorems and the actual adjacent-count definition
are imported by the root. Every new proof passed its first direct/full check.
All22 theorem audits pass: prior13 axiom sets unchanged, new general results
use standard propext/Quot.sound, concrete kernel-decide sharpness is axiom-free.
All25 frozen article/LaTeX/PDF/archive hashes are unchanged. Exact updated README
commands pass, OBJECTS catalogs all22, and final whitespace/links checks pass.
No source edits after the final proof audit; articles/property statuses deferred.

### Verified milestones

Same branch, existing uncommitted work preserved. Thirteen Lean theorems check
after the readability pass. Full Scala/OBJECTS search found no raw attrition
proof. Bootstrap Critic/Monitor PASS; current build baseline and relevant core
lemma-body reads now pass. Count/head-bound plans received Critic/Monitor PASS
for separate checked cycles. No new source or article edits yet.
Count definition now passes direct check, is imported by the root, and full
build is green. It counts exactly strict qualifying linear adjacent pairs.
Prepending-does-not-decrease lemma checks first attempt, direct and full build.
Prepending-adds-at-most-one also checks first attempt. Arbitrary single-start
removal theorem has reviewed prefix induction and is the next target.
Arbitrary single-start removal checks first attempt, direct and full build.
The strengthened actual Sublist theorem is reviewed and next.
Strengthened actual ordered-subsequence theorem checks first attempt, direct
and full build, using exact length-based deletion count and common prefix.
Five finishing declarations reviewed for separate green cycles.
Threshold monotonicity checks first attempt, direct/full build, with strict
qualification preserved by the explicit old-threshold <= new-threshold premise.
Additive headline bound checks first attempt for actual ordered subsequences
and nondecreasing threshold, with exact old-length minus retained-length H.
Advertised Nat subtraction lower bound also checks first attempt; it truncates
negative lower bounds to zero and makes no positivity/monotonicity claim.
Actual List.filter specialization checks first attempt via core filter_sublist,
without any custom deletion-chain hypothesis.
Concrete filtering sharpness equality checks first attempt with kernel decide,
and has no axiom dependencies. All nine new theorems check; twenty-two total.
All22 axiom reports audited: general attrition uses only propext/Quot.sound,
prior13 axiom sets unchanged, and all25 frozen publication hashes unchanged.
Critic final semantic/readability review and Monitor proof post-check pass.

## Expected State

Checked count function, ordered-subsequence attrition theorem, threshold
monotonicity, filtering specialization and sharpness witness. Mathematical
scope explicit; article and PDF evidence updates remain deferred.

## Validation

- Current full Lean build and prior theorem audits remain green.
- Search/read existing relevant Scala/core lemmas before new declarations.
- Direct module check and imported full build after each declaration.
- Headline axiom audits: standard Lean axioms only, no holes/custom axioms.
- Retain prior thirteen theorem signatures/axiom sets and article hashes.
- Final README/catalog/whitespace/link updates after proof batch is green.
- No Scala/Python/build recipe changes, so no ecosystem regression outside Lean.

## Alternatives and Risks

Direct naive subsequence induction loses track of the edge from a kept head
to its successor; quantify an arbitrary common prefix in the induction theorem.
A custom deletion chain was considered but would require a subsequence bridge;
the common-prefix proof uses core List.Sublist directly.
The count is for a linear path, not a cyclic closing edge. Nat subtraction of
starts agrees with distance on sorted starts; structural loss bound also holds
for arbitrary lists using that expression. Keep strict comparison (<), not <=.
H is exactly old.length-retained.length, justified by the subsequence relation.

## What is Learned

The user explicitly asked to continue, and readable code remains primary.
Per-property article edits must not interrupt proof progress. The two-incidence
argument is purely finite and needs no new external dependency.

## Failed Paths

No failed proof attempts. Pre-empted naive List.Sublist induction without a prefix:
kept-head adjacency may change when its successor is removed. Retry only with
a stronger invariant controlling that prefix edge.
Two bootstrap ticket patches made no changes: one used stale context; the next
placed a related-ticket hunk before the already-processed Current State region.
Re-read the ticket and order hunks by source position. No proof attempt occurred.

## Open Concerns

No blocker remains for this finite property. Linear path and Nat-distance
interpretation are explicit; no cyclic closing edge, local-abundance, count
monotonicity, actual prime-filter realization, or infinite-survival claim.
The matching-attrition counterpart is not included in this raw-count proof.
Publication/property-note source citations remain deferred by user instruction.

## Next Action

Complete. Continue later code work with another exact finite property, retaining
readability-first conventions and deferred combined article publication updates.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User said keep going. Read raw/matching attrition and alternative property notes; finite raw attrition gives a clear code-first target. Bootstrap review passes. | Establish baseline and inspect exact core interfaces. |
| 2026-12-07 | Baseline build green; core subsequence/length/filter/append bodies and related ticket read. Count and head bounds reviewed. | Define actual count, then verify each head bound. |
| 2026-12-07 | Count recursion checks; root import/build green. | Verify prepending cannot decrease the count. |
| 2026-12-07 | First head-extension bound checks on first attempt. | Verify prepending adds at most one pair. |
| 2026-12-07 | Second head-extension bound checks on first attempt; arbitrary removal proof reviewed. | Prove deleting one internal start loses at most two edges. |
| 2026-12-07 | Arbitrary internal-start removal theorem checks first attempt; exact core Sublist binder order confirmed. | Prove finite ordered-subsequence loss with common-prefix invariant. |
| 2026-12-07 | Strengthened actual Sublist attrition theorem checks first attempt. Five finishing plans reviewed. | Account for nondecreasing strict distance threshold. |
| 2026-12-07 | Threshold monotonicity checks first attempt without additional assumptions. | Compose actual deletion bound with threshold increase. |
| 2026-12-07 | Additive raw attrition headline checks first attempt. | Derive the advertised truncated-subtraction lower bound. |
| 2026-12-07 | Nat subtraction form checks first attempt. | Specialize to actual executable list filtering. |
| 2026-12-07 | Executable filtering specialization checks first attempt. | Verify concrete sharpness example with actual middle-start filter. |
| 2026-12-07 | Sharpness kernel-decide proof passes first attempt, axiom-free. All22 audited; prior13 dependencies and25 publication hashes unchanged. | Finalize checked code-batch metadata; articles remain deferred. |
| 2026-12-07 | Lean README now records four groups/22theorems and exact raw attrition scope; documented build/axiom commands pass. OBJECTS covers all22; whitespace/local links and unrelated-ticket preservation pass. | Complete and archive ticket; no publication changes. |
