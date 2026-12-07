# Lean Close-Pair Matching Attrition

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete

## START HERE

Completed: true maximum semantics, ordered-subsequence/filter coefficient-one
attrition, threshold preservation, subtraction form, and sharpness. Twelve new
theorems, thirty-four total. Publication updates remain deferred.

## Goal

Check maximum disjoint qualifying adjacent-pair count and prove its ordered
subsequence/filter lower bound under a nondecreasing strict distance threshold.
Prove both maximum upper bound and attainment, plus the sharp one-edge example.

## Strategy

Define a positional path-matching witness by skipping one start or selecting
an adjacent qualifying pair and consuming both starts. Define skip/take dynamic
programming maximum size. Establish its upper-bound and attainment semantics
before claiming a checked maximum. Prove head bounds, arbitrary single removal
loss<=1, common-prefix Sublist induction, threshold monotonicity, final additive
and subtraction bounds, filter specialization, and sharpness.
The two-tail DP branches require length/functional induction, not a missing IH.
One reviewed declaration per direct/full green cycle. Readability takes priority.

## Related Tickets

- [Raw attrition](../done/lean-close-pair-attrition-2026-12-07.md): actual strict
  linear count, ordered-subsequence/common-prefix technique, coefficient two.
- [Readability](../done/lean-readability-first-2026-12-07.md): durable naming
  conventions, original thirteen axiom sets, frozen publication hashes.
- [Cumulative shot review](../active/cumulative-max-shot-survival-proposal-2026-10-23.md):
  matching attrition does not establish the required abundance/reconstruction.

## Related Property

`properties/sieve-sequence/filtering-attrition-bound-close-pair-matching.md`
read fully, including strict thresholds and sharpness [5,11] -> [5] at threshold8.

## Current State

Complete. Witness model and DP are imported by the root; both universal size
upperbound and attaining-witness proofs establish actual maximum semantics.
All12 new theorems passed first direct/full attempts. Ordered-subsequence and
actual filtering bounds use exact removed-length count and nondecreasing strict
threshold. Concrete [5,11] -> [5] sharpness is checked by kernel decide.
Full34 audit passes, prior22 axiom sets unchanged, all25 frozen publication
hashes unchanged. New Lean README coverage/commands and OBJECTS inventory pass;
all34 names, local links, untracked whitespace and unrelated-ticket preservation
checked. No article edits or source changes after final proof audit.

### Verified milestones

Same branch/uncommitted work preserved. Twenty-two prior theorem declarations
check. Scala/OBJECTS search found no matching attrition implementation. Bootstrap
Critic/Monitor PASS; exact core maximum/induction interfaces need inspection.
Baseline22/theorem audit and25 publication hashes recorded green. Read core
Nat maximum bounds/equalities; two-tail proof induction remains explicit.
Witness model, DP candidate and first head bound reviewed for separate cycles.
No new matching code yet. DP will not be called a proved maximum until upper
bound and attainment both check.
Positional witness definition passes direct check and imported root build.
Skip/take DP definition terminates and checks directly/in root. Maximum
semantics remain pending upperbound+attainment, not inferred from its name.
Head nondecrease lemma passes direct/full checks. The universal witness bound
and exact-size attainment have reviewed proofs, with both smaller-tail calls
and explicit length termination for attainment.
Universal witness-size upperbound passes direct/full checks first attempt.
Attainment is the remaining maximum-semantics obligation.
Exact-size attainment also checks first attempt with both recursive tails and
length termination. DP is now a proved actual maximum over all positional
QualifyingPathMatching witnesses. Head-upper and one-removal plans reviewed.
Head-upper lemma checks first attempt, direct/full build; prepend adds at most
one to the actual maximum while retaining every skipped-tail matching.
Arbitrary internal single-removal coefficient-one bound checks first attempt,
including both skip/take shorter-prefix calls and length termination. Sublist
and semantic threshold proofs reviewed for three separate cycles.
Actual ordered-subsequence coefficient-one loss with any common prefix checks
first attempt, direct/full build, using exact old-minus-retained length count.
Threshold transport of actual matching witnesses checks first attempt, keeping
the same cardinality and selected path positions.
Maximum threshold monotonicity checks first attempt by transporting an attained
old maximum and using the checked new universal upperbound. Final4 reviewed.
Full additive coefficient-one attrition headline checks first attempt for
actual ordered subsequences with explicit nondecreasing threshold.
Advertised truncated Nat subtraction lower bound checks first attempt.
Actual List.filter specialization checks first attempt via checked Sublist bridge.
Sharpness [5,11] -> [5] checks first attempt by kernel decide, without axioms.
All12 new theorems passed first attempts; full34 audit passes, prior22 exact
axiom sets preserved, all25 publication hashes unchanged. Witness threshold
transport is also axiom-free; universal witness bound/head lower use propext;
remaining general matching results use propext/Quot.sound. Final reviews pass.

## Expected State

Actual maximum semantics, finite matching attrition for Sublist/List.filter,
correct sharpness, honest scope/catalogs, and continued frozen article editions.

## Validation

- Baseline full Lean build, all22 current axiom sets, publication hashes.
- Read existing .holds/core lemmas before every new proof strategy.
- Direct module + root build after one definition/theorem at a time.
- Prove maximum upper bound and attainment separately; do not substitute proxy.
- Audit all theorem axioms, no holes/custom axioms/native_decide/operator token.
- Retain prior22 dependencies and frozen article/LaTeX/PDF/archive bytes.
- Final Lean-local coverage/catalog/link/whitespace checks; no article edits.
- No Scala/Python/build recipe modifications: Lean-only gates apply.

## Alternatives and Risks

Witnesses use disjoint list positions; duplicate-valued arbitrary lists do not
turn positional disjointness into distinct numerical values. Sorted unique
starts recover the original mathematical interpretation. Linear path only.
Greedy size could work but requires an exchange proof; explicit skip/take max
makes the maximum obligation visible. Both witness upperbound and attainment
are mandatory. Prefix deletion proof needs both one-tail and two-tail bounds.

## What is Learned

Raw attrition's coefficient two counts incident edges; a matching chooses at
most one edge incident to each start. Threshold increase and new adjacencies
may help but are not assumed to force monotonicity or abundance.

## Failed Paths

No failed proof attempts. Pre-empt ordinary one-tail induction for DP/long-prefix cases:
the take branch recurses on the tail of the tail. Retry only with both needed
induction hypotheses, functional induction, or a justified length induction.

## Open Concerns

No blocker remains for this finite property. Matching is positional on a linear
path; sorted distinct starts give the original value interpretation. The bound
permits zero retained size and does not establish growth/monotonicity under
deletion, positive reconstruction, or actual prime-filter/Scala realization.
Matching property-note/article source citations remain deferred by user request.

## Next Action

Complete. Future code work can select another finite registry property, following
readability-first standards and retaining deferred combined article updates.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User requested continuation. Read matching property and prior code/tickets; bootstrap architecture reviewed. | Establish baseline and inspect maximum/induction interfaces. |
| 2026-12-07 | Baseline22 and25 hashes green; core max lemmas read and first3 declarations reviewed. | Define positional matching witness and candidate DP separately. |
| 2026-12-07 | Witness model checks; selecting consumes two adjacent positions and prevents endpoint reuse. Root build green. | Define skip/take candidate maximum size. |
| 2026-12-07 | DP recursion checks and terminates with both smaller-list branches. | Verify prepending cannot reduce the candidate value. |
| 2026-12-07 | Head nondecrease checks first attempt; exact semantic proofs reviewed. | Prove all witness sizes bounded, then attainment. |
| 2026-12-07 | Every qualifying witness size is bounded by DP, checked first attempt. | Construct a witness attaining the computed size. |
| 2026-12-07 | Computed size is attained, checked first attempt; true maximum semantics established. | Prove head upper bound, then single-deletion coefficient one. |
| 2026-12-07 | Head upper bound checks first attempt using checked tail monotonicity and max alternatives. | Prove arbitrary internal deletion loses at most one matching edge. |
| 2026-12-07 | Arbitrary internal deletion bound checks first attempt with both DP branches covered. | Lift to exact ordered subsequences and increasing thresholds. |
| 2026-12-07 | Actual Sublist/common-prefix coefficient-one loss checks first attempt. | Transport matching witnesses across threshold increase. |
| 2026-12-07 | Witness threshold transport checks first attempt. | Derive computed maximum monotonicity from matching semantics. |
| 2026-12-07 | Semantic maximum threshold monotonicity checks first attempt; final4 plans reviewed. | Compose full coefficient-one attrition bound. |
| 2026-12-07 | Additive matching attrition headline checks first attempt. | Derive advertised Nat subtraction form. |
| 2026-12-07 | Nat subtraction matching bound checks first attempt. | Specialize to actual executable filtering. |
| 2026-12-07 | Actual filtering coefficient-one matching bound checks first attempt. | Verify sharp one-edge deletion example. |
| 2026-12-07 | Sharpness passes axiom-free first attempt; all34 audited, prior22 and25 frozen hashes preserved. | Finalize checked batch metadata without article edits. |
| 2026-12-07 | README records five groups/34theorems with maximum semantics and exact axioms; documented commands pass. OBJECTS covers all34, whitespace/local links and preserved unrelated ticket pass. | Complete ticket and archive; articles remain frozen. |
