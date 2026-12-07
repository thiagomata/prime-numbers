# Lean Gap Invariants — Code-First Batch

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete — two-property code batch

## START HERE

Completed: Absence Stability and 2-Gap Isolation in explicit finite models.
Twelve new theorems added; thirteen total with rotation. Article updates remain
deferred until a later batch, per user instruction.

## Goal

Extend the checked Lean code with reusable finite gap invariants, including
precise model premises and scope. Preserve prior work on the current branch.

## Strategy

Use core Lean arithmetic/list proofs where available. First model contiguous
nonempty copy/merge blocks, then derive a lower-bound invariant and absence
of 2-gaps through repeated/rotated input and finite transition chains. Next
formalize exclusion of overlapping 2-gaps after filtering 3, with its exact
finite counting consequence if the model supports it. Search existing proofs
before adding any lemma; validate one reviewed declaration per cycle.

## Related Tickets

- [Lean pilot](../done/lean-math-articles-pilot-2026-12-07.md): core-only project,
  pinned Lean 4.19.0; direct checks before root import; inspect theorem axioms.
- [Citation sync](../done/gap-dynamics-lean-citation-sync-2026-12-07.md): prior
  article/PDF work is complete and must remain untouched during this batch.
- [Property catalog](../active/sieve-sequence-property-catalog.md): existing registry
  includes Absence Stability and 2-Gap Isolation.

## Current State

Batch complete: all thirteen theorem declarations check and are imported by
the root library. Absence covers any finite structural copy/merge chain;
isolation covers no overlap, endpoint uniqueness, six-spacing, exact residue
five modulo six, and the finite destruction-count bound. All axiom audits use
only standard propext, Quot.sound, and (for finite counting) Classical.choice.
No proof holes/custom axioms/native_decide/forbidden operator found.
Documented commands, whitespace/local links, and OBJECTS coverage pass. Durable
proof pitfalls are promoted to lean/README.md. No article/PDF/source-archive
or property publication status was changed; retained archive fidelity passes.
Actual prime-filter/Scala realization remains outside the checked scope.

### Checked milestones

Branch `codex/lean-math-articles-pilot` contains uncommitted pilot, article sync,
and unrelated untracked general-gap ticket. One existing Lean theorem checks
rotation multiplicity. Read both target property notes and relevant article
math. Existing .holds search finds Scala telescoping/merged-gap support, not
the whole packaged absence or isolation theorem. Bootstrap reviews pass;
current Lean baseline passes (`lake build`, existing axioms `[propext]`).
Reviewed CopyMergeStep model explicitly retains repetition, rotation, full
contiguous partition into nonempty blocks, and output sums. Nat represents
the positive integer gap domain; no Scala refinement is asserted.
The model is imported by the root library. The positive-even/no-two lower
bound lemma passes direct check and integrated build. Three supporting
membership/sum/one-step transfer lemmas received sequential review approval.
`mem_rotated_repeated` now passes direct check and root build, tracing actual
rotated/repeated membership through take/drop recombination and flatten.
`nonempty_sum_ge` also passes direct check and root build on its first attempt.
`copy_merge_preserves_lower_bound` passes direct/root checks on first attempt,
using actual partition/output membership. Finite-chain model and its two
theorem plans have received Critic/Monitor PASS for separate checked cycles.
The CopyMergeChain definition passes direct/root checks.
Finite-chain lower-bound propagation also passes direct/root checks on first
attempt. Its implication carries the derived bound without parity assumptions
on intermediate states.
Absence headline now passes direct/root checks on first attempt and its axiom
report is `[propext, Quot.sound]`, standard Lean axioms without proof holes or
custom axioms. The full finite-chain conclusion is established for the model.
Isolation eligibility and three arithmetic lemma plans received review PASS.
AcceptedAfterThree definition direct check and root import/build pass.
No-overlap theorem passes direct/root checks on attempt 3. Arithmetic failure
was a concrete Omega frontend representation issue, resolved without changing
the theorem. Further isolation lemmas will reuse this checked no-overlap fact.
Shared-endpoint uniqueness passes direct/root checks on attempt 2, using
explicit local equality rewrites instead of ambiguous global substitution.
Six-spacing also passes direct/root checks on attempt 2, using constructive
Nat ordering and parity classification before the checked no-overlap theorem.
The generic finite-list injection bound checks first attempt and is imported
as an isolation dependency; integrated root build passes. Its proof removes
one head image and uses source distinctness to keep all tail images available.
The finite destroyed-count headline passes direct/root checks first attempt:
an actual removed endpoint is assigned injectively to each distinct destroyed
eligible start. Axiom audits of main results contain only standard propext,
Quot.sound, and (for counting) Classical.choice; no holes/custom axioms.

## Expected State

Checked modules imported by the root library, no proof holes/custom axioms,
exact property coverage recorded in Lean-local documentation at batch end.
Articles, LaTeX, PDF, source archive, and property-note publication statuses
receive no edits in this batch, per the user's latest explicit instruction.

## Assumptions and Validation

- Run current `lake build` and existing axiom report before modifying code.
- One declaration/lemma per edit, direct check and integrated build after each.
- Read core library lemma bodies and current Scala support before reuse.
- Inspect axioms for all public headline results; reject sorry/custom axioms.
- No Scala/Python code or shared recipe changes: no respective runtime gates.
- Record postponed article sections once at batch end without asking for
  per-property article permission. Preserve Markdown/PDF sync by editing neither.

## Alternatives and Risks

Prefer a structural contiguous-block model over an unconstrained arbitrary
membership relation. Repetition and rotation must not silently disappear from
the model. A theorem about the model is not yet a Scala refinement proof.
Arithmetic isolation is easier than its counting corollary; do not call the
full property complete until coverage boundaries are explicit.
Use natural gaps if helpful, but account explicitly for positive even values;
never silently substitute positivity for a missing hypothesis.

## What is Learned

User explicitly prefers code-first batches, with article updates postponed.
Existing core library contains list count/append/flatten/repetition machinery;
no new external dependency is needed for the initial finite invariants.

## Failed Paths

The pilot learned that unfolding rotateLeft leaves a
let binder: zeta-reduce before splitting. Do not repeat the failed bare split.
No-overlap attempt 1 rewrote divisibility and used bare omega; automation left
a quotient-lattice relaxation unresolved. Attempt 2 split on `Nat.mod start 3`
but failed with identical constraints because pinned Omega recognizes the
`HMod.hMod` expression head, not directly named `Nat.mod` (confirmed in
Lean/Elab/Tactic/Omega/Frontend.lean and OmegaM.lean). Attempt 3 used the same
residue split expressed with typed `HMod.hMod` and passed. Retry either earlier
form only if the frontend normalizes direct Nat.mod or has stronger lattice
handling. No other files changed while red; ticket failure record added after
green restoration. Own code never uses the forbidden modulo operator token.
Endpoint uniqueness attempt 1 failed because `subst x/y` chose an available
hit=start equality instead of the derived start=other+2 equation. Attempt 2
rewrote the intended equality explicitly inside simpa and passed. Retry broad
subst only if the desired equality is uniquely selected. A subsequent empty
ticket patch matched no context and made no changes; corrected using current
ticket text, with no impact on Lean verification.
Spacing attempt 1 used the unavailable `by_contra` tactic under import Init;
attempt 2 used existing Nat.le_of_not_gt and passed. Retry by_contra only if a
dependency providing that tactic is intentionally introduced; it is unnecessary
for this core-only proof.

## Open Concerns

No blocker remains for this batch. The actual prime-filter/Scala realization
bridge is not proved. Temporary toolchain cleanup may require reinstalling the
pinned release. Future article/property-note citation updates should be batched:
Gap Dynamics sections 3.6 and 4.2, with matching LaTeX/PDF and evidence statuses.

## Next Action

Batch complete. Next code work can select a finite residue/CRT counting property
from the registry in its own scoped ticket. Keep article updates deferred until
the user requests the later combined publication update.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User requests code-first property batch. Read target notes, discipline and learnings, searched existing .holds modules and related tickets; bootstrap reviews pass. | Establish Lean baseline, then formalize precise finite models. |
| 2026-12-07 | Lean baseline green. Read Scala merge/telescope bodies and core list lemmas; model and arithmetic lemma received Critic/Monitor PASS for separate checked cycles. | Add explicit model, then initial arithmetic fact. |
| 2026-12-07 | Explicit model and first arithmetic fact pass direct checks and root builds. Remaining supporting membership/sum/step plans reviewed. | Trace every merged block entry back to the old cycle. |
| 2026-12-07 | Repetition/rotation membership lemma checks on first attempt; no extra gap value can appear during expansion. | Check nonempty sum bound. |
| 2026-12-07 | Generic nonempty Nat block-sum bound checks on first attempt, with nonnegativity supplied by the natural-number domain. | Transfer lower bounds through actual CopyMergeStep fields. |
| 2026-12-07 | One-step lowerbound checks first attempt; exact finite chain and headline plans reviewed. | Define finite transitions and propagate the stronger invariant. |
| 2026-12-07 | Finite-chain definition compiles in the imported module. | Prove chain lower-bound propagation. |
| 2026-12-07 | Finite-chain lower-bound induction checks first attempt. | Derive absence using initial positive-even/no-two assumptions only. |
| 2026-12-07 | Absence headline checks first attempt; standard propext/Quot.sound audit only. Finite-chain property proved for explicit model. | Formalize post-2/post-3 endpoint exclusion and isolation, leaving counting pending. |
| 2026-12-07 | Explicit divisibility-based eligibility definition checks and is imported by the root. | Check impossibility of overlapping accepted pairs. |
| 2026-12-07 | No-overlap passed attempt 3 after two automation failures; pinned Omega syntactically recognizes HMod.hMod, not direct Nat.mod. Source evidence justified the final correction. | Reuse no-overlap for uniqueness and spacing rather than repeating bare-omega modular strategy. |
| 2026-12-07 | Endpoint uniqueness passed attempt 2; explicit equality rewrite avoids subst choosing a different endpoint equation. | Use the same deterministic technique for spacing. |
| 2026-12-07 | Six-spacing passed attempt 2 after replacing unavailable by_contra with core Nat order lemma. | Formalize finite injective counting and actual destruction bound. |
| 2026-12-07 | Generic finite-list injection bound passes first attempt; new dependency imported and root build green. | Check endpoint-choice injection and finite destruction count. |
| 2026-12-07 | Destroyed-count headline passes first attempt; actual endpoint choice + checked uniqueness gives injection. Standard axiom audit passes. | Check exact residue-five identity, then finalize code batch. |
| 2026-12-07 | Exact residue-five theorem passes first attempt. All13 axioms audited; README commands, links/whitespace and complete OBJECTS inventory pass. Final ticket consolidation patch had stale context and made no changes; corrected against current text. | Complete ticket and move to done; articles remain deferred. |
