# Lean Trial for Mathematical Articles

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete — one-property pilot checked

## START HERE

Completed: an isolated pinned Lean project checks Rotation Invariance from
Gap Dynamics section 3.5 on `codex/lean-math-articles-pilot`.

## Goal

Evaluate Lean as a proof checker for articles developed beyond the Stainless
formalization. Deliver a reproducible, kernel-checked pilot with precise article
provenance and honest limits; do not claim whole-article verification.

## Strategy

Inventory finite theorem candidates, select an exact statement, bootstrap a
pinned Lean project, then add one theorem per successful verification cycle.
Critic reviews semantic plans and Monitor gates modifying actions.

## Related Tickets

- [Continuous divisor sieve article](../done/continuous-divisor-sieve-article-2026-10-22.md)
  establishes the draft's mathematical-only scope.
- [Detailed article versions](../active/detailed-side-versions-last-two-articles-2026-10-03.md)
  distinguishes mathematical arguments from verified sequence foundations.
- [Draft Scala representations](../active/add-draft-scala-three-representations-2026-08-03.md)
  records the separation between draft representations and verified results.

## Current State

Initial branch: `feature/imaginay_function`, HEAD `633d9483`.
Only pre-existing working-tree entry is untracked
`tickets/active/general-gap-fixed-separation-2026-10-28.md`; preserve it.
No Lean, Lake, or elan executable found on PATH or usual installation paths.
Branch `codex/lean-math-articles-pilot` now exists. Its first creation attempt
was blocked by the read-only .git sandbox; the identical approved escalation
succeeded. Official isolated elan installation completed with Lean 4.19.0 and
Lake 5.0.0. The dependency-free empty `lean/` project builds successfully.
The single rotation theorem passed its direct check on attempt 2, was imported
by the root library, and passed `lake build`. `#print axioms` reports only
`propext`; no `sorryAx` or custom mathematical axiom is involved.
Bootstrap ticket, branch, and isolated installation received Critic/Monitor PASS.
README reproduction commands pass. The property note and OBJECTS.md now link
the checked result. Final whitespace/local-link checks pass, including untracked
Lean files. Critic semantic review and Monitor post-check pass. Scala and article
editions are unchanged; only this first property is formalized in Lean.

## Expected State

A separate Lean directory with pinned toolchain, documented build command,
source-mapped theorem(s), and successful proof checks without proof holes.
Scala and article editions remain unchanged during this initial trial.

## Approaches Considered

- Finite combinatorial or number-theoretic pilot: recommended; small exact
  statement permits checking translation fidelity and kernel trust.
- Entire analytic article: deferred; would mix toolchain setup with a large
  analysis formalization and obscure what the initial experiment establishes.
- Standalone Lean core versus Mathlib: decide after reading the theorem;
  prefer existing library results over re-proving foundations.

## Assumptions and Validation

- Candidate is mathematical-only: inspect article proof-status and theorem.
- No existing proof should be duplicated: search full Scala .holds corpus,
  OBJECTS.md, and relevant modules before writing any lemma.
- Lean can be obtained: use official distribution in an isolated writable
  location, no shell-profile edits; check version before any proof work.
- Establish empty-project green build, then check each theorem separately and
  rebuild project. Inspect theorem axioms and reject sorry/custom axioms.
- Lean-only changes require Lean gates; no Scala/Stainless regression applies
  unless that ecosystem is changed. Article changes would require arXiv sync;
  defer them and list any suggested article updates for user review.

## What is Learned

Gap Dynamics, Survival Frontiers, and the continuous divisor sieve draft each
contain mathematical claims outside the Stainless-verified foundation.
Official Lean distribution bundles Lake and supports pinned toolchains.
Gap Dynamics section 3.5 explicitly lacks a multiplicity theorem: its Scala
rotation foundation proves membership, size, and sum, which do not prove
preservation of duplicate counts. Full Scala search found no count-rotation
theorem. The first pilot will formalize exactly that missing statement for
arbitrary integer gap lists and natural offsets, using Lean's list rotation.
The user clarified the preferred architecture: formalize individual properties
underlying the articles. Use the existing property registry as the source map.
Pinned Lean core already supplies append counts and take/drop recombination;
their bodies were inspected and Critic approved the exact rotation proof.

## Failed Paths

Initial inventory commands used nonexistent optional
paths/globs; repeat searches with explicit existing directories.
Direct network access in the sandbox cannot resolve github.com; official
dependency download completed with approved network escalation. Retry direct
access only if network permissions change. Branch creation requires approved
write access to .git rather than another command or workaround.
The first version probe without a selected toolchain failed because no default
was installed (intentional isolation). Explicit `elan run leanprover/lean4:v4.19.0`
works outside the project; the committed pin selects it within `lean/`.
Proof attempt 1 used `unfold List.rotateLeft; split`; it failed because the
unfolded expression retained a local `let len` binder. The same target was
corrected by `dsimp only` before `split` and passed on attempt 2. Retrying the
original form is justified only if the tactic can zeta-reduce that binder;
no mathematical premise was missing. No other files changed while red.
The first final whitespace audit incorrectly required exit 0 from Git's
`--no-index` comparison against /dev/null. Git returned exit 1 for a new file
with no diagnostics, so the audit's assertion failed. A read-only direct
whitespace and link audit passed without changing source. Retry the Git-based
audit only after distinguishing normal diff exit 1 from whitespace diagnostics.

## Open Concerns

No blocker remains for the bounded pilot. The temporary toolchain may be cleaned
by the system; install via official elan and use the committed pin to reproduce.
A finite theorem does not verify analytic or real-sieve conclusions. Further
properties need separate scoped proof work, and may require Mathlib.
Gap Dynamics section 3.5 could cite the Lean proof, but its Markdown/LaTeX/PDF
editions were deliberately not changed in this pilot; surface this possible
article update to the user per AGENTS.md checklist-after.

## Next Action

Pilot complete. For follow-up, select the next property from the existing
registry, inspect its exact mathematical and implementation dependencies, and
start a new scoped ticket. Review possible Gap Dynamics citation sync with user.

## Learning Log

| Date | Learning | Action |
|------|----------|--------|
| 2026-12-07 | Read project discipline and learnings; searched related tickets and article statuses. No installed Lean found. | Create ticket and authorized branch, then choose finite pilot. |
| 2026-12-07 | Branch created through approved sandbox escalation. Gap Dynamics 3.5 identifies an exact missing multiplicity theorem; read Scala rotation bodies and searched the full corpus. | Install isolated Lean 4.19.0 and inspect core list library before proof edits. |
| 2026-12-07 | Lean/Lake versions pass with explicit pin; empty lake build passes. User suggests property-by-property proofs; canonical registry already exists. Exact single rotation proof received Critic/Monitor PASS. | Check one theorem, then expose it through the library. |
| 2026-12-07 | Attempt 1 failed on tactic access to an unreduced let; reviewed same-target dsimp correction passed attempt 2. Root build passes; axiom audit reports propext only. | Promote source mapping and document reproducible property-by-property trial. |
| 2026-12-07 | Property source map and OBJECTS entry promoted after green proof; documented build/axiom commands pass. Final read-only whitespace audit corrected Git normal-diff exit semantics and passed; local links pass. Critic/Monitor completion reviews pass. | Complete bounded pilot and move to done; remaining properties are not formalized. |
