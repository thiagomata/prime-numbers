# Lean Readability First

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete

## START HERE

Completed: all thirteen declarations reviewed for clear theorem/argument names
and readable proof steps; checked mathematics and publication artifacts preserved.

## Goal

Apply the user's explicit priority: human readability over speed or brevity.
Use clear theorem/function/argument names and evident reasoning so comments
are rarely needed. Preserve all thirteen mathematical results and axiom sets.

## Strategy

Record green build/axiom baselines and frozen article artifact hashes. Rename
one unclear theorem with necessary source callsites atomically; improve that
declaration's premise names and proof narration; validate before proceeding.
Keep the already cited rotation theorem name. Prefer named, typed intermediate
facts and explicit branches over compressed tactics. Keep short obvious proofs
short where expansion would add noise. Update Lean-local conventions/catalogs
only after checked code, and keep article updates deferred.

## Related Tickets

- [Code batch](../done/lean-gap-invariants-batch-2026-12-07.md): thirteen checked
  results, exact model limits and existing tactic pitfalls.
- [Pilot](../done/lean-math-articles-pilot-2026-12-07.md): original rotation proof.
- [Citation sync](../done/gap-dynamics-lean-citation-sync-2026-12-07.md): article
  editions are already synchronized and must remain frozen during code work.

## Current State

Complete. All thirteen theorem refactors and three model/predicate renames
pass direct/full checks. Their axiom sets exactly match baseline under the
recorded old/new map; all twenty-five frozen publication files have identical
SHA256 hashes. The cited rotation theorem name remains unchanged.
Lean README and OBJECTS use verified names; README now records readability-first
standards. Updated documented build/axiom commands pass. No article edits.

### Verified milestones

Same branch and prior uncommitted work preserved. Read all four Lean source
modules. Helpers contain terse names such as mem_rotated_repeated and
nonempty_sum_ge; argument/local names include x/y, ih, same, maps, lower.
Baseline build and all thirteen axiom reports pass; article/PDF/package hashes
recorded. First three definition renames received separate-cycle Critic/Monitor
PASS, with exact one-to-one field/constructor/predicate mappings.
CopyOrMergeStep and all field references pass direct check and full build.
CopyOrMergeChain with noSteps/prependStep constructors also passes both checks.
SurvivesFiltersTwoAndThree and its source references pass both checks. Six
absence-theorem naming/proof refactors reviewed for separate green cycles.
First three absence helpers now have descriptive names/premises and check
directly and through the full build. No mathematical statement changed.
Step-bound transfer now explicitly names the output block and traces its gaps
back to the original cycle; checks pass.
Chain induction now names the intermediate cycle and remaining-chain invariant;
checks pass. The final absence theorem is the last absence refactor pending.
All six absence declarations now pass with explicit premise names, cycle names,
and intermediate facts. Seven remaining theorem readability refactors reviewed.
Finite-counting proof now names the mapping, injectivity, remaining source,
removed image and target-length facts explicitly; direct/full checks pass.
No-overlap naming and explicit residue branches pass direct/full checks after
one parser-only line-layout correction.
Shared-endpoint uniqueness now has four explicit endpoint cases and fully named
start/end hypotheses; direct/full checks pass.
Spacing proof now names order, oddness and both possible close-start offsets;
direct/full checks pass. Count, residue and rotation arguments remain.
Counting theorem now explicitly chooses a removed endpoint, proves its removal
and injectivity, and applies the finite bound; direct/full checks pass.
Residue theorem now states the exact remainder in its name and uses fully named
endpoint/residue hypotheses; direct/full checks pass.

## Expected State

Same thirteen mathematical results, obvious declaration/premise names and
proof structure, reproducible green checks, accurate Lean README/OBJECTS
references, and durable readability guidance for future Lean work.

## Validation

- Baseline and final `lake build`, with all thirteen axiom reports compared
  through the old/new declaration mapping; no sorry/custom axioms.
- Direct module check plus full imported build after each declaration refactor.
- Preserve statements modulo names only; Critic reviews meaningful proof rewrites.
- Snapshot and compare article Markdown/LaTeX/PDF/source-archive hashes.
- Final declaration/catalog/link/whitespace audit including untracked files.
- Lean-only changes: no Scala/Stainless/Python regression gates.

## Alternatives and Risks

Do not rename the externally cited rotation theorem or touch articles just
to follow internal helper renames. Do not create duplicate alias lemmas merely
to retain unpublished terse names. Renames preserve mathematical declarations,
not remove functionality. Long names must remain meaningful rather than repeat
every type. Expose reasoning without adding trivial scaffolding everywhere.

## What is Learned

Readability is now a primary design requirement, not a preference secondary
to proof completion. Existing arithmetic/model scope and tactic pitfalls still
apply; source refactoring must preserve the successful HMod and equality-rewrite
strategies rather than repeat failed approaches.

## Failed Paths

An initial finite-counting patch had an invalid empty hunk and made no changes;
the corrected patch applied and verified.
No-overlap readability attempt 1 broke the simp location list across a parser-
sensitive newline after `at`. Joining the explicit locations on the tactic
line passed attempt 2. Retry the multiline form only with valid Lean indentation.
The first final axiom comparison harness split on comma-space and misparsed
Lean's wrapped axiom lists for longer names. Corrected it to split comma plus
arbitrary whitespace; exact axiom-set comparison passed without source changes.
Retry the old parser only if output is guaranteed single-line.
Consult the linked code batch before changing Omega residue splits, substituting
endpoint equations, or using non-core tactics.

## Open Concerns

No unresolved concern in this readability pass. New proofs must follow the
durable readability standards. Article updates remain deferred; branch must
be pushed before its already-existing source citation is publicly usable.

## Next Action

Continue code-first property verification with the same readability standard.
User explicitly asked to keep going; next candidate is finite raw close-pair
attrition, preserving article editions until a later combined update.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User prioritizes obvious human-readable Lean names and reasoning over speed/length. Existing source reviewed; bootstrap passes. | Establish baseline and preserve publication artifact hashes. |
| 2026-12-07 | Baseline green; article artifacts hashed; precise definition naming approved without changing semantics. | Rename one declaration and its required source references per cycle. |
| 2026-12-07 | CopyOrMergeStep field names now state repetition, partition, nonemptiness and output sums directly; checks pass. | Clarify chain constructors next. |
| 2026-12-07 | Finite-chain constructors explicitly distinguish no steps from prepending one step; checks pass. | Clarify exact filter-eligibility predicate name. |
| 2026-12-07 | Eligibility name now states exactly which filters it survives; checks pass. Six absence readability plans approved. | Clarify each theorem in dependency order. |
| 2026-12-07 | positive_even_ne_two_ge_four -> positive_even_gap_different_from_two_is_at_least_four; premise and witness names now state their meaning. Direct/root checks pass. | Clarify rotated repeated membership proof. |
| 2026-12-07 | mem_rotated_repeated -> gap_in_rotated_repeated_cycle_occurs_in_original_cycle; named membership facts and explicit copy equality replace abbreviations/substitution. Checks pass. | Clarify nonempty block-sum bound. |
| 2026-12-07 | nonempty_sum_ge -> sum_of_nonempty_gap_block_is_at_least_gap_lower_bound; head lower-bound fact has an explicit type and descriptive name. Checks pass. | Expose step membership-to-bound reasoning. |
| 2026-12-07 | copy_merge_preserves_lower_bound -> copy_or_merge_step_preserves_gap_lower_bound; explicit block-sum equality and typed membership facts expose the proof. Checks pass. | Clarify chain induction hypothesis. |
| 2026-12-07 | copy_merge_chain_preserves_lower_bound -> copy_or_merge_chain_preserves_gap_lower_bound; named intermediate bound replaces ih shorthand. Checks pass. | Clarify absence theorem premises and contradiction. |
| 2026-12-07 | absence_of_two_gaps_stable -> copy_or_merge_chain_preserves_absence_of_two_gaps; explicit initial/final lower bounds and twoIsAtLeastFour express the contradiction. Checks pass. | Clarify finite injection count proof. |
| 2026-12-07 | injective_list_length_le -> distinct_source_length_is_at_most_target_length_of_injective_mapping; named inductive counting argument and explicit fact types check. | Clarify endpoint proofs one at a time. |
| 2026-12-07 | two_gaps_cannot_overlap -> two_gaps_surviving_filters_two_and_three_cannot_overlap; exact endpoint/residue premise names check after parser-only correction. | Expand the four shared-endpoint cases. |
| 2026-12-07 | two_gap_shared_endpoint_unique -> surviving_two_gaps_with_shared_endpoint_have_equal_starts; explicit endpoint cases and equality names check. | Clarify spacing argument. |
| 2026-12-07 | two_gap_starts_separated -> surviving_two_gap_starts_are_at_least_six_apart; named parity and close-start alternatives check. | Expose actual endpoint injection used for counting. |
| 2026-12-07 | destroyed_two_gaps_le_removed -> destroyed_two_gap_count_is_at_most_removed_value_count; choice/membership/injectivity are named proof stages. Checks pass. | Clarify exact residue statement and case names. |
| 2026-12-07 | two_gap_start_residue -> surviving_two_gap_start_has_remainder_five_modulo_six; endpoint and finite-case names state the facts directly. Checks pass. | Preserve rotation theorem name and clarify its arguments. |
| 2026-12-07 | Rotation public name preserved; cycleGaps/rotationOffset/gapValue clarify arguments. Exact13 axiom sets and25 frozen artifact hashes pass; reviewed README/OBJECTS names/conventions and documented commands pass. | Complete pass; continue next property under new ticket as user requested. |
