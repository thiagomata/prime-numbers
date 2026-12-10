# Gap Dynamics Lean Citation Sync

**Created:** 2026-12-07
**Updated:** 2026-12-07
**Status:** Complete

## START HERE

Completed: the checked rotation multiplicity theorem is cited in Gap Dynamics
section 3.5; Markdown, LaTeX, PDF, and source archive are synchronized.

## Goal

Complete the user's authorized article follow-up to the Lean pilot without
overstating coverage: exactly one mathematical property has a Lean proof.

## Strategy

Establish green article build/parity, then make one synchronized citation unit
in Markdown and LaTeX. Retain the existing mathematical proof and Scala
foundation. Cite checked Lean source directly, never internal working notes.
Validate each content unit, then inspect the PDF visually.

## Related Tickets

- [Lean pilot](../done/lean-math-articles-pilot-2026-12-07.md): checked theorem,
  build success, propext-only axiom report, and exact scope.
- [Gap Dynamics conversion](../active/gap-dynamics-arxiv-latex-completion-2026-09-12.md):
  conversion plan and existing article assembly. Avoid numbering changes.

## Current State

On `codex/lean-math-articles-pilot`; preserve all uncommitted pilot files and
the unrelated untracked general-gap ticket. Source theorem inspected:
`PrimeNumbers.rotation_preserves_cyclic_gap_counts`, integer lists, natural
offsets, every integer value, including duplicates and empty lists.
Bootstrap ticket/baseline plan received Critic and Monitor PASS.
Article baseline PDF build passes with a clean compile log. Parity reports
SUMMARY PASS with two pre-existing advisory groups (PDF math-label extraction
and raw figure URLs). Exact synchronized citation/status unit received
Critic and Monitor PASS. No numbered section or mathematical claim is added.
Synchronized unit applied to Markdown, main.tex, preliminaries, §3.5, and
Appendix A. Final `just arxiv-pdf gap-dynamics` exits 0 with clean log;
`just arxiv-parity gap-dynamics` is SUMMARY PASS with the same two baseline
advisory groups. New Lean source URL is present in both editions.
All 31 PDF pages rendered and reviewed in contact sheets; changed pages
1, 3, 8, and 26 inspected individually with no clipping or bad page breaks.
Page 10 contains two related figure/caption blocks, satisfying the figure-page
rule. Exact Lean theorem identifier is present in the PDF text layer.
Source archive regenerated and all 21 regular members match current source
bytes, including fresh generated main.bbl. Final whitespace checks pass.
No numbering changes were made, so no conversion section-plan changes apply.

## Expected State

Matched Markdown/LaTeX statements with direct checked-source citation; PDF
rebuilt with zero-warning gate, parity PASS, and clean visual layout.

## Assumptions and Validation

- Existing PDF builds green: run `just arxiv-pdf gap-dynamics` before editing.
- Existing editions pass parity: run `just arxiv-parity gap-dynamics`.
- Citation faithfully states the proof: compare against actual Lean source;
  no Scala implementation refinement or local-window claim.
- Repeat PDF and parity gates after each synchronized content unit. The build
  recipe checks Warning/Error/Overfull/Underfull/undefined/Missing automatically.
- Use PDF skill and Poppler to render/inspect the affected pages, and inspect
  full-document layout for image-only pages. Keep scratch renders outside repo.
- No Scala/Lean/Python source changes: no corresponding runtime regression gates.

## Alternatives and Risks

Prefer a citation within existing section 3.5 over a new numbered subsection;
this preserves hardcoded cross-references. A code excerpt is optional if it
adds layout complexity; a direct source citation suffices for this follow-up.
Long identifiers may require the conversion guide's ragged-right formatting.
If any gate is red, correct only the failing unit or stop; no cascading edits.

## What is Learned

The existing §3.5 distinguishes mathematical multiplicity from Scala membership
and size. The Lean proof fills the mathematical count-checking gap, without
proving execution equivalence of the Scala implementation.
The LaTeX had a truncated trailing sentence after its Scala paragraph;
faithful synchronization of that same paragraph resolved it.

## Failed Paths

No technical build or parity failure occurred. A first read used a guessed conversion-ticket
filename; Critic found the actual completion ticket linked above.
The proposed `just arxiv-source` command was rejected at review because its
recipe runs prohibited `rm -rf` cleanup. It was never executed. Replaced it
with reviewed direct Python tarfile packaging without staging or deletion;
full member-set and byte-fidelity checks pass. Only retry that recipe if its
cleanup behavior is changed or explicitly authorized separately.

## Open Concerns

No validation blocker remains. Citation targets this working branch's
Lean source; the branch must be pushed before that URL is usable for external
publication. Publishing/pushing is not part of this authorized edit.

## Next Action

Completed. Preserve the uncommitted changes for user review; push the branch
before publishing the article with its new branch-specific source citation.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-07 | User authorized article citation sync. Read conversion guide, PDF skill, actual theorem, and current editions; bootstrap reviews pass. | Establish green article baseline before edits. |
| 2026-12-07 | Baseline clean PDF and parity PASS; exact patch reviewed with no numbering changes. Front status, §2.2, §3.5 and Appendix A must all distinguish the single Lean-checked identity. | Apply one synchronized citation/status unit and validate. |
| 2026-12-07 | Synchronized citation unit builds clean; parity PASS with unchanged advisory groups. Existing truncated TeX sentence repaired by matching Markdown in the same paragraph. | Render final PDF and inspect cited/evidence pages plus complete document layout. |
| 2026-12-07 | Full 31-page visual review and individual changed-page review pass; exact Lean identifier found in PDF. Standard source recipe contains prohibited cleanup, so reviewed non-destructive packaging regenerated archive; all 21 members byte-match current inputs. Final whitespace checks pass. | Complete ticket and move to done; no publication/push performed. |
