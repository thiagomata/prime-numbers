# Lean Article-First Property Backlog

**Created:** 2026-12-08
**Updated:** 2026-12-08
**Status:** In progress

## START HERE

Inventory article-required properties chapter by chapter and turn them into
Lean proof obligations, starting from articles that already have active Lean
coverage/tickets. Do not start a new Lean proof in this environment until a
working `lake`/`elan` validation path is confirmed.

## Goal

Lean-proof all project properties, with priority given to properties that are
required by or directly related to published/draft articles. Make coverage
measurable by article section and by property status.

## Strategy

1. Use articles as the priority source: for each article, list the properties
   the text depends on/cites.
2. Reuse existing Scala/Stainless proof objects (`OBJECTS.md`, source) as the
   mathematical/proof reference, but create Lean declarations/proofs as the
   target artifact.
3. Track every property as one of:
   - `checked` (Lean theorem/def checked)
   - `pending-finite-proof` (mathematical finite proof target, no external estimate)
   - `pending-bridge` (Lean math exists but article/model/sieve bridge missing)
   - `conditional-external-input` (depends on cited analytic/external theorem)
   - `open-estimate` (article identifies as open; do not claim as theorem)
4. Work one article/section dependency slice at a time; keep coverage docs in
   `lean/` and tickets in sync.
5. Before any Lean code change, confirm green baseline with `lake build` from
   `lean/` (isolated elan) and record the result.

## Priority Order

### Priority 1 — Active article dependency closure

- **Chapter 6 / Gap Dynamics** (`articles/chapter6/gap-dynamics.md`)
  - Ticket: `tickets/active/lean-gap-dynamics-foundations-2026-12-07.md`
  - Coverage: `lean/GapDynamicsCoverage.md`
  - Why first: active Lean work, explicit dependency inventory, already has
    checked finite/copy-filter/adjacency foundations.
  - Next concrete obligations (from coverage/ticket):
    - §3.2 actual concrete expansion/cyclic boundary bridge
    - §3.1 accepted-residue/gap-start correspondence + CRT/product cardinality
    - §3.3 batched CRT count / injective lifts / no-new-2-gaps bridge
    - §3.4 (2,4,2) cluster count
    - §4.x actual sieve/window/population correspondences
    - §5/6/7/9 finite reductions where stated
    - §8/10/11 keep external analytic inputs and open estimates explicit

### Priority 2 — Other articles (article-required properties first)

Inventory needed (by article section, then map to Scala/Lean objects):

- Chapter 2: `articles/chapter2/modulo.md`
- Chapter 3: `articles/chapter3/list.md`
- Chapter 4: `articles/chapter4/cycle.md`, `integral-cycle.md`, `integral.md`
- Chapter 5: `articles/chapter5/euclid-theorem.md`
- Chapter 6: `sieve-sequence.md`, `sieve-sequence-detailed.md`,
  `draft-continuous-divisor-sieve.md`, `relaxed-almost-prime.md`
- Chapter 7: `survival-frontiers.md`, `survival-frontiers-detailed.md`,
  `draft-batched-twin-survival.md`

For each: identify properties required by claims/proofs in the article,
mark existing Scala/Stainless proof, mark Lean status, then schedule.

### Priority 3 — Full property coverage

- Port/check remaining Scala/Stainless-verified properties not currently
  required by articles.
- Keep article-required properties ahead of non-article properties.

## Current State

- Lean pilot and Gap Dynamics foundations exist (`lean/PrimeNumbers/*.lean`).
- Gap Dynamics has the most detailed Lean dependency map (`lean/GapDynamicsCoverage.md`).
- Recent checkpoint committed: `456010e4` (copy-gap survival lemmas/ticket/docs).
- This backlog ticket created to operationalize the "all properties, article-first" direction.
- First-pass cross-article inventory added: `lean/ArticlePropertyCoverage.md`
  (Gap Dynamics detailed status + initial Chapter 6 `sieve-sequence.md` mapping).
- Local blocker: `lake`/`elan` not found in this environment, so Lean build validation cannot be run here.

## What is Learned

- The active Gap Dynamics ticket already follows the right pattern: article
  dependency inventory + checked/pending/conditional/open distinctions.
- Article-first prioritization avoids proving disconnected Lean lemmas that do
  not close article claims.
- Scala/Stainless proofs are useful references, but article completion in Lean
  requires explicit Lean declarations and explicit model/bridge lemmas.

## Failed Paths

- Attempted to continue Lean proof work after checkpoint commit in this
  environment; blocked because `lake`/`elan` is unavailable, so required green
  `lake build` validation cannot be executed.

## Open Concerns

- Need a confirmed local Lean toolchain path/command for this environment.
- Cross-chapter article-to-property inventory is not yet complete.
- Some article claims depend on external analytic inputs or open estimates;
  these must remain explicitly conditional/open.

## Next Action

Refine `lean/ArticlePropertyCoverage.md` Priority 2 inventory:
1. Complete Chapter 6 `sieve-sequence.md` mapping by cross-checking article
   evidence map against `OBJECTS.md`/source names (especially §4/§5.4/§6.3-6.4).
2. Refine `relaxed-almost-prime.md` rows to concrete lemma/definition targets
   (split finite identities from asymptotic/conditional claims).
3. Refine Chapter 7 survival-frontiers rows by mapping Appendix A proof records
   to candidate Lean theorem statements.
4. Inventory Chapters 2-5 foundational article properties (modulo/list/cycle/integral/Euclid).
5. After toolchain is available, convert highest-priority pending rows into
   one-lemma-per-cycle Lean work tickets.

No Lean source changes until `lake`/`elan` build path is available.

## Validation

- Markdown/ticket-only change: no Lean/Scala/Python runtime validation required.
- Before any future Lean source change: `cd lean && lake build` green baseline
  (or equivalent isolated-elan command) required.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-08 | User requested Lean proofs for all properties, prioritized by article-required properties. | Created this backlog ticket; set Gap Dynamics as Priority 1 and defined cross-article inventory process. |
| 2026-12-08 | Lean build cannot run in current environment (`lake`/`elan` missing). | Recorded blocker; restricted next step to inventory/docs work until toolchain path is available. |
| 2026-12-08 | Gap Dynamics already has a reusable coverage pattern (`checked/partial/pending/conditional/open` by article section). | Added `lean/ArticlePropertyCoverage.md` with Gap Dynamics status and initial Chapter 6 `sieve-sequence.md` property mapping. |
| 2026-12-08 | Relaxed-almost-prime and survival-frontiers contain mixed finite, asymptotic, empirical, and refuted-route material. | Added first-pass inventories with explicit `pending/conditional/open/n/a` classification to avoid overstating proof targets. |
