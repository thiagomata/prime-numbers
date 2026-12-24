# General-gap fixed-separation lemma

**Created:** 2026-10-28
**Status:** In progress — Priority 1 of the
[advancement plan](../../candidates/twin-analysis-advancement-plan.md)
**Depends on:** `SpecSieveSeqTwoGapProperties.assertRightForbiddenLiftOffsetHasFixedSeparation`
(focused 98/98, Chapter6 4691/4691, committed as5e1c4062)

## START HERE

Micro-goal: one new Stainless lemma proving that for a real g-gap of a
sieve sequence (consecutive accepted values differing by any positive
g), the left endpoint's forbidden lift offset equals the right
endpoint's forbidden lift offset translated by the canonical
inverse-step offset for the residue g modulo the incoming head. One
lemma per verify cycle; the existing 2-gap lemma stays untouched.

## Goal

Extend the verified fixed-distance shot geometry from 2-gaps to
arbitrary gaps, yielding the exact per-block destruction structure
(two distinct forbidden classes exactly when the incoming prime does
not divide g; one coincident class when it does) that feeds the
survival-frontiers phase diagram and the portfolio batched accounting
of plan Priorities 2 and 4.

## Strategy

Mirror the existing 2-gap proof with the literal 2 replaced by the gap
size g. The tail of that proof uses small-dividend facts about 2; the
general gap needs the generic modular-subtraction step, so search
ModOperations and LEARNINGS.md for an existing cancellation lemma
before writing anything. Keep the new lemma beside the original in
`SpecSieveSeqTwoGapProperties` (object methods, seq as first argument,
headline ordering). No articles change in this ticket.

## Current State

Ticket opened; baseline is the committed green state of5e1c4062
(Chapter6 total 4691 valid 4691, log
`logs/verify-ch-6-v1-chapter6-_.log`; no Scala change since). Plan doc
saved and indexed in the candidates README.

## What is Learned

The 2-gap lemma's separation is the canonical offset d with
mod(d*step,p)==2; the generalized separation is the canonical offset
with mod(d*step,p)==mod(g,p). When p divides g that offset is zero by
uniqueness of the zero-making offset, so the two forbidden offsets
coincide and one residue class destroys both endpoints of a copy.

## Failed Paths

(none yet)

## Open Concerns

The general tail needs mod(left+X,p)==0 from mod(right+X,p)==mod(g,p)
with right+X==left+g; the small-dividend shortcut used for 2 does not
apply when g is at least p. Verify whether ModOperations already
provides the cancellation; if three proof attempts fail, stop and ask.

## Validation

`just verify <newLemma>` focused green, then `just verify-ch 6` with
total valid not below 4691. Then OBJECTS.md row and the fixed-distance
property note generalization section. Scala-scoped gates only.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-10-28 | Plan adopted; Priority 1 selected as the next micro-goal. | Ticket opened before any code change; baseline green state recorded. |
