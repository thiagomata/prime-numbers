# Gap Dynamics: Lean dependency coverage

Target: [Structural Properties and Signed Boundaries of 2-Gaps in Sieve
Sequences](../articles/chapter6/gap-dynamics.md). Proof development now prioritizes
this article. Publication editions are deferred to one later synchronized update.

The project currently checks 174 theorem declarations, including supporting
lemmas. That count does not establish completion of this article. Mathlib 4.19.0
is pinned; its selected import baseline checks successfully.

## Immediate milestone: exact copy-index law (§3.2)

For an old period coprime to an incoming filter greater than two:

1. Identify the unique left-endpoint strike phase using the modular inverse.
2. Identify the right-endpoint strike phase in the same way.
3. Prove that the two phases differ.
4. Count exactly two destroyed copies and filter minus two surviving copies in
   every complete run of copy indices.
5. Bound strikes in any finite consecutive run by twice its length divided by
   the filter, rounded up.

All five obligations are checked for nonnegative natural copy indices,
including arbitrary translated half-open runs and empty finite runs. The final
bound uses `Nat.div (numberOfCopies + nextFilter - 1) nextFilter` for the ceiling.
This does not complete the article's other sections or the actual-sieve
realization bridges. The
[endpoint-exclusion prerequisite](PrimeNumbers/TwoGapCopyFilters.lean) is checked:
a natural filter greater than two cannot divide both endpoints at distance two.
Phase formulas alone will not complete
this section. Existing Scala proofs supply mathematical guidance; they do not
substitute for checked Lean declarations.

The Section7 energy module additionally checks squared signed-interval magnitude
at most324 and the natural numerator-scale inequality
`5 * (scale * magnitude^2) <= (30 * 54) * scale`.
The conditional cleared coefficient identity `3w=7P, 10alpha=7w` implies
`30alpha=49P` is checked in any commutative ring. This is not yet transport to
the article's generally rational `P_m`: actual chain-weight relations and
nonnegative rational-scale/positive-denominator interpretation remain pending.

## Article obligations

| Article location | Required dependency | Current Lean evidence and remaining work |
|---|---|---|
| §3.1 | Exact global 2-gap count | Canonical cyclic stage formula checked: [GlobalGapCount.lean](PrimeNumbers/GlobalGapCount.lean) proves actual cyclic scanner list length equals the odd-prime product for primes strictly below a stage head greater than two, preserving multiplicities, wrapping gaps and empty products. Installed-prime filter acceptance equivalence and strict complete-period positivity are checked too. Scala refinement remains separate. |
| §3.2 | Exact copy-index law | Checked for natural copy indices: explicit distinct phases, exact struck/survivor counts in every translated complete run, and the finite-run ceiling bound. |
| §3.3 | Batched survival | [BatchedGapSurvival.lean](PrimeNumbers/BatchedGapSurvival.lean) checks the exact simultaneous odd-prime endpoint-survivor product in every complete natural batch run (empty batch included), the lifted-start bound and family injectivity, per-family complete-batch survival as actual cyclic starts, the combined-period recurrence `G_after = G * prod(r - 2)`, and the exact lifted-copy partition over endpoint-surviving copies. The installed-prime iteration is [GlobalGapCount.cyclic_two_gap_count_for_installed_primes](PrimeNumbers/GlobalGapCount.lean). |
| §3.4 | `(2,4,2)` cluster count | [ClusterGapCount.lean](PrimeNumbers/ClusterGapCount.lean) checks the actual canonical cyclic recurrence `C(M*r) = C(M)*(r-4)`, its finite installed-prime product for sets containing two and three, and the strict primes-below-stage specialization for heads greater than three. It derives the full surviving-family union, distinct starts, cross-family disjointness, and duplicate-free occurrence counts. The exact modulus-six start list is `[5]`; adjacency follows from four coprime endpoints and rejection of all five intermediate offsets. Global positivity and conditional strict growth for incoming primes above five are checked. [ClusterProportion.lean](PrimeNumbers/ClusterProportion.lean) checks the accepted-position count for prime and coprime periods and the cross-multiplied proportion scaling law `(r-4)/(r-1)`. |
| §3.5 | Rotation invariance | [Checked list-count invariant](PrimeNumbers/RotationInvariance.lean). Actual Scala refinement remains outside this mathematical statement. |
| §3.6 | Absence stability | [Checked abstract transition model](PrimeNumbers/AbsenceStability.lean). Actual prime-filter transitions must still be shown to realize `CopyOrMergeChain`. |
| §4.1 | Safe-window primality | [SafeWindowPrimality.lean](PrimeNumbers/SafeWindowPrimality.lean) checks the small-prime-divisor bound, installed-coverage primality certificate, and the article's two-endpoint criterion: prime cutoff Q, Q <= x, x+2 < Q*Q, and endpoint-product coprimality to the product of primes strictly below Q imply both endpoints prime. The right-endpoint bound is strict. Survivor existence and Scala refinement remain separate. |
| §4.2 | Isolation and destruction count | [Arithmetic isolation](PrimeNumbers/TwoGapIsolation.lean) and [actual canonical cyclic isolation](PrimeNumbers/CyclicGapIsolation.lean) are checked, including modular endpoint sharing and wrapping gaps. Actual periodic-filter disappearance is equivalent to endpoint removal, and disappeared old starts number at most the supplied removed-residue list length. Incoming-prime application to an expanded old population and local-window accounting remain pending. Section 4.4 explicitly requires both endpoints inside the window; this condition must be preserved. |
| §4.3 | Exact accepted local strikes | [LocalFilterStrikes.lean](PrimeNumbers/LocalFilterStrikes.lean) checks the multiplier bounds under the explicit external Bertrand bound Q < 2*r, the exact prime-multiplier characterization of accepted multiples of r in [Q, Q^2), and the bijection counting them by prime multipliers in [r, floor((Q^2 - 1)/r)] (A(r,Q) = pi(K) - pi(r - 1)). Bertrand's postulate itself is not proved here, and the prime-counting function is expressed as a finite Finset cardinality because that Mathlib module is not in the pinned proof cache. |
| §4.4 | Local survivor threshold | [LocalWindowDeletion.lean](PrimeNumbers/LocalWindowDeletion.lean) checks the finite deletion accounting for an arbitrary half-open window with both endpoints inside, and [LocalWindowSurvival.lean](PrimeNumbers/LocalWindowSurvival.lean) combines it with the exact §4.3 strike count to prove the conditional threshold `G_local > A(r,Q) => G_surviving > 0` over pre- and post-filter accepted values in `[Q, Q^2)`, under Bertrand's explicit external bound. The local-abundance antecedent remains open; no unconditional abundance claim. |
| §§5.1–5.2 | Weighted conservation and terminal criterion | [WeightedDeletionConservation.lean](PrimeNumbers/WeightedDeletionConservation.lean) checks the algebraic one-step weighted deletion identity, the finite-chain telescoping conservation sum, and the terminal-weight-one boundary form in a commutative ring. Pending: positive-weight/rational instantiation, weighted Cauchy–Schwarz and terminal nonnegativity. |
| §6 and Appendix C | Capacity exhaustion | Pending: finite envelope algebra, width/slack implications, fixed/moving-cut reductions and incomplete-block inequalities. PNT/Mertens scale inputs must be explicitly separated from finite proofs. |
| §7 | Exact filter-seven localization | [FilterSevenLocalization.lean](PrimeNumbers/FilterSevenLocalization.lean) checks the explicit 21 admissible pre-filter-7 start residues mod 210, the centered-weight sequence, complete-period cancellation, and the cumulative-sum range [-8, 10]. [FilterSevenIntervalBound.lean](PrimeNumbers/FilterSevenIntervalBound.lean) checks period 210, cumulative-sum periodicity, residue reduction, the sharp [-18, 18] bound for every finite natural interval, and the same sharp bound for every finite interval of signed integers via the period-210 residue translation. Pending: the alpha_1 energy estimate. |
| §8 | Discrepancy and collision-energy estimates | Estimates remain open. Formalize the stated conditional reductions without assuming their conclusions. |
| §9 | Copy-block energy bridge | Pending: histogram partition identity, residue permutation, exact energy/collision expansions, complete-block inequality and at most two disjoint partial fragments. |
| §§10–11 | Classified routes and almost-prime program | Pending: finite reductions and obstructions where stated. Preserve external analytic hypotheses and distinguish the proposed program from proved results. |

Raw close-pair and matching attrition modules remain reusable checked results.
They are not evidence that the copy-index or CRT obligations above are complete.
An estimate that the article identifies as open remains open; a checked
conditional implication will not turn its hypothesis into a theorem.

The linear adjacency bridge is checked in [GapFilterAdjacency.lean](PrimeNumbers/GapFilterAdjacency.lean): retaining both consecutive endpoints preserves their gap under actual list filtering. The no-new-2-gap converse is also checked for actual list filtering under explicit ordered separation of at least two. Expansion, cyclic boundaries and establishing source separation for sieve populations remain pending.

The exact conditional linear criterion is checked: filtered adjacency iff original adjacency and both Boolean endpoint survival facts.

Strict ordering plus filter-two eligibility now implies the separation premise. Establishing these premises for expanded cyclic sieve populations remains pending.

The actual linear population-list equality is checked: scanning a divisibility-filtered separated source equals filtering its original scanner starts by both endpoint survival conditions. Strict ordering supplies order and uniqueness, so this equality preserves multiplicity. Cyclic expansion/lifting remains separate.

[CopyGapSurvival.lean](PrimeNumbers/CopyGapSurvival.lean) connects actual filtered-scanner membership to the complete-run index count for one fixed old two-gap family. Its conditional theorems require every source copy to occur and expanded-source separation; the distinct-value image count uses derived period positivity and injectivity. The concrete internal-gap theorem now derives these premises from strictly increasing canonical source values below an even period, source filter-two eligibility, and coprimality to the next filter. It checks exactly filter minus two distinct surviving starts for that family. The cyclic last-to-first-plus-period boundary gap is now covered by the same small-lemma strategy: endpoint arithmetic, range decomposition, adjacent copy blocks in the flattened expansion, boundary-pair occurrence, and the filter-minus-two count over an augmented expansion. Full sieve realization and the global recurrence remain pending.

Concrete internal-copy occurrence is checked: each internal source two-gap remains contiguous in every in-range translated block and flattened expansion. The old cyclic last-to-first-plus-period gap is also checked: the boundary pair is adjacent across two consecutive copy blocks, and a unified occurrence lemma covers both internal and boundary starts with an explicit disjunctive source premise.
