# Lean property verification pilot

This project checks individual mathematical properties underlying the advanced
articles. Ten property groups have checked results: **Rotation Invariance**,
**Absence Stability** in an explicit transition model, **2-Gap Isolation**
with its finite counting consequence, **Raw Close-Pair Attrition**,
**Close-Pair Matching Attrition**, the **Copy-Filter Foundations**, **Actual Filter Adjacency**,
**Global Residue Counts**, **Cyclic Cluster Counts**, and **Safe-Window Primality**.
There are 154 checked theorem declarations,
including supporting lemmas. This does not verify whole articles or the Scala
implementation.

## Check with Just

From the repository root, use native execution by default or add `--docker`:

```sh
just verify-lean
just verify-lean --docker
```

To check one module and its imports:

```sh
just verify-lean PrimeNumbers/CopyGapSurvival.lean
just verify-lean PrimeNumbers/CopyGapSurvival.lean --docker
```

Native mode requires Git and Lean/Lake on PATH through a normal elan
installation; the committed toolchain file selects Lean 4.19.0. Docker mode
requires Docker with Compose v2 running Linux containers and no host Lean.
Both modes use the same module-selection logic and preserve failure status.
The optional `lean/` prefix on a module path is accepted, and `--docker` can
come before or after the path. Run `just verify-lean --help` for usage.

## Direct Docker commands

To run without Just, use Compose directly from the repository root:

```sh
docker compose run --build --rm lean
```

To check one module and its imports:

```sh
docker compose run --build --rm lean PrimeNumbers/CopyGapSurvival.lean
```

No host Lean, elan, Mathlib cache, or temporary installation path is required.
The first image build needs internet access to download official Lean 4.19.0,
the manifest-pinned dependencies, and the matching Mathlib proof cache. Later
builds reuse Docker's cached layers. The build context excludes the host `.lake`
directory and compiled Lean artifacts.

Compose mounts the current proof sources read-only; generated files stay inside
the disposable container. A selected module builds its imports automatically.
The Lean service has a separate profile, preserving the default Stainless service.

The built image also contains a snapshot of the proofs. Check that snapshot
without network access or source mounts:

```sh
docker run --rm --network none prime-numbers-lean:4.19.0
```

Rebuild the image to refresh its snapshot after changing sources. Both the full
and selected-module checks passed offline on native Linux ARM64 and on Linux
AMD64 under emulation. The image is built locally; no registry image is published.

## Native build and inspection

Install [Lean through elan](https://lean-lang.org/install/manual/), then run
from this directory:

```sh
lake build
lake env lean --stdin <<'LEAN'
import PrimeNumbers
#print axioms PrimeNumbers.rotation_preserves_cyclic_gap_counts
#print axioms PrimeNumbers.copy_or_merge_chain_preserves_absence_of_two_gaps
#print axioms PrimeNumbers.two_gaps_surviving_filters_two_and_three_cannot_overlap
#print axioms PrimeNumbers.surviving_two_gaps_with_shared_endpoint_have_equal_starts
#print axioms PrimeNumbers.surviving_two_gap_starts_are_at_least_six_apart
#print axioms PrimeNumbers.surviving_two_gap_start_has_remainder_five_modulo_six
#print axioms PrimeNumbers.destroyed_two_gap_count_is_at_most_removed_value_count
#print axioms PrimeNumbers.removing_starts_loses_at_most_two_close_pairs_per_removed_start
#print axioms PrimeNumbers.filtering_gap_starts_loses_at_most_two_close_pairs_per_removed_start
#print axioms PrimeNumbers.removing_middle_start_attains_two_pair_loss_bound
#print axioms PrimeNumbers.every_qualifying_path_matching_is_bounded_by_computed_maximum
#print axioms PrimeNumbers.computed_maximum_matching_size_has_a_qualifying_path_matching
#print axioms PrimeNumbers.removing_starts_loses_at_most_one_matching_pair_per_removed_start
#print axioms PrimeNumbers.filtering_gap_starts_loses_at_most_one_matching_pair_per_removed_start
#print axioms PrimeNumbers.removing_one_endpoint_attains_one_matching_pair_loss_bound
#print axioms PrimeNumbers.copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
#print axioms PrimeNumbers.exactly_two_copies_are_struck_in_every_complete_run
#print axioms PrimeNumbers.surviving_copy_count_in_every_complete_run_is_filter_minus_two
#print axioms PrimeNumbers.struck_copy_count_in_finite_run_is_at_most_twice_rounded_up_length
LEAN
```

The committed `lean-toolchain` pins Lean **4.19.0**. Lake is bundled with Lean.
Mathlib **4.19.0** is pinned with exact transitive revisions in the Lake manifest.
Its sources and selected proof cache are installed; all 67 proofs and the
selected Mathlib imports check. Development now follows
the [Gap Dynamics dependency inventory](GapDynamicsCoverage.md).
The existing axiom reports use only standard Lean axioms:

| Results | Axiom dependencies |
|---|---|
| Rotation Invariance | `propext` |
| Copy-filter laws except elementary endpoint exclusion | `propext`, `Classical.choice`, `Quot.sound` |
| Elementary endpoint exclusion | `propext`, `Quot.sound` |
| Absence Stability and arithmetic isolation results | `propext`, `Quot.sound` |
| Finite injection and destruction-count bound | `propext`, `Classical.choice`, `Quot.sound` |
| General raw close-pair attrition results | `propext`, `Quot.sound` |
| Matching witness upper bound and prepend nondecrease | `propext` |
| Matching maximum attainment and general matching attrition | `propext`, `Quot.sound` |
| Matching witness threshold transport | None |
| Concrete raw and matching sharpness witnesses | None |

These are propositional extensionality, quotient soundness, and classical
choice. No theorem depends on `sorryAx` or a custom mathematical axiom.

The committed toolchain file selects the version through a normal elan
installation; no project-specific `ELAN_HOME` is needed.

## Checked properties

| Property | Lean declaration | Exact scope |
|---|---|---|
| Safe-window primality | [`SafeWindowPrimality.lean`](PrimeNumbers/SafeWindowPrimality.lean) | Small-prime-divisor square bound, coverage-based primality certificate, and both endpoints of a supplied pair with strict right-endpoint bound below the prime cutoff squared. Does not establish survivor existence. |
| Local window deletion capacity | [`LocalWindowDeletion.lean`](PrimeNumbers/LocalWindowDeletion.lean) | Actual two-gap starts with both endpoints inside a half-open window commute with divisibility filtering, and old window starts are at most surviving window starts plus accepted struck values in that window. Specializes to the square-safe window [Q, Q^2); no local abundance is claimed. |
| Exact accepted local filter strikes | [`LocalFilterStrikes.lean`](PrimeNumbers/LocalFilterStrikes.lean) | Accepted multiples of an incoming prime r >= 5 in [Q, Q^2) are exactly r times a prime multiplier in [r, floor((Q^2 - 1)/r)], counted by a checked bijection. Bertrand's bound Q < 2*r is an explicit external hypothesis. |
| Conditional local two-gap survival | [`LocalWindowSurvival.lean`](PrimeNumbers/LocalWindowSurvival.lean) | More pre-filter two-gaps with both endpoints in [Q, Q^2) than the exact strike count A(r,Q) force at least one surviving two-gap in that window. The local-abundance antecedent remains open. |
| Accepted-position cluster proportion | [`ClusterProportion.lean`](PrimeNumbers/ClusterProportion.lean) | Accepted-position counts multiply across coprime periods, so installing an incoming prime r >= 5 scales the (2,4,2) cluster proportion among accepted positions by (r - 4)/(r - 1), in cross-multiplied natural form. |
| Cyclic cluster counts | [`ClusterGapCount.lean`](PrimeNumbers/ClusterGapCount.lean) | Actual consecutive `(2,4,2)` clusters, including wrapping occurrences: exact base-six list, four endpoint strikes, distinct surviving families, full population partition, recurrence, finite installed-prime product, strict stage cutoff, global positivity and conditional strict growth. Accepted-position proportion and local-window abundance remain separate. |
| Global residue and cyclic counts | [`GlobalGapCount.lean`](PrimeNumbers/GlobalGapCount.lean) | Finite-factor CRT gives the exact odd-prime product. Actual cyclic scanner list length has this count for finite installed-prime sets containing two, including wrapping gaps and the empty odd-prime product. Scala refinement remains separate. |
| Actual filter adjacency | [`GapFilterAdjacency.lean`](PrimeNumbers/GapFilterAdjacency.lean) | In a source ordered with separation at least two, an adjacent two-gap occurs after filtering exactly when it occurred before and both endpoints survive. |
| Copy-index filter law, Gap Dynamics §3.2 | [`TwoGapCopyFilters.lean`](PrimeNumbers/TwoGapCopyFilters.lean) | Explicit distinct endpoint phases; two strikes and filter minus two survivors in every complete natural-index run; at most twice ceiling(length/filter) strikes in any finite run, including empty runs. Requires coprime period/filter and filter greater than two. |
| [Rotation Invariance](../properties/sieve-sequence/rotation-preserves-cyclic-gap-counts.md) | [`PrimeNumbers.rotation_preserves_cyclic_gap_counts`](PrimeNumbers/RotationInvariance.lean) | Every integer gap list, every natural offset, and every integer gap value, including duplicates. |
| [Absence Stability](../properties/sieve-sequence/absence-of-two-gaps-is-stable.md) | [`PrimeNumbers.copy_or_merge_chain_preserves_absence_of_two_gaps`](PrimeNumbers/AbsenceStability.lean) | Positive even natural-valued initial gaps without 2 remain without 2 through any finite `CopyOrMergeChain`. |
| [2-Gap Isolation](../properties/sieve-sequence/two-gap-isolation-after-filter-three.md) | [`TwoGapIsolation.lean`](PrimeNumbers/TwoGapIsolation.lean) | Eligible pairs cannot overlap, shared endpoints identify the same start, starts are residue 5 modulo 6 and at least 6 apart, and distinct destroyed pairs are bounded by removed values. |
| [Raw Close-Pair Attrition](../properties/sieve-sequence/filtering-attrition-bound-raw-close-pairs.md) | [`ClosePairAttrition.lean`](PrimeNumbers/ClosePairAttrition.lean) | Actual ordered subsequences and list filters lose at most two qualifying adjacent pairs per removed start when the strict distance threshold does not decrease; includes sharpness. |
| [Close-Pair Matching Attrition](../properties/sieve-sequence/filtering-attrition-bound-close-pair-matching.md) | [`ClosePairMatchingAttrition.lean`](PrimeNumbers/ClosePairMatchingAttrition.lean) | True maximum disjoint qualifying path matchings lose at most one pair per removed start under actual ordered subsequences/filters and nondecreasing thresholds; includes sharpness. |

Positive `Nat.Coprime` facts can simplify as gcd equalities rather than match
an opaque coprimality condition. When filtering an explicit list, normalize
Boolean tests with `decide_eq_true_eq`, then use `if_pos` with the named endpoint
proofs to choose surviving branches explicitly.

### Rotation

`List.rotateLeft` moves the initial segment to the end after reducing the
offset by the list length. This matches the article's left rotation. The
theorem also handles empty lists, extending the article's nonempty-cycle
statement. Its proof adds the counts of the two segments, swaps their order,
and recombines the original list using checked Lean core lemmas.

No positivity, sieve construction, or equidistribution assumption is needed.
This count invariant does not preserve the count in an absolute coordinate
window such as `[Q,Q²)`, and it is not a proof that the Scala rotation code
implements the Lean operation.

### Absence stability

`CopyOrMergeStep` repeats a source cycle a positive number of times, rotates its
origin, and partitions the entire resulting list into nonempty contiguous
blocks. Each output gap is exactly its block's sum; singleton blocks copy gaps.
The proof traces each entry back to the old cycle and propagates a lower bound
through any finite `CopyOrMergeChain`. Initial positivity, evenness, and absence
of 2 imply that bound is 4, excluding 2 at the end of the chain.

This verifies the structural mathematical model. The proposition that actual
prime-filter transitions or Scala executions realize this model is not yet
formalized in Lean.

### Isolation and finite destruction counts

`SurvivesFiltersTwoAndThree` means not divisible by 2 or 3, a necessary condition for
acceptance after both filters are installed. The module checks:

- `two_gaps_surviving_filters_two_and_three_cannot_overlap`: the three endpoints at offsets 0, 2, 4 cannot
  all be eligible.
- `surviving_two_gaps_with_shared_endpoint_have_equal_starts`: two eligible pairs sharing an endpoint
  have the same start.
- `surviving_two_gap_start_has_remainder_five_modulo_six` and `surviving_two_gap_starts_are_at_least_six_apart`: starts are 5 modulo
  6, and ordered distinct starts are separated by at least 6.
- `destroyed_two_gap_count_is_at_most_removed_value_count`: for a duplicate-free list of eligible
  destroyed starts, each with an actually removed endpoint, its length is at
  most the removed list's length.

The last proof chooses a removed endpoint for each pair and proves the map is
injective. It uses the independently checked
[`distinct_source_length_is_at_most_target_length_of_injective_mapping`](PrimeNumbers/FiniteCounting.lean). Duplicates in
the removed list conservatively overcount; with a duplicate-free removed list,
the conclusion is a set-cardinality bound. No local abundance or actual
prime-filter realization is inferred.

### Raw close-pair attrition

The raw attrition module's `countCloseAdjacentPairs` counts neighboring entries
with distance strictly below the threshold. It counts a linear path and adds
no closing cyclic edge. On sorted natural starts, subtraction is ordinary
distance; the structural bound also holds on arbitrary lists with Nat subtraction.

The proof first bounds a single removal, then uses actual `List.Sublist`
induction with an arbitrary common prefix. Threshold monotonicity gives
`oldCount <= newCount + 2 * removedStartCount`; a separate theorem gives the
truncated Nat subtraction form. The executable `List.filter` specialization
uses the exact removed count `old.length - retained.length`.

The sharpness witness filters `11` out of `[5, 11, 17]`: the old count at
threshold 8 is 2, and the retained count at threshold 12 is 0. Its equality
attains the coefficient 2 and is checked by kernel `decide`. No local abundance,
positive survival, count monotonicity, or actual prime-filter realization follows.

### Close-pair matching attrition

`QualifyingPathMatching` constructs disjoint adjacent pairs by skipping one
start or selecting a qualifying pair and consuming both endpoints. Disjointness
is by list positions; sorted unique starts give the original value interpretation.
The count concerns a linear path, with the same strict Nat-distance convention
as the raw-count module.

`maximumClosePairMatchingSize` takes the larger of the feasible skip/take
alternatives. Its maximum semantics are proved in both directions:
`every_qualifying_path_matching_is_bounded_by_computed_maximum` bounds every
valid witness, and `computed_maximum_matching_size_has_a_qualifying_path_matching`
constructs a witness attaining exactly that value.

The module proves single-removal loss at most one, then actual `List.Sublist`
and `List.filter` bounds with exact removed count `old.length - retained.length`.
With a nondecreasing threshold the result is
`oldMaximum <= newMaximum + removedStartCount`, plus its Nat subtraction form.
Threshold monotonicity follows by preserving the old maximum's witness at the
new threshold and applying the universal upper bound there.

Deleting `11` from `[5, 11]` at threshold 8 attains the coefficient one:
maximum size falls from 1 to 0 after exactly one deletion. Its sharpness proof
is kernel-decided and axiom-free. This finite loss bound permits zero retained
matching size; positivity and reconstruction require separate hypotheses.

The actual-filter bridge also derives its separation premise from strict ordering
and survival of filter two. Cyclic expansion and sieve realization remain pending.

`linearTwoGapStarts` scans actual neighboring accepted values and records their
starts when the next value is exactly two greater. It preserves order and repeated
occurrences, returns empty on zero or one value, and omits a closing cyclic pair.
Its exact membership and conditional filtered-population list correspondence
are checked; cyclic realization remains pending.

The conditional actual-copy bridge in [CopyGapSurvival.lean](PrimeNumbers/CopyGapSurvival.lean)
counts retained candidate indices using actual filtered-scanner membership. It
requires every candidate copy to occur in the source and source separation; it
does not yet construct the cyclic expansion. A further checked theorem derives
those premises for a concrete expansion of an internal source two-gap from
strict canonical ordering, values below an even period, filter-two eligibility,
and coprimality to the next filter. Exactly filter minus two distinct starts
survive for that family. Cyclic boundary gaps and the global recurrence remain
pending.

## Copy-index filter law

`TwoGapCopyFilters.lean` formalizes Gap Dynamics §3.2 for nonnegative copy
indices. It first identifies an endpoint's unique strike phase as its negative
value times the old period's modular inverse. The two endpoints have distinct
phases because a filter greater than two cannot divide both endpoints at
distance two. A checked bijection connects every translated half-open run of
filter-many natural indices with the residue universe, giving exactly two
strikes and filter minus two survivors.

For a run of length `numberOfCopies`, the final theorem covers it with
`Nat.div (numberOfCopies + nextFilter - 1) nextFilter` complete blocks. Each
block has two strikes, so finite-union cardinality gives the stated ceiling
bound. These are finite mathematical laws; no actual Scala refinement or
survivor placement inside a numerical prime window is inferred.

## Property-by-property development

Use the [existing property registry](../properties/sieve-sequence/README.md)
as the canonical inventory. Give each formalized property a module, list its
declarations and exact scope here, and link it from its property note only
after a checked batch and any requested publication updates. Import completed modules through `PrimeNumbers.lean`
so `lake build` checks the entire formalized collection.

Only the property scopes in the checked table above are formalized. The
following are next candidate dependency groups, not checked results or delivery
commitments:

| Group | Representative properties | Formalization needs |
|---|---|---|
| Finite residue counting | Global 2-Gap Count; Batched 2-Gap Survival | Reuse pinned Mathlib for prime/coprimality hypotheses, CRT bijections, finite cardinality and actual gap/lift correspondences. |
| Finite signed identities | Weighted Deletion Conservation; Copy-Block Excess Control | Precise finite sums, rational/real weights, and all required nonzero-denominator hypotheses. |
| Conditional analytic results | Survival frontier results; weighted energy criteria | Analysis/probability library support and explicitly stated hypotheses. Open arithmetic estimates remain assumptions, not axioms asserted as established facts. |

A property may contain several claims. Formalizing one supporting identity
does not mark the whole property checked. For conditional claims, the Lean
statement must retain every premise; proving an implication does not establish
its antecedent for the real sieve. Article-level coverage can then be assessed
against these checked declarations and their dependencies.

Article updates are deferred until a later batch, as requested. In particular,
Gap Dynamics sections 3.6 and 4.2 and the corresponding property notes have not
been updated to cite these new results. The already synchronized article and
PDF editions remain untouched by this code batch.
Raw attrition property-note/source citations are likewise deferred.
Matching attrition property-note/source citations are also deferred.
Copy-index law article/property-note citations are likewise deferred.

## Readability comes first

The purpose of this Lean code is to communicate checked mathematical reasoning.
Prefer clarity to brevity or execution speed.

- Name a theorem so its conclusion and scope are evident. For example,
  `copy_or_merge_chain_preserves_absence_of_two_gaps` states both the operation
  and the invariant; avoid unexplained abbreviations in theorem names.
- Give domain values and premises meaningful names: `originalCycleGaps`,
  `firstGapStart`, `gapBlockIsNonempty`, and `everyOriginalGapIsAtLeastFour`.
  A proof argument's name should say what fact it supplies.
- Name important intermediate facts and state their types explicitly, so the
  proof's mathematical steps can be read in order. Name the induction hypothesis
  for what it proves rather than calling it `ih`.
- Spell out important cases and the chosen witnesses. For finite counting,
  visibly choose a removed endpoint, prove it was removed, prove injectivity,
  then apply the counting theorem.
- Use short standard tactics for obvious local arithmetic. Avoid compressed
  tactic chains that hide the argument, and avoid expanding already clear steps
  with trivial scaffolding just to make the proof longer.
- Let names and statements carry the explanation. Reserve comments for scope,
  provenance, or genuinely nonobvious Lean constraints, rather than narrating
  facts that the code already states.

## Pinned-toolchain proof notes

- Lean 4.19's Omega frontend recognizes the `HMod.hMod` expression head for
  remainder reasoning. Directly naming `Nat.mod` in a residue split can leave
  the same mathematical fact opaque to the tactic. The isolation proofs use
  typed, notation-free `HMod.hMod` and explicit finite residue cases.
- The same frontend restriction applies to division: named `Nat.div` and
  `HDiv.hDiv` can become distinct arithmetic atoms. Keep readable named public
  formulas and use a definitionally equal typed `change` to `HDiv.hDiv` for
  local tactic goals when needed.
- Annotate natural binders explicitly when a lambda immediately casts its
  argument into `ZMod`. Otherwise elaboration can select the residue type as
  its domain before learning that the source interval contains naturals.
- When several equations can eliminate the same variable, broad `subst` may
  choose a different equation than intended. Rewrite the derived equality
  locally in `simpa` instead.
- A bijection's surjection witness may retain a lambda application in its
  equality. Use `dsimp only at witnessEquality` before rewriting a goal whose
  corresponding expression has already been beta-reduced.
- `import Init` does not provide the `by_contra` tactic used by some external
  proof libraries. The spacing proof uses core `Nat.le_of_not_gt` directly.

The isolated macOS cache setup used Lean's interpreter for the official
`Cache.Main` entry point because the generated native cache executable failed
to load. Lake's ProofWidgets release lookup also requires the official tag
`v0.0.57` at its manifest-pinned commit; a fresh exact-revision clone need not
have that tag. All dependency commits and URLs were checked before use. The
user authorized cleanup of downloaded dependency caches and generated
dependency build files; repository source and publication artifacts remain
protected by the no-deletion rule.
