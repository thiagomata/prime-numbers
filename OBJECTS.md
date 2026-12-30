# Objects and Properties Catalog

Complete inventory of all verified `.holds` lemmas across the codebase.
Last updated: 2026-07-11

**Total: 307 verified lemmas** across 6 chapters.

| Chapter                               | Lemmas |
|---------------------------------------|--------|
| ch1 (Verification Helpers)            | 0      |
| ch2 (Div/Mod)                         | 39     |
| ch3 (Lists, Integrals, Bounds)        | 87     |
| ch4 (Cycles, Cycle Integrals, Filter) | 106    |
| ch5 (Primes, Coprimality)             | 41     |
| ch6 (Sieve Sequence, Pipeline)        | 57     |

---

# Domain 1: Verification Helpers

## 1.1 Helper (`v1.chapter1.verification.Helper`)

`assert`, `equality`, `equals` — assertion helpers, no `.holds` lemmas.

---

# Domain 2: Division and Modulo

## 2.1 ModOne (`v1.chapter2.div.properties.ModOne`)

| Lemma               | Statement        |
|---------------------|------------------|
| **modOneIsZero(n)** | `mod(n, 1) == 0` |
| **divOneIsN(n)**    | `div(n, 1) == n` |

## 2.2 ModIdentity (`v1.chapter2.div.properties.ModIdentity`)

| Lemma              | Statement                                       |
|--------------------|-------------------------------------------------|
| **modIdentity(a)** | `mod(a, a) == 0 && div(a, a) == 1` for `a != 0` |
| **longProof(n)**   | `DivMod(n,n,0,n).solve == DivMod(n,n,1,0)`      |

## 2.3 ModSmallDividend (`v1.chapter2.div.properties.ModSmallDividend`)

| Lemma                     | Statement                                         |
|---------------------------|---------------------------------------------------|
| **modSmallDividend(a,b)** | `mod(a,b) == a && div(a,b) == 0` for `b > a >= 0` |

## 2.4 ModSum (`v1.chapter2.div.properties.ModSum`)

| Lemma                           | Statement                          |
|---------------------------------|------------------------------------|
| **sumSymmetricalMods(b,step)**  | `mod(step,b) + mod(b-step,b) == b` |
| **checkAllPreviousValues(a,b)** | `mod(a,b) == a` for `a < b`        |
| **checkValueShift(a,b)**        | `mod(a,b) == mod(a-b,b)`           |

## 2.5 ModIdempotence (`v1.chapter2.div.properties.ModIdempotence`)

| Lemma                                             | Statement                                                                  |
|---------------------------------------------------|----------------------------------------------------------------------------|
| **modIdempotencePositiveA(a,b)**                  | `mod(a,b) == mod(mod(a,b), b)`                                             |
| **modUniqueDiv(x,y)**                             | `x.solve == y.solve` when `x.a == y.a` and `x.b == y.b`                    |
| **modUnique(a,b,divx,modx,divy,mody)**            | `DivMod(a,b,divx,modx).solve == DivMod(a,b,divy,mody).solve`               |
| **modModPlus(a,b,c)**                             | `mod(mod(a,b)+mod(c,b),b) == mod(a,b)+mod(c,b)-b*div(mod(a,b)+mod(c,b),b)` |
| **modModMinus(a,b,c)**                            | `mod(mod(a,b)-mod(c,b),b) == mod(a,b)-mod(c,b)-b*div(mod(a,b)-mod(c,b),b)` |
| **assertDivModWithMoreDivAndLessModSameSolution** | `DivMod(a,b, div+1, mod-b).solve == DivMod(a,b, div, mod).solve`           |
| **assertDivModWithLessDivAndMoreModSameSolution** | `DivMod(a,b, div-1, mod+b).solve == DivMod(a,b, div, mod).solve`           |

## 2.6 ModNativeCompatibility (`v1.chapter2.div.properties.ModNativeCompatibility`)

| Lemma                           | Statement                                      |
|---------------------------------|------------------------------------------------|
| **percentEqualsCalcMod(a,b)**   | For `a >= 0`, `b > 0`: `a % b == Calc.mod(a,b)` |

## 2.7 ModOperations (`v1.chapter2.div.properties.ModOperations`)

| Lemma                                           | Statement                                     |
|-------------------------------------------------|-----------------------------------------------|
| **modByPositiveMultipleThenBase(a,base,times)** | `mod(mod(a,base*times), base) == mod(a,base)` |
| **modAdd(a,b,c)**                               | `mod(a+c,b) == mod(mod(a,b)+mod(c,b),b)`      |
| **modZeroPlusC(a,b,c)**                         | If `mod(a,b)==0`: `mod(a+c,b) == mod(c,b)`    |
| **modLess(a,b,c)**                              | `mod(a-c,b) == mod(mod(a,b)-mod(c,b),b)`      |
| **addOne(a,b)**                                 | Three cases for `div(a+1,b)` and `mod(a+1,b)` |

## 2.7 AdditionAndMultiplication (`v1.chapter2.div.properties.AdditionAndMultiplication`)

| Lemma                                 | Statement                                                     |
|---------------------------------------|---------------------------------------------------------------|
| **APlusBSameModPlusDiv(a,b)**         | `mod(a,b) == mod(a+b,b)` and `div(a,b)+1 == div(a+b,b)`       |
| **ALessBSameModDecreaseDiv(a,b)**     | `mod(a,b) == mod(a-b,b)` and `div(a,b)-1 == div(a-b,b)`       |
| **ATimesBSameMod(a,b,m)**             | `mod(a,b) == mod(a+b*m,b)`                                    |
| **APlusMultipleTimesBSameMod(a,b,m)** | Inductive version for `m >= 0`                                |
| **ALessMultipleTimesBSameMod(a,b,m)** | `mod(a,b) == mod(a-b*m,b)` for `m >= 0`                       |
| **MoreDivLessModManyTimes**           | Increasing div by m, decreasing mod by m*b preserves solution |
| **LessDivMoreModManyTimes**           | Decreasing div by m, increasing mod by m*b preserves solution |

## 2.8 ConsecutiveIntegers (`v1.chapter2.div.properties.ConsecutiveIntegers`)

| Lemma                                         | Statement                                                 |
|-----------------------------------------------|-----------------------------------------------------------|
| **nonzeroAfterZero(a,p,d)**                   | At most one zero in p consecutive values                  |
| **existsZero(n,p)**                           | Among p consecutive integers, at least one divisible by p |
| **exactlyOneZeroInConsecutive(n,p)**          | Exactly one zero in p consecutive                         |
| **atMostOneZero(n,p,i,j)**                    | Uniqueness of zero position                               |
| **zeroRepeatsEveryP(n,p,m)**                  | Zero repeats with period p                                |
| **zerosInMultipleBlocks(n,p,m)**              | Count of zeros in m+1 blocks is m+1                       |
| **countModZeroEqualsM(a,p,m)**                | m multiples of p in m*p consecutive                       |
| **twoFactorsDensity(a,p1,p2,m)**              | Density for two factors                                   |
| **densityForDivisor(a,modulus,divisor,m)**    | Density for divisor of modulus                            |
| **densityPreservedAfterFiltering(a,p1,p2,m)** | Density preserved after removing p1-multiples             |
| **densityForFactorList(a,factors,M,m)**       | Density for a list of pairwise non-dividing factors dividing M |

## 2.9 Summary (`v1.chapter2.div.properties.Summary`)

| Lemma                        | Statement                                   |
|------------------------------|---------------------------------------------|
| **PropertySummary(a,b,c,m)** | Conjunction of all major div/mod properties |

---

# Domain 3: Lists, Bounds, Integrals

## 3.1 ListUtils (`v1.chapter3.list.ListUtils`)

| Lemma                            | Statement                                        |
|----------------------------------|--------------------------------------------------|
| **listSumAddValue(list,value)**  | `sum(List(value) ++ list) == value + sum(list)`  |
| **listCombine(listA,listB)**     | `sum(listA ++ listB) == sum(listA) + sum(listB)` |
| **listSwap(listA,listB)**        | `sum(listA ++ listB) == sum(listB ++ listA)`     |
| **listAddValueTail(list,value)** | `sum(list ++ List(value)) == value + sum(list)`  |

## 3.2 ListBoundUtils (`v1.chapter3.list.ListBoundUtils`)

| Lemma                                                      | Statement                                                |
|------------------------------------------------------------|----------------------------------------------------------|
| **assertAppendGreaterThan(listA,listB,value)**             | `allGreaterThan(A++B, value)` from both halves           |
| **assertSplitAtPreservesAllGreaterThan(list,index,value)** | `splitAt` preserves `allGreaterThan` on both halves      |
| **assertAppendLessThan(listA,listB,bound)**                | `allLessThan(A++B, bound)` from both halves              |
| **assertSplitAtPreservesAllLessThan(list,index,bound)**    | `splitAt` preserves `allLessThan` on both halves         |
| **assertTransitiveLessThan(list,b,b2)**                    | `allLessThan(list,b) && b <= b2 => allLessThan(list,b2)` |
| **assertGreaterThanAtIndex(list,value,pos)**               | `allGreaterThan(list,v) => list(pos) > v`                |
| **assertLessThanAtIndex(list,bound,pos)**                  | `allLessThan(list,b) => list(pos) < b`                   |
| **assertGreaterThanHeadTail(list,value)**                  | `allGreaterThan(list,v) => head > v && tail satisfies`   |
| **assertTailShiftLeft(list,position)**                     | `list(position) == list.tail(position - 1)`              |

## 3.3 ListUtilsProperties (`v1.chapter3.list.properties.ListUtilsProperties`)

| Lemma                                              | Statement                                                         |
|----------------------------------------------------|-------------------------------------------------------------------|
| **assertAppendToSlice(list,from,to)**              | `slice(from,to) == slice(from,to-1) ++ List(list(to))`            |
| **accessTailShiftRight(list,position)**            | `list.tail(position) == list(position + 1)`                       |
| **assertLastEqualsLastPosition(list)**             | `list.last == list(list.size - 1)`                                |
| **assertSplitAtRecombines(list,index)**            | `front ++ back == list` (keystone)                                |
| **checkAllBiggerThanValueAtIndex(list,value,pos)** | `checkAllBiggerThanValue(list,v) => list(pos) > v`                |
| **checkAllBiggerThanValueHeadTail(list,value)**    | Decomposition of checkAllBiggerThanValue                          |
| **assertSplitAtOne(list)**                         | `splitAt(list,1)._2 == list.tail && ._1 == List(list.head)`       |
| **assertAppendApplyLeft(left,right,k)**            | `(left ++ right)(k) == left(k)` for `k < left.size`               |
| **assertSumPositive(list)**                        | `allGreaterThan(list,0) && nonEmpty => sum(list) > 0`             |
| **assertAppendApplyRight(left,right,k)**           | `(left ++ right)(k) == right(k - left.size)` for `k >= left.size` |

## 3.4 ShiftedList (`v1.chapter3.list.ShiftedList`)

| Lemma                                                    | Statement                                                                |
|----------------------------------------------------------|--------------------------------------------------------------------------|
| **assertAdjacentDifferenceEqualsGap(position)**          | `apply(i+1) - apply(i) == gaps(i)` (instance)                            |
| **assertSamePeriod(other)**                              | `size == other.size` (instance)                                          |
| **assertShiftedApplyIsOriginalPlusOne(origHead,gaps,i)** | `shifted.apply(i) == orig.apply(i+1)`                                    |
| **assertGapTranslation(origHead,gaps,i)**                | `shifted.apply(i+1)-shifted.apply(i) == orig.apply(i+2)-orig.apply(i+1)` |

## 3.5 RotationProperties (`v1.chapter3.list.properties.RotationProperties`)

| Lemma                                            | Statement                                           |
|--------------------------------------------------|-----------------------------------------------------|
| **assertAppendContainsLeft(left,right,x)**       | `left.contains(x) => (left++right).contains(x)`     |
| **assertAppendContainsRight(left,right,x)**      | `right.contains(x) => (left++right).contains(x)`    |
| **assertAppendContainsDecompose(left,right,x)**  | Disjunctive decomposition of ++ membership          |
| **assertAppendContainsSwap(left,right,x)**       | Membership is order-independent over ++             |
| **assertRotateContainsForward(list,index,x)**    | Rotation preserves elements (forward)               |
| **assertRotateContainsBackward(list,index,x)**   | Rotation preserves elements (backward)              |
| **assertRotateSameSize(list,index)**             | `rotateAt(list,index).size == list.size`            |
| **assertRotateSameSum(list,index)**              | `sum(rotateAt(list,index)) == sum(list)`            |
| **assertRotateSameLowerBound(list,index,value)** | Rotation preserves `allGreaterThan`                 |
| **assertRotateSameUpperBound(list,index,bound)** | Rotation preserves `allLessThan`                    |
| **assertRotatedAtIndexPlusOne(list,k)**          | `rotateAt(list,1)(k) == list(k+1)` for `k+1 < size` |

## 3.6 ListRepeatProperties (`v1.chapter3.list.properties.ListRepeatProperties`)

| Lemma                                                            | Statement                                                |
|------------------------------------------------------------------|----------------------------------------------------------|
| **assertModStableUnderSize(index,size)**                         | `mod(index-size, size) == mod(index, size)`              |
| **assertRepeatSumMultiplier(list,times)**                        | `sum(repeat(list,times)) == times * sum(list)`           |
| **assertConcatAccessLeft(listA,listB,index)**                    | `(A++B)(index) == A(index)` for `index < A.size`         |
| **assertConcatAccessRight(listA,listB,index)**                   | `(A++B)(index) == B(index-A.size)` for `index >= A.size` |
| **assertRepeatSize(list,times)**                                 | `repeat(list,times).size == list.size * times`           |
| **assertRepeatAllGreaterThan(list,times,value)**                 | Repeat preserves `allGreaterThan`                        |
| **assertRepeatConcat(list,times)**                               | `repeat(list,times) == list ++ repeat(list,times-1)`     |
| **assertRepeatSumDecomposition(list,times)**                     | Sum decomposes as head + rest                            |
| **assertRepeatSumTimes(list,times)**                             | `sum(repeat(list,times)) == sum(list) * times`           |
| **assertRepeatedIndex(list,times,index)**                        | `repeat(list,times)(index) == list(mod(index,size))`     |
| **assertMergePreservesListSum(values,mergeIndex)**               | Merge preserves list sum                                 |
| **assertMergeSumBase(oldValues,newValues)**                      | Base case for merge sum                                  |
| **assertMergeSumStep(oldValues,newValues)**                      | Step case for merge sum                                  |
| **assertSumNewValuesAfterMerge(oldValues,newValues,mergeIndex)** | New values sum after merge                               |
| **assertMergeSumPreserved(oldValues,newValues)**                 | `sum(newValues) == sum(oldValues)`                       |

## 3.7 RepeatedListProperties (`v1.chapter3.list.properties.RepeatedListProperties`)

| Lemma                        | Statement                                           |
|------------------------------|-----------------------------------------------------|
| **assertSumBase**            | `RepeatedList(list,1).sum == sum(list)`             |
| **assertSumStep**            | Step case for repeated sum                          |
| **assertSumMultiplier**      | `RepeatedList(list,times).sum == times * sum(list)` |
| **assertElementNotMultiple** | Repeated list element not multiple of filter        |

## 3.8 IntegralProperties (`v1.chapter3.list.integral.properties.IntegralProperties`)

| Lemma                                              | Statement                                                |
|----------------------------------------------------|----------------------------------------------------------|
| **assertHeadValueMatchDefinition(integral)**       | `integral.head == integral.list.head + integral.init`    |
| **assertAccDifferenceEqualsTailHead(integral)**    | `acc(1) - acc(0) == list(1)`                             |
| **assertAccDiffMatchesList(integral,position)**    | `acc(pos+1) - acc(pos) == list(pos+1)`                   |
| **assertAccMatchesApply(integral,position)**       | `acc(position) == apply(position)`                       |
| **assertSizeAccEqualsSizeList(integral)**          | `acc.size == list.size`                                  |
| **assertLastEqualsSum(integral)**                  | `integral.last == init + sum(list)`                      |
| **assertIntegralEqualsSum(integral,position)**     | `apply(pos) == init + sum(slice(list,0,pos))`            |
| **assertLast(integral)**                           | `apply(size-1) == integral.last`                         |
| **assertIntegralStrictlyIncreasing(integral,a,b)** | `allGreaterThan(list,0) && b > a => apply(b) > apply(a)` |
| **assertGapsPositive(integral,pos)**               | `apply(pos+1) > apply(pos) => list(pos+1) > 0`           |

## 3.9 SortedList (`v1.chapter3.list.SortedList`)

| Lemma                                      | Statement                                              |
|--------------------------------------------|--------------------------------------------------------|
| **insertSorted(x,list)**                   | Postcondition: sorted input implies sorted output      |
| **sortFiltered(list)**                     | Postcondition: output is ascending                     |
| **assertSortFilteredAscending(list)**      | `sortFiltered` produces ascending list                 |
| **assertInsertSortedAscending(x,list)**    | `insertSorted` preserves ascending                     |
| **assertTailAscending(list)**              | Tail of ascending is ascending                         |
| **assertRemoveKeepsAscending(list,index)** | `removeAt` preserves ascending                         |
| **assertIsAscendingAtIndex(list,i)**       | `isAscending(list) => list(i+1) > list(i)` for valid i |
| **assertSortFilteredNonEmpty(list)**       | `list.nonEmpty => sortFiltered(list).nonEmpty`        |

## 3.10 MinBoundList (`v1.chapter3.list.MinBoundList`)

| Lemma                                                         | Statement                    |
|---------------------------------------------------------------|------------------------------|
| **assertTailGreaterThan(list,lowerBound)**                    | Tail preserves lower bound   |
| **assertFilterPreservesGreaterThan(list,lowerBound,divisor)** | Filter preserves lower bound |

## 3.11 MaxBoundList (`v1.chapter3.list.MaxBoundList`)

| Lemma                                                      | Statement                    |
|------------------------------------------------------------|------------------------------|
| **assertTailLessThan(list,upperBound)**                    | Tail preserves upper bound   |
| **assertFilterPreservesLessThan(list,upperBound,divisor)** | Filter preserves upper bound |

## 3.12 ListProduct (`v1.chapter3.list.properties.ListProduct`)

| Lemma                         | Statement                                           |
|-------------------------------|-----------------------------------------------------|
| **singletonProduct(x)**       | `product(List(x)) == x`                             |
| **productPullOutElement**     | `product(A ++ List(e) ++ B) == e * product(A ++ B)` |
| **productConcatLemma**        | `product(A ++ B) == product(A) * product(B)`        |
| **productConcatCommutative**  | `product(A ++ B) == product(B ++ A)`                |
| **positiveProduct(elements)** | Positive elements => positive product               |

## 3.13 ListProductDiv (`v1.chapter3.list.properties.ListProductDiv`)

| Lemma                             | Statement                                  |
|-----------------------------------|--------------------------------------------|
| **ListProductDiv**                | `product(elements) mod elements.head == 0` |
| **allElementsDivideProduct**      | Every element divides the product          |
| **insertedElementDividesProduct** | Inserted element divides resulting product |

## 3.14 SliceEquivalenceLemmas (`v1.chapter3.list.properties.SliceEquivalenceLemmas`)

| Lemma                                   | Statement                                |
|-----------------------------------------|------------------------------------------|
| **sliceEqualsSpec**                     | `headRecursiveSlice == indexRangeValues` |
| **appendOne**                           | `list ++ List(e) == list :+ e`           |
| **appendCons**                          | `Cons(h,t) :+ e == Cons(h, t :+ e)`      |
| **tailHeadAndIndexRangeSlicesAreEqual** | All three slicing strategies equivalent  |

---

# Domain 4: Cycles and Cycle Integrals

## 4.1 CycleUtils (`v1.chapter4.cycle.CycleUtils`)

| Lemma                          | Statement                                        |
|--------------------------------|--------------------------------------------------|
| **checkPositiveOrZeroAtIndex** | All non-negative => indexed element non-negative |
| **checkPositiveOrZeroCons**    | Cons preserves checkPositiveOrZero               |
| **collectRotatedValueAt**      | Rotated collection value at position             |

## 4.2 CycleProperties (`v1.chapter4.cycle.properties.CycleProperties`)

| Lemma                                   | Statement                                            |
|-----------------------------------------|------------------------------------------------------|
| **findValueInCycle**                    | `cycle(key) == cycle.values(mod(key,size))`          |
| **assertModCycleEqualsMemCycle**        | ModCycle and MemCycle agree for same values          |
| **smallValueInCycle**                   | `key < size => cycle(key) == cycle.values(key)`      |
| **valueMatchAfterManyLoops**            | `cycle(key) == cycle(key + size*m)`                  |
| **valueMatchAfterManyLoopsInBoth**      | Both m1 and m2 cases hold                            |
| **propagateModFromValueToCycle**        | Mod propagates from arbitrary position to base range |
| **assertCycleOfPosEqualsCycleOfModPos** | `cycle(pos) == cycle.values(mod(pos,size))`          |
| **cycleValuePositiveOrZero**            | All values >= 0 => cycle(pos) >= 0                   |
| **rotateAtValue**                       | `rotateAt(cycle,k)(i) == cycle(i+k)`                 |

## 4.3 MemCycleProperties (`v1.chapter4.cycle.memory.properties.MemCycleProperties`)

| Lemma                                   | Statement                                   |
|-----------------------------------------|---------------------------------------------|
| **findValueInCycle**                    | `cycle(key) == cycle.values(mod(key,size))` |
| **smallValueInCycle**                   | Direct lookup when key < size               |
| **assertRepeatedValuesCycleMatches**    | Repeating cycle values preserves value      |
| **valueMatchAfterManyLoops**            | `cycle(key) == cycle(key + size*m)`         |
| **valueMatchAfterManyLoopsInBoth**      | Both m1 and m2                              |
| **propagateModFromValueToCycle**        | Mod propagation to base range               |
| **assertCycleOfPosEqualsCycleOfModPos** | Equivalence chain                           |

## 4.4 CycleCheckMod (`v1.chapter4.cycle.memory.properties.CycleCheckMod`)

| Lemma                           | Statement                                      |
|---------------------------------|------------------------------------------------|
| **forAnyCheckModValuesRemains** | `checkMod` preserves `cycle.values`            |
| **notEvaluatedNotInTheList**    | Unevaluated dividend not in tracking lists     |
| **evaluatedInSomeList**         | After checkMod, dividend in some tracking list |
| **oneListNotInOther**           | Dividend in at most one tracking list          |
| **ifInAllModAll**               | All-values-zero classification correct         |
| **ifInSomeModSome**             | Some-values-zero classification correct        |
| **ifInNoneModNone**             | None-values-zero classification correct        |
| **allModZeroPropagate**         | All-zero class propagates correctly            |
| **noModZeroPropagate**          | No-zero class propagates correctly             |
| **someModZeroPropagate**        | Some-zero class propagates correctly           |

## 4.5 RecursiveCycle (`v1.chapter4.cycle.recursive.RecursiveCycle`)

| Lemma                        | Statement                                               |
|------------------------------|---------------------------------------------------------|
| **applyStructure**           | `pos < size => values(pos); else values(mod(pos,size))` |
| **cycleValuePositiveOrZero** | All >= 0 => apply(pos) >= 0                             |
| **cycleValueBiggerThan**     | All > x => apply(pos) > x                               |
| **rotateAtValue**            | Rotation matches expected                               |

## 4.6 RecursiveCycleMatchesModCycle (`v1.chapter4.cycle.recursive.properties.RecursiveCycleMatchesModCycle`)

| Lemma                                              | Statement                                             |
|----------------------------------------------------|-------------------------------------------------------|
| **assertCycleAndRecursiveCycleMathForSmallValues** | ModCycle and RecursiveCycle agree for small positions |
| **assertCycleAndRecursiveCycleMathForAnyValues**   | ModCycle and RecursiveCycle agree for all positions   |

## 4.7 GapCycle (`v1.chapter4.cycle.gap.GapCycle`)

| Lemma                                                    | Statement                                             |
|----------------------------------------------------------|-------------------------------------------------------|
| **assertMemCycleValuesPositive(gc)**                     | All memCycle.values > 0                               |
| **assertMemCyclePeriodPositive(gc)**                     | `gc.memCycle.period > 0`                              |
| **assertCumulativeSumPositive(gc,pos)**                  | `cumulativeSum(pos) > 0`                              |
| **assertAllGreaterThanImpliesCheckPositiveOrZero(list)** | `allGreaterThan(list,0) => checkPositiveOrZero(list)` |

## 4.8 CycleIntegralProperties (`v1.chapter4.cycle.integral.recursive.properties.CycleIntegralProperties`)

| Lemma                                                      | Statement                                                     |
|------------------------------------------------------------|---------------------------------------------------------------|
| **assertRepeatedValuesIntegralMatches**                    | `repeatedCI(pos) == originalCI(pos)` for `pos < originalSize` |
| **assertCycleIntegralIncreasing(ci,a,b)**                  | Positive gaps => `ci(b) > ci(a)` for `b > a`                  |
| **assertCycleIntegralEqualsSumFirstPosition(ci)**          | `ci(0) == init + cycle(0)`                                    |
| **assertCycleIntegralEqualsSumSmallPositions(ci,pos)**     | `ci(pos) == sum(first-values-slice)` by induction             |
| **assertCycleIntegralEqualsSliceSum(ci,pos)**              | `ci(pos) == sum(slice of cycle values)`                       |
| **assertNextPosition(ci,pos)**                             | `ci(pos) == ci(pos-1) + cycle(pos)`                           |
| **assertDiffEqualsCycleValue(ci,pos)**                     | `ci(pos+1) - ci(pos) == cycle(pos+1)`                         |
| **assertSameDiffAfterCycle(ci,pos)**                       | `ci(b+size)-ci(a+size) == ci(b)-ci(a)`                        |
| **assertLastElementBeforeLoop(ci)**                        | `ci(size-1) == sum(first-values-slice)`                       |
| **assertSumModValueAsListEqualsCycleIntegralLoop(ci,pos)** | `ci(pos) == sum(mod-values-list)`                             |
| **assertCycleIntegralEqualsSumOfModValuesAsList(ci,pos)**  | Wrapper for above                                             |
| **assertFirstValuesAsSliceEqualsModValuesAsList(ci,pos)**  | Slice == mod-values for small positions                       |
| **assertCycleValuePositive(ci,pos)**                       | `cycle(pos) > 0` when all values > 0                          |
| **assertCycleIntegralPositive(ci,pos)**                    | `ci(pos) > 0` when init >= 0 and all values > 0               |
| **assertConsecutiveGapSumEqualsDiff(ci,k)**                | `ci(k+1)-ci(k-1) == cycle(k)+cycle(k+1)`                      |

## 4.9 ClassicCycleIntegralProperties (`v1.chapter4.cycle.integral.classic.properties.ClassicCycleIntegralProperties`)

Compatibility property surface for the original classic package. The lemmas now
operate on the canonical `CycleIntegral` class; use
`CycleIntegralProperties` (§4.8) for new proof work.

## 4.10 CycleIntegralOnesProperties (`v1.chapter4.cycle.integral.recursive.properties.CycleIntegralOnesProperties`)

| Lemma                                                     | Statement                                   |
|-----------------------------------------------------------|---------------------------------------------|
| **assertCycleIntegralOfOnes(init,pos)**                   | For unit cycle: `ci(pos) == init + pos + 1` |
| **assertCycleIntegralOfOnesStrictlyIncreasing(init,a,b)** | `ci(b) > ci(a)` for `b > a` with unit cycle |

## 4.11 CycleIntegralFilterProperties (`v1.chapter4.cycle.integral.recursive.properties.CycleIntegralFilterProperties`)

| Lemma                                       | Statement                                                                          |
|---------------------------------------------|------------------------------------------------------------------------------------|
| **assertCITelescopeRecurrence(ci,from,to)** | `ci(to)-ci(from) == cycle(to)+(ci(to-1)-ci(from))`                                 |
| **assertSurvivorAtNotMultiple**             | `mod(survivors(index), fv) != 0` for all survivors                                 |
| **assertCIShiftEqualsSum**                  | `ci(pos + size) - ci(pos) == ci.sum`                                               |
| **assertMergedGapIsCITelescope**            | `ci(to) - ci(from) > 0` for consecutive survivors                                  |
| **assertGapsFromValuesTail**                | `gapsFromValues(list).tail == gapsFromValues(list.tail)`                           |
| **assertGapsFromValuesTailAtIndex**         | `gapsFromValues(list)(index + 1) == gapsFromValues(list.tail)(index)`              |
| **assertGapsFromValuesAtIndex**             | `gapsFromValues(list)(index) == list(index+1) - list(index)`                       |
| **assertGapsFromValuesSize**                | `gapsFromValues(list).size + 1 == list.size`                                       |
| **assertFirstSurvivorHead**                 | `survivorValues(ci,fv,start,count).head == ci(start)`                              |
| **assertNewCIGeneratesFiltered**            | `newCI(pos) == survivors(pos)` with correct gap cycle                              |
| **assertNewCIMatchesSurvivors**             | `newCI(pos) == survivors(pos + 1)`                                                 |
| **assertSameBeforeMerge**                   | `newCI.cycle(until) == oldCI.cycle(until)` for `until < mergeIndex`                |
| **assertShiftAtMerge**                      | `newCI.cycle(mergeIndex) == oldCI.cycle(mergeIndex) + oldCI.cycle(mergeIndex+1)`   |
| **assertShiftAfterMerge**                   | `newCI.cycle(until) == oldCI.cycle(until+1)` for `until > mergeIndex`              |
| **assertRemoveOneMultiple**                 | Removing one multiple at position correctly updates the integral                   |
| **assertFindFirstMultipleCorrect**          | `findFirstMultiple(ci,fv,start,until)` returns first pos with `mod(ci(pos),fv)==0` |
| **assertSameCIWithSameCycle**               | Same cycle values + same init => identical `apply` at all positions                |
| **assertReplicatedCycleValueEqual**         | `replicatedCI(pos) == originalCI(pos)` when pos in original range                  |
| **assertRemoveMultipleModNotZero**          | After removing a multiple position, merged gap `mod fv != 0`                       |
| **assertCycleAtSizeMatch**                  | `oldCI.cycle(pos) == newCI.cycle(pos)` at matching positions                       |
| **assertNewCIAtSizeEqualsOld**              | `newCI(0) == oldCI(0) && newCI.cycle.size + 1 == oldCI.cycle.size`                 |
| **assertGapsFromSurvivorsMatchCI**          | `newCI.cycle(pos) == survivors(pos+1) - survivors(pos)`                            |
| **assertFilterMergeComposition**            | Filter-then-merge produces correct CI matching survivors                           |
| **assertNextGapsValid**                     | `newCI` gaps are positive and `mod != 0` for filter value                          |

## 4.12 GapProperties (`v1.chapter4.cycle.integral.recursive.properties.GapProperties`)

| Lemma                                                                        | Statement                                                                       |
|------------------------------------------------------------------------------|---------------------------------------------------------------------------------|
| **assertRotateOneShiftsIntegralByOne(head,gaps,i)**                          | Rotation-by-1 + head shift = integral shift by 1                                |
| **assertRotateOneCycleIntegralShiftsByOne(originalCI,shiftedCI,i)**          | Rotated backing cycle + shifted initial value shifts CI by 1 within one period  |
| **assertRepeatedGapsPreservesIntegral(ci,repeatedCI,times,pos)**             | Repeated gaps preserve integral at bounded pos                                  |
| **assertTwoGapSumEqualsDiff(ci,k)**                                          | Delegate to `CycleIntegralProperties.assertConsecutiveGapSumEqualsDiff`          |
| **assertMergedGapPositive(ci,fv,from,to)**                                   | Merged survivor gap > 0                                                         |
| **assertFirstSurvivorIsHead(ci,fv,start,count)**                             | First survivor = CI head                                                        |
| **assertSurvivorsNonEmpty(ci,fv,start,count)**                               | Survivors list non-empty                                                        |
| **allMultiplesInRange(ci,fv,from,until)**                                    | Predicate: every CI value in `[from, until)` is a multiple of fv                |
| **assertAllMultiplesInRangeTail(ci,fv,from,until)**                          | Tail of a non-empty all-multiple prefix is all-multiple                         |
| **assertFirstSurvivorAtPosition(ci,fv,start,count,pos)**                     | If `[start,pos)` are multiples and `pos` survives, head survivor is `ci(pos)`   |
| **assertSurvivorValuesSplitAtFirstPosition(ci,fv,start,count,pos)**          | If `[start,pos)` are multiples and `pos` survives, split survivors at `ci(pos)` |
| **assertSurvivorValuesContainsNonMultipleAtPosition(ci,fv,start,count,pos)** | Scanned non-multiple CI value is kept in survivors                              |
| **assertSurvivorValuesContainsOnlyNonMultiples(ci,fv,start,count,value)**    | Every value kept in survivors is a non-multiple                                 |
| **assertSurvivorValuesExcludesMultipleAtPosition(ci,fv,start,count,pos)**    | Scanned multiple CI value is excluded from survivors                            |
| **assertLastSurvivorIsLastScanned(ci,fv,start,count)**                       | Last survivor = last scanned                                                    |
| **assertCIModDivFormula(ci,pos)**                                            | `ci(pos) == ci(pos%size) + (pos/size)*ci.sum`                                   |
| **assertFilteredSumEqualsOriginalSum(ci,fv)**                                | Filtered sum = ci.sum (1 period, size+1 positions)                              |
| **assertModIsPeriodic(ci,m,pos)**                                            | `mod(ci(pos),m) == mod(ci(pos%size),m)` when `mod(ci.sum,m)==0`                 |
| **assertPeriodicShift(ci,k)**                                                | `ci(k+size) - ci(k) == ci.sum`                                                  |
| **assertFullCycleShift(ci,pos)**                                             | One period shift                                                                |
| **assertMultiCycleShift(ci,pos,m)**                                          | `ci(pos+size*m) == ci(pos) + m*ci.sum`                                          |

## 4.13 ModCycleIntegralProperties (`v1.chapter4.cycle.integral.mod.ModCycleIntegralProperties`)

| Lemma                                    | Statement                                                |
|------------------------------------------|----------------------------------------------------------|
| **assertFirstValuesMatchIntegral**       | `apply(pos) == integralValues(pos) + init` for small pos |
| **assertSimplifiedDiffValuesMatchCycle** | Simplified diff values match cycle                       |
| **assertModCycleEqualsCycleIntegral**    | ModCycleIntegral == CycleIntegral                        |
| **assertCycleIntegralMatchModCycleDef**  | CI matches ModCycle definition                           |

---

# Domain 5: Primes and Coprimality

## 5.1 CoprimeUtils (`v1.chapter5.prime.CoprimeUtils`)

| Lemma                                                 | Statement                                             |
|-------------------------------------------------------|-------------------------------------------------------|
| **assertModZero(n)**                                  | `mod(0,n) == 0`                                       |
| **assertModZeroImpliesDivTimesBEqualsA(a,b)**         | `mod(a,b)==0 => div(a,b)*b == a`                      |
| **assertMultipleModZero(k,n)**                        | `mod(k*n, n) == 0`                                    |
| **assertIsCoprimeForAll(n,primes)**                   | `isCoprime(n,primes) => mod(n,p) != 0` for each prime |
| **assertHasPrimeFactorImpliesNotCoprime(n,d,primes)** | Prime factor => not coprime                           |
| **assertNoDivisorByFactorList(n,d,primes)**           | Coprime to primes + d has factor => mod(n,d) != 0     |

## 5.2 BezoutUtils (`v1.chapter5.prime.BezoutUtils`)

| Lemma                                                             | Statement                                                                                     |
|-------------------------------------------------------------------|-----------------------------------------------------------------------------------------------|
| **assertBezoutIdentity(a,b)**                                     | Extended GCD exposes a positive Bezout linear combination                                     |
| **assertGcdDividesBoth(a,b)**                                     | Extended GCD result divides both inputs                                                       |
| **assertCoprimeGcdOne(h,p)**                                      | Positive `h < p` and `mod(h,p) != 0` imply `gcd(h,p) == 1` for prime `p`                      |
| **assertCoprimeLinearCombinationOne(h,p)**                        | Coprime `h` and prime `p` admit a Bezout combination equal to 1                               |
| **assertDivTimesAnyIsDiv(multiple,multiplier,divisor)**           | Divisibility by `divisor` is preserved when multiplying by any integer `multiplier`; `divisor` need not be prime |
| **assertPrimeDivProductImpliesDivFactor(k,h,p)**                  | If prime `p` divides `k*h` and `0 < h < p`, then `p` divides `k`                              |
| **assertPrimeDivKhImpliesDivK(k,h,p)**                            | If prime `p` divides `k*h` and `mod(h,p) != 0`, then `p` divides `k`                          |
| **assertPrimeProductNotDivisible(k,h,p)**                         | If neither factor is divisible by prime `p`, then `k*h` is not divisible by `p`               |
| **assertCoprimeStepNonzeroAfterZero(a,step,p,d)**                 | A nonzero coprime step cannot hit two multiples of prime `p` within `0 < d < p`               |
| **assertCoprimeStepOrderedNonzeroAfterZero(r,step,p,i,j)**        | Once `r + i*step` is divisible by `p`, no later offset `j < p` is divisible                   |
| **assertCoprimeStepAtMostOneZero(r,step,p,i,j)**                  | At most one offset in `[0,p)` makes `r + offset*step` divisible by prime `p`                  |
| **assertSameResidueOffsetPreservesZero(r,step,p,i,k)**            | Same-residue nonnegative stepped offsets preserve divisibility by `p`                         |
| **assertSameSteppedResiduePreservesZero(r,step,p,i,j)**           | Equal stepped residues transport divisibility from offset `i` to offset `j`                   |
| **assertCoprimeStepOrderedResiduesDistinct(step,p,i,j)**          | Ordered offsets in `[0,p)` have distinct stepped residues when `step` is coprime to prime `p` |
| **assertCoprimeStepResiduesEqualImpliesOffsetsEqual(step,p,i,j)** | Equal stepped residues in `[0,p)` imply equal offsets when `step` is coprime to prime `p`     |
| **assertModRepresentativePreservesScaledResidue(raw,scale,p)**    | Replacing `raw` by `mod(raw,p)` preserves the residue of `raw*scale` modulo `p`               |
| **coprimeStepResidueOffset(step,p,target)**                       | Returns an offset in `[0,p)` whose stepped residue is the target modulo prime `p`             |
| **assertCoprimeStepHitsResidue(step,p,target)**                   | A nonzero coprime step hits any target residue modulo prime `p` from some offset in `[0,p)`   |
| **assertSteppedOffsetFromOrdinaryZeroOffset(r,step,p,i)**         | A stepped offset matching `findZeroOffset(r,p)` modulo `p` makes `r+i*step` divisible         |
| **coprimeStepZeroOffset(r,step,p)**                               | Returns an offset in `[0,p)` that makes `r+offset*step` divisible by prime `p`                |
| **assertCoprimeStepZeroOffsetUnique(r,step,p,i)**                 | Any zero-hitting offset in `[0,p)` equals `coprimeStepZeroOffset(r,step,p)`                   |

## 5.3 Prime (`v1.chapter5.prime.Prime`)

| Lemma                                              | Statement                                          |
|----------------------------------------------------|----------------------------------------------------|
| **noDivisorInRangeExcludesValue(n,from,to,value)** | `noDivisorInRange(n,from,to) => mod(n,value) != 0` |

## 5.4 PrimeUtils (`v1.chapter5.prime.PrimeUtils`)

| Lemma                                       | Statement                                      |
|---------------------------------------------|------------------------------------------------|
| **primorialConcatLemma(prefix,suffix)**     | `primorial(A++B) == primorial(A)*primorial(B)` |
| **primorialUnfold(primes)**                 | `primorial(p::ps) == p.value * primorial(ps)`  |
| **primorialPositive(primes)**               | `primorial(primes) > 0`                        |
| **primeIsCoprimeWithSmallerList(v,primes)** | Prime larger than head is coprime to list      |

## 5.5 SortedPrimeList (`v1.chapter5.prime.SortedPrimeList`)

| Lemma                                       | Statement                           |
|---------------------------------------------|-------------------------------------|
| **assertSortFilteredDescending(list)**      | `sortFiltered` preserves descending |
| **assertInsertSortedDescending(x,list)**    | `insertSorted` preserves descending |
| **assertTailDescending(list)**              | Tail of descending is descending    |
| **assertRemoveKeepsDescending(list,index)** | `removeAt` preserves descending     |

## 5.6 FilterPreservesPrimesProperties (`v1.chapter5.prime.properties.FilterPreservesPrimesProperties`)

| Lemma                                                             | Statement                                      |
|-------------------------------------------------------------------|------------------------------------------------|
| **noDivisorInRangeImpliesModNonZero(n,from,to,d)**                | Bridge: noDivisorInRange => mod != 0           |
| **assertPrimeNotDivisibleByDistinctPrime(q,p)**                   | Distinct primes: `mod(q,p) != 0`               |
| **assertFilterPreservesAllPrimes(q,filterPrime)**                 | Prime not removed by filtering different prime |
| **assertFilteredContainsAllPrimes(originalPrimes,filterPrime,q)** | All primes != filterPrime survive              |

## 5.7 PrimeProperties (`v1.chapter5.prime.properties.PrimeProperties`)

| Lemma                                                      | Statement                                        |
|------------------------------------------------------------|--------------------------------------------------|
| **findSmallestDivisorEquiv(n,from)**                       | Smallest divisor semantics                       |
| **findSmallestDivisorIsNImpliesNoDivisorInRange(n,from)**  | `result==n => no divisor`                        |
| **findSmallestDivisorReturnsFromIfZero(n,from)**           | `mod(n,from)==0 => result==from`                 |
| **findSmallestDivisorResultModZeroFrom(n,from,d)**         | Divisibility of result                           |
| **findSmallestDivisorResultModZero(n,d)**                  | Wrapper for above                                |
| **assertSmallestDivisorIsPrimeDirect(n,d,from)**           | Smallest divisor has no smaller divisor          |
| **assertSmallestDivisorIsPrime(n,d)**                      | Smallest divisor is prime                        |
| **primorialPlusOneModAny(primes)**                         | `primorial+1` not divisible by any prime in list |
| **primorialPlusOneTailLoop(previous,current)**             | Inductive engine for above                       |
| **newPrimeNotInList(primes)**                              | Euclid-constructed prime not in list             |
| **notContainsFromValueNotMatchesAny(primes,sortedList,d)** | Bridge: not matches => not contains              |
| **euclidPrimeGreaterThanHead(sortedList)**                 | Euclid prime > head                              |
| **euclidTheorem(primes)**                                  | Euclid's theorem                                 |
| **assertNoDivisorInRangeFromHelper(n,primes,from,to)**     | Coprime => no divisor in range                   |
| **assertHeadIsPrime(head,primesTail)**                     | Coprime to tail + covered range => prime         |
| **assertFindSmallestDivisorAtMost(n,from,q)**              | Divisor q => smallest divisor <= q               |
| **assertCompositeHasDivisorStrictlyBelowN(n)**             | Composite has divisor < n                        |
| **assertSmallestDivisorAtMostSqrt(n)**                     | `d*d <= n` for smallest divisor d                |
| **assertDivisibleByFactorListNotCoprime(n,d,primes)**      | Divisible by non-coprime => not coprime          |
| **assertDivisorBelowHead(d,head)**                         | `d*d < head*head => d < head`                    |

## 5.8 AllPrimesSoFarDensity (`v1.chapter5.prime.properties.AllPrimesSoFarDensity`)

| Lemma                                                    | Statement                                                              |
|----------------------------------------------------------|------------------------------------------------------------------------|
| **assertHeadDensityPreservedAfterPreviousFiltersConditional(start,head,previous,blocks)** | Conditional Track B2 bridge: repeated two-prime density preservation over previous filters |
| **assertHeadDensityPreservedAfterAllPreviousFilters(primes,start,blocks)** | `AllPrimesSoFarList` wrapper discharging previous-prime positivity and `< head` bounds for the Track B2 bridge |
| **assertDensityForAllPrimesSoFarConditional(primes,start,blocks)** | Conditional bridge from `AllPrimesSoFarList` to `densityForFactorList` |
| **assertPrimeValuesDividePrimorial(primes)**             | Prime values from `AllPrimesSoFarList` all divide their primorial      |

---

# Domain 6: Sieve Sequence

## 6.1 SieveSequenceProperties (`v1.chapter6.seq.sieve.SieveSequenceProperties`)

| Lemma                               | Statement            |
|-------------------------------------|----------------------|
| **assertStrictlyIncreasing(seq,k)** | `seq(k+1) > seq(k)`  |
| **assertHeadIsMinimum(seq,k)**      | `seq(k) >= seq.head` |
| **assertAllValuesPositive(seq,k)**  | `seq(k) > 0`         |
| **assertHeadIsPrime(seq)**          | `seq.head` is prime  |

## 6.2 CycleSieveSequence (`v1.chapter6.seq.sieve.CycleSieveSequence`)

| Lemma                             | Statement         |
|-----------------------------------|-------------------|
| **assertNextHeadGreaterThanHead** | `apply(1) > head` |
| **repeatedCycle(times)**          | Side-by-side helper: physically repeat current gap storage without changing primes |
| **assertRepeatedCycleApplyMatches(times,position)** | Repeated physical storage emits the same sequence value before filtering |

## 6.3 SieveSequenceNextLevel (`v1.chapter6.seq.sieve.SieveSequenceNextLevel`)

| Lemma                                                      | Statement                                                                           |
|------------------------------------------------------------|-------------------------------------------------------------------------------------|
| **assertAllGreaterThanReverse(list,value)**                | `allGreaterThan(list, v) == allGreaterThan(list.reverse, v)`                        |
| **assertCollectGapsAllPositive(seq,...)**                  | `allGreaterThan(collectGaps(seq), 0)`                                               |
| **assertNextPrimesNonEmpty(seq)**                          | `seq.next.primes.nonEmpty`                                                          |
| **assertNextHeadPositive(seq)**                            | `seq.next.head.value > 0`                                                           |
| **assertNextPrimesPositive(seq)**                          | `allGreaterThan(primeValues(seq.next.primes), 0)`                                   |
| **assertNextHeadBiggerThanOne(seq)**                       | `seq.next.head.value > 1`                                                           |
| **assertNextPrimesBiggerThanOne(seq)**                     | `allGreaterThan(primeValues(seq.next.primes), 1)`                                   |
| **assertNextTailProductEqualOrBiggerThanElements(seq)**    | `product(tailPrimes) >= each tail prime value`                                      |
| **assertNextHeadCoprimeToPrimes(seq)**                     | `isCoprime(nextHead, allPrimeValues)`                                               |
| **assertNextExpandedCoprime(seq)**                         | Expanded residues remain coprime to tail primes                                     |
| **assertNextFilteredCoprime(seq)**                         | Filtered residues remain coprime to tail primes                                     |
| **assertResiduesCoprime(seq)**                             | `all r in residues(seq): isCoprime(r, tailPrimes)`                                  |
| **assertNextResiduesNonEmpty(seq)**                        | `nextResidues(seq).nonEmpty` for `modulus >= 2`, discharging the density theorem's nonempty precondition |
| **assertNextGapsNonEmpty(seq)**                            | `nextGaps(seq).nonEmpty`                                                            |
| **assertNextGapsSize(seq)**                                | `nextGaps(seq).size == nextSorted(seq).list.size`                                   |
| **assertNextSortedStrictlyAscending(seq,i)**               | `nextSorted(seq).list(i+1) > nextSorted(seq).list(i)`                               |
| **assertNextGapsAllPositiveGivenSortedBounds(seq)**        | `sortFiltered` sortedness plus range/head bounds imply `allGreaterThan(nextGaps,0)` |
| **assertNextRotatedGapsAllPositiveGivenSortedBounds(seq)** | Positive next gaps imply rotated next gaps are positive                             |

## 6.4 SieveUtils (`v1.chapter6.seq.sieve.SieveUtils`)

| Lemma                                                             | Statement                                                              |
|-------------------------------------------------------------------|------------------------------------------------------------------------|
| **assertIsCoprimeSound(value,primes)**                            | `isCoprime(value, primes) => mod(value, p) != 0` for all `p` in primes |
| **assertModZeroImpliesDivTimesBEqualsA(a,b)**                     | `mod(a,b)==0 => div(a,b)*b == a`                                       |
| **assertModZero(n)**                                              | `mod(0, n) == 0`                                                       |
| **assertMultipleModZero(k,n)**                                    | `mod(k*n, n) == 0`                                                     |
| **assertAddPreservesNotZeroMod(v,p,add)**                         | Adding multiple of `p` preserves `mod != 0`                            |
| **assertProductNonNegative(list)**                                | Product of positive list `>= 0`                                        |
| **assertHeadDividesProduct(list)**                                | `mod(product(list), list.head) == 0`                                   |
| **assertAllElementsDivideProduct(list)**                          | Every element divides the product                                      |
| **assertAllFromPrefix(prefixProd,list)**                          | Prefix product recursion helper                                        |
| **assertMultiplePreservesDivisible(a,b,p)**                       | `mod(b,p)==0 => mod(a*b,p)==0`                                         |
| **assertExpandedCoprime(r,i,modulus,primes)**                     | `r + i*modulus` coprime to primes                                      |
| **assertExpandedCoprimeViaPrefix(r,i,modulus,primes,prefixProd)** | Recursive version                                                      |
| **assertExpandedForAllJHelper(r,modulus,p,j,primes)**             | For all `j` in `[0,p)`, expanded values coprime                        |
| **assertExpandedForAllJ(r,modulus,p,primes)**                     | Wrapper for above                                                      |
| **assertAllRExpandedCoprime(modulus,p,primes)**                   | Every coprime residue expanded keeps coprimality                       |
| **assertAllRExpandedCoprimeRec(r,modulus,p,primes)**              | Recursive helper                                                       |
| **assertDivTransitive(c,b,a)**                                    | `mod(c,b)==0 && mod(b,a)==0 => mod(c,a)==0`                            |
| **assertFilterNonEmpty(list,divisor)**                            | Filter preserves non-emptiness                                         |
| **countZeroOffsets(r,step,p,i)**                                  | Counts zero residues in stepped offsets `i..p-1`, bounded by `p - i`   |
| **assertCountZeroOffsetsFromWitness(r,step,p,i,witness)**         | If `witness` is the zero offset, count from `i` is `1` iff `i <= witness` |
| **assertCountZeroOffsetsOne(r,step,p)**                           | `countZeroOffsets(r,step,p,0) == 1` for prime `p` and coprime step     |
| **assertIsCoprimeForAll(n,primes)**                               | `isCoprime(n,primes) => mod(n, p) != 0` for all `p`                    |
| **assertIsCoprimeOne(primes)**                                    | `isCoprime(1, primes)` for `allGreaterThan(primes, 1)` (inductive helper) |
| **assertPrimeFactorDivides(n,primes)**                            | Found prime factor divides `n`                                         |
| **assertNoDivisorByFactorList(n,d,primes)**                       | Coprime + d has factor => `mod(n,d) != 0`                              |
| **assertCalculateGapsSize(sorted,modulus)**                       | `calculateGaps(sorted,modulus).size == sorted.size`                    |
| **assertPairwiseGapsSize(list)**                                  | `pairwiseGaps(list).size == list.size - 1`                             |
| **assertPairwiseGapsAllPositive(list)**                           | Strict ascending input gives positive adjacent gaps                    |
| **assertWrapGapPositive(sorted,modulus)**                         | Upper-bound + nonnegative head gives positive wrap gap                 |
| **assertCalculateGapsAllPositive(sorted,modulus)**                | Sorted bounded residues give positive calculated gaps                  |
| **assertSplitAtPreservesAllGreaterThan(list,index,value)**        | Delegation to ch3                                                      |
| **assertRotateAtPreservesAllGreaterThan(list,index,value)**       | Delegation to ch3                                                      |
| **assertRotateAtPreservesNonEmpty(list,index)**                   | Rotation preserves non-emptiness                                       |
| **assertInsertSortedAscending(x,list)**                           | Insert preserves ascending order                                       |
| **assertSortFilteredAscending(list)**                             | Sort preserves ascending order                                         |
| **assertAddOffsetNonNegative(list,offset)**                       | `addOffset` preserves non-negativity                                   |
| **assertAddOffsetAllLessThan(list,bound,offset)**                 | `addOffset` preserves `< bound + offset`                               |
| **assertExpandSingleRange(residues,mod,p,i)**                     | Expand range: non-negative, `< p*mod`                                  |
| **assertExpandResiduesRange(residues,mod,p)**                     | Wrapper for expand range                                               |
| **assertFilterListNonNegative(list,divisor)**                     | `filterList` preserves `>= 0`                                          |
| **assertFilterListAllLessThan(list,bound,divisor)**               | `filterList` preserves `< bound`                                       |
| **assertInsertSortedNonNegative(x,list)**                         | `insertSorted` preserves `>= 0`                                        |
| **assertSortFilteredNonNegative(list)**                           | `sortFiltered` preserves `>= 0`                                        |
| **assertInsertSortedAllLessThan(x,list,bound)**                   | `insertSorted` preserves `< bound`                                     |
| **assertSortFilteredAllLessThan(list,bound)**                     | `sortFiltered` preserves `< bound`                                     |
| **assertValueNeverDecreases(a,b)**                                | `a*b >= a && a*b >= b` for positive `a,b`                              |
| **assertSumPairwiseGaps(list)**                                   | `sum(pairwiseGaps(list)) == list.last - list.head`                     |
| **assertCalculateGapsSum(sorted,modulus)**                        | `sum(calculateGaps(sorted,modulus)) == modulus`                        |
| **assertProductEqualOrBiggerThanElements(list)**                  | `product(list) >= each element` for elements > 1                       |
| **assertHasPrimeFactorImpliesNotCoprime(d,primes)**               | Prime factor => not coprime                                            |
| **assertGenerateResiduesAllCoprime(i,modulus,primes)**            | Every value in `generateResidues` coprime                              |
| **assertResiduesAllCoprime(modulus,primes)**                      | Wrapper for above                                                      |
| **assertGenerateResiduesContainsCoprime(v,i,modulus,primes)**     | Completeness: every coprime `v` in range appears                       |
| **assertResiduesComplete(modulus,primes)**                        | `residues` contains every coprime in `[0,modulus)`                     |
| **assertResiduesCompleteRec(i,modulus,primes)**                   | Recursive helper                                                       |
| **assertResiduesNonEmpty(modulus,primes)**                        | `residues(modulus,primes).nonEmpty` for `modulus >= 2`, `allGreaterThan(primes,1)` |
| **assertNoDivisorInRangeHelper(n,primes,from,to)**                | Coprime => no divisor in range                                         |

## 6.5 SpecSieveSequence (`v1.chapter6.seq.sieve.SpecSieveSequence`)

85 lemmas (33 public, 52 private). Key public lemmas:

| Lemma                                                                        | Statement                                                             |
|------------------------------------------------------------------------------|-----------------------------------------------------------------------|
| **applyStrictlyIncreases(k)**                                                | `apply(k+1) > apply(k)`                                               |
| **assertApplyInjective(i,j)**                                                | `apply(i) == apply(j) => i == j`                                      |
| **assertApplyModIsCoprime(k)**                                               | `isCoprime(mod(apply(k), tailPrimorial), filterValues)`               |
| **assertGapPositive(k)**                                                     | `apply(k+1) - apply(k) > 0`                                           |
| **assertGapSum(p)**                                                          | `sumGap(0, p) == tailPrimorial`                                       |
| **assertApplyEqualsHeadPlusGapSum(pos)**                                     | `apply(pos) == head + sumGap(0, pos)`                                 |
| **assertGapListPositive(from,count)**                                        | `allGreaterThan(gapList(from, count), 0)`                             |
| **assertGapListSize(from,count)**                                            | `gapList(from, count).size == count`                                  |
| **assertGapListApplyEqualsGapAtPosition(from,count,r)**                      | `gapList(from,count)(r) == apply(from+r+1) - apply(from+r)`           |
| **assertSpecGapPeriodPositive(period)**                                      | `allGreaterThan(specGapPeriod(period).memCycle.values, 0)`            |
| **assertSpecGapCycleIntegralBase(period)**                                   | `CycleIntegral(head, gaps)(0) == apply(1)`                            |
| **assertMemCycleGapMatch(i,period)**                                         | `memCycle(i) == apply(i+1) - apply(i)`                                |
| **assertSpecGapCycleIntegralMatchesApply(period,k)**                         | `CycleIntegral(head, gaps)(k-1) == apply(k)` for `k > 0`              |
| **assertNextValueAcceptedByThis(k)**                                         | `mod(next(k), head) != 0`                                             |
| **assertSingletonFilterDecision(value,p)**                                   | One-prime `filterValues == List(p)` means `passesFilter(value) == mod(value,p) != 0` |
| **assertOldAcceptedHeadNonMultipleAcceptedByNext(v)**                        | Old accepted value at/after `next.head` and not divisible by old head is accepted by `next` |
| **assertOldAcceptedRejectedByNextIsHeadMultiple(v)**                         | Old accepted value at/after `next.head` but rejected by `next` is divisible by old head |
| **assertOldGeneratedValueBetweenNextValuesIsHeadMultiple(k,oldIndex)**       | Old generated values strictly between `next(k)` and `next(k + 1)` are current-head multiples |
| **assertNextAcceptsMatchesHeadFilterForAcceptedValue(v)**                    | Old accepted transition-window value is accepted by `next` iff it is not a head multiple |
| **assertAcceptedByNextWhenOldAcceptedAndNewHeadNonMultiple(nextSeq,value)**  | Private: old accepted + new-head non-multiple => accepted by next     |
| **assertNextAcceptedImpliesOldAcceptedAndNewHeadNonMultiple(nextSeq,value)** | Private: accepted by next => old accepted and new-head non-multiple   |
| **assertRejectedByNextWhenNewHeadMultiple(nextSeq,value,p)**                 | Private: new-head multiple is rejected by next                        |
| **assertApplyMonotonic(from,until)**                                         | `from <= until => apply(from) <= apply(until)`                        |
| **assertApplyStrictlyIncreasesBetween(from,until)**                          | `from < until => apply(from) < apply(until)`                          |
| **assertIndexOfAcceptedAtMost(value,bound)**                                 | Accepted value bounded by `apply(bound)` has generated index at most `bound` |
| **assertIndexOfAcceptedStrictlyIncreasesForAcceptedValues(lowerValue,upperValue)** | Accepted values preserve strict order through `indexOfAccepted` |
| **assertGeneratedPrefixCount(k)**                                            | Count of accepted integers in `[head, apply(k))` is `k`               |
| **countGeneratedHeadMultiplesPrefix(k)**                                     | Private: count generated values in `[0, k)` divisible by `head`       |
| **assertExpandedGeneratedHeadMultipleCount(period)**                         | Expanded generated prefix of length `period * head` has exactly `period` head-multiples |
| **countGeneratedHeadMultiplesRange(from,count)**                             | Private: count generated values in index range `[from, from+count)` divisible by `head` |
| **assertGeneratedHeadMultiplesRangeFront(from,count)**                       | Private: front-split for generated range counts                       |
| **assertGeneratedHeadMultiplesRangeAppend(from,left,right)**                 | Private: generated range count is additive over adjacent index ranges |
| **countGeneratedHeadMultiplesStrideFrom(offset,i,period)**                   | Private: count generated values `apply(offset + j*period)` divisible by `head` for `j` in `[i, head)` |
| **countGeneratedHeadMultiplesStrideUntil(offset,i,limit,period)**            | Private: bounded-height strided generated head-multiple count         |
| **assertGeneratedHeadMultiplesStrideUntilStep(offset,i,limit,period)**       | Private: increasing bounded stride height by one adds exactly one generated indicator |
| **assertGeneratedHeadMultiplesStrideFromMatchesUntil(offset,i,period)**      | Private: fixed-head stride equals bounded stride at `limit == head`   |
| **assertGeneratedHeadMultiplesStrideMatchesZeroOffsets(offset,i,period)**    | Private: strided generated count equals `SieveUtils.countZeroOffsets(apply(offset), M, head, i)` |
| **assertGeneratedHeadMultiplesStrideOne(offset,period)**                     | Private: if `mod(M, head) != 0`, one strided column removes exactly one generated value |
| **countGeneratedHeadMultiplesByStrideOffsets(offset,period)**                | Private: column-major sum of strided head-multiple counts over offsets |
| **countGeneratedHeadMultiplesByStrideOffsetsUntil(offset,limit,period)**     | Private: bounded-height column-major generated head-multiple count    |
| **assertGeneratedHeadMultiplesByStrideOffsetsMatchesUntil(offset,period)**   | Private: fixed column-major count equals bounded column count at `limit == head` |
| **assertGeneratedHeadMultiplesByStrideOffsetsUntilStep(offset,limit,period)** | Private: increasing bounded column count height by one adds the corresponding row suffix |
| **assertGeneratedHeadMultiplesByStrideOffsetsUntilZero(offset,period)**      | Private: bounded column-major count at height zero is zero            |
| **assertGeneratedHeadMultiplesByStrideOffsetsCount(offset,period)**          | Private: if `mod(M, head) != 0`, column-major removed count from `offset` is `period - offset` |
| **assertGeneratedHeadMultiplesRangeMatchesStrideOffsetsUntil(limit,period)** | Private: bounded row-major/column-major transpose by induction on height |
| **assertGeneratedHeadMultiplesRangeMatchesStrideOffsets(period)**            | Private: row-major range count equals column-major count for the expanded window |
| **assertGeneratedHeadMultiplesPrefixExpandedCount(period)**                  | Private: generated prefix of length `period * head` contains exactly `period` head-multiples |
| **assertGeneratedHeadMultiplesPrefixMatchesRange(k)**                        | Private: prefix counter equals range counter from index `0`           |
| **countNoAcceptedHeadMultiplesBetween(from,until)**                          | Private: no accepted values in an interval means zero head-multiple removals |
| **assertCountAcceptedHeadMultiplesBetweenAppend(from,middle,until)**         | Private: head-multiple removed-count is additive over adjacent intervals |
| **assertCountAcceptedHeadNonMultiplesBetweenAppend(from,middle,until)**      | Private: accepted non-head-multiple count is additive over adjacent intervals |
| **assertGeneratedHeadMultiplePrefixCount(k)**                                | Removed-count in `[head, apply(k))` equals the generated-prefix head-multiple count |
| **assertExpandedOldAcceptedCount(period)**                                   | Old accepted count in `[head, head + head*M)` is `period * head`      |
| **assertExpandedHeadMultipleCountFromGeneratedCount(period)**                | If the generated prefix removes `period` head-multiples, interval removed-count is `period` |
| **assertSameHeadExtendedFilterCountFromRemovedCount(period)**                | If removed head-multiple count is `period`, same-head survivor count is `period * (head - 1)` |
| **assertSameHeadExtendedFilterCount(period)**                                | Final same-head expanded filter size: survivor count is `period * (head - 1)` when `mod(M, head) != 0` |
| **assertSameHeadShiftedWindowCount(period)**                                 | Shifted scan interval `(head, head + head*M]` has the same survivor count `period * (head - 1)` |
| **assertNoAcceptedValueBetweenGeneratedValues(k,value)**                     | No accepted value lies strictly between consecutive generated values  |
| **assertFilterPreservesNextGap(nextSeq,k)**                                  | Gap copy when old value accepted by next                              |
| **assertConsecutiveAcceptedByNextPreservesGap(nextSeq,k)**                   | Consecutive old values accepted => gap copied                         |
| **nextAcceptedOldIndex(nextSeq,k,period)**                                   | Next emitted `nextSeq` value as an old-stream index                   |
| **assertSkippedBeforeNextAcceptedOldIndexIsMultiple(nextSeq,k,idx,period)**  | Skipped old indices before next accepted index are new-head multiples |
| **assertMergeGapEqualsOldGapSum(nextSeq,k,period)**                          | Private: skipped successor merge equals old gap telescope             |
| **assertMergedGapPrefixMatchesNext(nextSeq,k,seqIdx,remaining,period)**      | `mergedGapPrefix(...)(seqIdx) == nextSeq.gapList(...)(seqIdx)`        |
| **assertApplyOneEqualsNextPrime()**                                          | `apply(1) == nextPrime.value` when `nextPrime < head*head`            |
| **assertMergeLandsOnFirstSurvivor(nextSeq,k,period)**                        | Merged gap lands on first survivor position                           |

## 6.5.1 SpecSieveSeqTwoGapProperties (`v1.chapter6.sieve.seq.spec.properties.SpecSieveSeqTwoGapProperties`)

| Lemma                                                 | Statement                                                                                     |
|-------------------------------------------------------|-----------------------------------------------------------------------------------------------|
| **assertForbiddenLiftOffsetsDistinct(seq,k)**         | For a real sieve-sequence 2-gap and incoming head `p > 2`, its two unique forbidden lift offsets in `[0,p)` are distinct |
| **assertRightForbiddenLiftOffsetHasFixedSeparation(seq,k)** | For a real sieve-sequence 2-gap, the endpoint forbidden lift offsets differ by the fixed inverse-step offset with stepped residue `2` |
| **assertExactlyTwoDestroyedCopies(seq,k)**            | Exactly two indices in the complete `[0,p)` lift block lose at least one endpoint             |
| **assertExactlyHeadMinusTwoCopiesSurvive(seq,k)**     | The complement of the destroyed-copy set contains exactly `p - 2` lift indices               |
| **countDestroyedTwoGapCopies(left,step,p,i)**          | Counts remaining lift indices in `[i,p)` where at least one copied 2-gap endpoint is divisible by `p` |
| **assertDestroyedCountEqualsEndpointCounts(...)**     | For distinct endpoint witnesses, the destroyed-copy union count equals the sum of the two endpoint zero counts |

## 6.6 SpecDerivedSieveSequence (`v1.chapter6.seq.sieve.SpecDerivedSieveSequence`)

90 lemmas (86 public, 2 private), plus 6 public predicates and 1 public survivor-gap prefix producer. Key
public lemmas:

> **Design note:** Several lemmas in this section overlap with lower-level
> repeated-cycle, survivor, and spec/cycle equivalence facts. Treat duplicate
> proof surfaces as an anti-pattern unless a caller consumes the exact statement
> as part of the core proof spine. Prefer one canonical lemma per property; any
> parallel lemma should document why the existing canonical surface cannot be
> used directly.

| Lemma                                                                             | Statement                                                                     |
|-----------------------------------------------------------------------------------|-------------------------------------------------------------------------------|
| **assertApplyMatches(k)**                                                         | `cycle(k) == spec(k)` for small `k`                                           |
| **assertNextHeadMatches()**                                                       | `cycle(1) == spec.next.head.value`                                            |
| **assertPrimesMatch()**                                                           | `primesMatch` for all cached prime + head equivalences                        |
| **assertCycleHeadMatchesSpecHead()**                                              | `cycle.head == spec.head.value`                                               |
| **assertCyclePrimesTailEqualsSpecFilterValues()**                                 | `cycle.primesTailValues == spec.filterValues`                                 |
| **assertCycleModulusEqualsSpecFilterModulus()**                                   | `cycle.modulus == spec.tailPrimorial`                                         |
| **assertNextPeriodMatchesExpandedFilterCount()**                                  | `nextPeriod() == period * (spec.head.value - 1)` after consuming expanded head-multiple count |
| **assertNextPeriodMatchesShiftedWindowCount()**                                   | `nextPeriod() == period * (spec.head.value - 1)` after consuming shifted first-window count |
| **assertNextPipelineGapsIsNextRotatedGaps()**                                     | `nextPipelineGaps(cycle) == nextRotatedGaps(cycle)`                           |
| **assertCycleGapCycleEqualsSpecGapCycle()**                                       | `cycle.gapCycle == spec.specGapCycle(period)`                                 |
| **assertCycleSpecNextFilterDecisionMatches(k)**                                   | `cycle(k)` and `spec(k)` have the same next-filter decision                   |
| **assertCycleApplyLowersToIntegral(k)**                                           | `cycle(k) == cycle.integral(k - 1)` for `k > 0`                               |
| **assertNewHeadCoprimeToAllPrimes()**                                             | `isCoprime(cycle(1), allPrimeValues)`                                         |
| **assertHeadPlusFilterModulusNotFrontMultiple()**                                 | `mod(spec.head.value + spec.tailPrimorial, spec.next.filterValues.head) != 0` |
| **assertCycleValueCoprimeToTail(k)**                                              | `isCoprime(cycle(k), tailPrimes)`                                             |
| **assertCycleSurvivorValuesStartAtSpecNextHead(count)**                           | cycle survivor scan splits at `spec.next.head.value`                          |
| **assertCycleSurvivorHeadMatchesSpecNext0(count)**                                | initial cycle survivor scan head equals `spec.next(0)`                        |
| **assertCycleIntegralSkippedRangeAllMultiples(currentOldIndex,fromPos,untilPos)** | spec skipped old indices become cycle-integral all-multiple prefix            |
| **assertCycleSurvivorValuesSplitAtNextAccepted(currentOldIndex,count)**           | cycle survivor scan peels the next `spec.next` old-stream survivor            |
| **assertCycleNextAcceptedSurvivorMatchesSpecNext(currentOldIndex)**               | peeled cycle survivor equals the next value in `spec.next`                    |
| **assertCycleSurvivorTailHeadMatchesSpecNext(currentOldIndex,count)**             | remaining cycle survivor scan head equals the next `spec.next` value          |

> **DEFERRED (2026-07-03 recovery):** The 12 lemmas below were removed from the
> code in commit `bd444a35` because they are coupled to a half-finished
> contract-shape migration that left HEAD red. They are preserved in commits
> `cb49ccf2`/`d97bffcb` and tag `pre-recovery-snapshot`, and will be re-activated
> once the migration is redone correctly (callee + callers + these lemmas
> together). See the "Recovery Log" in `tickets/active/independent-next-cycle.md`.
> `assertHeadPlusFilterModulusNotFrontMultiple` (the migration-independent leaf)
> has already been re-activated in commit `49c79b58`.

| ~~assertCycleSurvivorWindowHeadMatchesSpecNext~~ | DEFERRED — pending migration redo (in `pre-recovery-snapshot`) |
| ~~survivorWindowCovers~~                              | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertCycleSurvivorWindowAtMatchesSpecNext~~        | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~initialSurvivorWindowCovers~~                       | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertCycleSurvivorAtMatchesSpecNext~~              | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertInitialSurvivorGapMatchesSpecNextGap~~        | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertInitialSurvivorGapsFromValuesAtMatchesSpecNextGap~~ | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertInitialSurvivorGapListAtMatchesSpecNextGapList~~ | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~initialSurvivorGapListCovers~~                      | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~initialSurvivorGapList~~                            | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertInitialSurvivorGapListMatchesNextGapList~~    | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| ~~assertInitialSurvivorGapListMatchesSpecNextGapList~~ | DEFERRED — pending migration redo (in
`pre-recovery-snapshot`) |
| **assertFullEquivalence(nextPeriod,k)**                | `cycle(k) == spec(k) && cycle(1) == spec.next.head.value`   |
| **assertNextGapListMatchesSpecNext(from,count)**       | `nextGapList(from,count) == spec.next.gapList(from,count)`  |
| **assertNextCycleMatchesSpecNext(nextPeriod)**         | Next canonical cycle fully matches spec.next |
| **assertModulusPositive()**                            | `cycle.modulus > 0`                                         |
| **assertPrimesTailValuesPositive()**                   | `allGreaterThan(primesTailValues, 0)`                       |
| **assertNextPipelineGapsPositiveFromSpec(nextPeriod)** | `allGreaterThan(nextPipelineGaps, 0)` from spec equivalence |
| **assertRepeatedGapListIndexMatches(times,index)**     | `repeatedGapList(times)(index) == gapList(mod(index,size))` |
| **assertRepeatedCycleApplyMatches(times,k)**           | `repeatedCycle(times)(k) == cycle(k)`                       |
| **assertRepeatedCycleIntegralMatches(times,pos)**      | `repeatedCI(pos) == originalCI(pos)` for small pos |
| **assertRepeatedCycleMatchesSpecPrefix(times,count)**  | `repeatedCycle(times)(i) == spec(i)` for all `i` in `[0,count)` |
| **assertRepeatedCycleMatchesSpecFirstExpandedPeriod()** | `repeatedCycle(head)` matches `spec` across the first `period * head` values |
| **assertRepeatedIntegralMatchesShiftedSpec(index)** | `repeatedCycle(head).integral(index) == spec(index + 1)` |
| **assertRepeatedCycleNextAcceptsMatchesHeadFilterFirstExpandedPeriod(count)** | On the first expanded integral window, `spec.next.accepts(v)` iff `mod(v, head) != 0` |
| **assertRepeatedCycleNextAcceptsMatchesHeadFilterFullFirstExpandedPeriod()** | Full-window wrapper for the repeated-cycle/spec-next filter bridge |
| **assertRepeatedFirstWindowStartsAtSpecNextHead()** | Repeated first integral scan starts at `spec.next(0)` and survives the head filter |
| **assertRepeatedFirstWindowSurvivorsHeadMatchesSpecNext()** | First survivor of the repeated first-window filter equals `spec.next(0)` |
| **assertRepeatedExtendedWindowSurvivorsHeadMatchesSpecNext()** | First survivor of the extended gap-reconstruction window equals `spec.next(0)` |
| **assertRepeatedFirstWindowFilteredCIMatchesSurvivors(newCI,position)** | A CI built from repeated first-window survivor gaps reconstructs survivor values |
| **assertRepeatedExtendedWindowFilteredCIMatchesSurvivors(newCI,position)** | A CI built from extended-window survivor gaps reconstructs survivor values |
| **assertRepeatedExtendedWindowGapMatchesSpecNextGapAt(index)** | If adjacent extended survivors match `spec.next`, their generated gap matches `spec.next` gap |
| **assertRepeatedExtendedWindowNextValueFromGapAt(index)** | If survivor `index` and gap `index` match `spec.next`, survivor `index + 1` matches |
| **repeatedExtendedWindowGapsMatchSpecNextPrefix(count)** | Predicate: extended survivor gaps match `spec.next` gaps for the prefix ending before `count` |
| **assertRepeatedExtendedWindowValuesMatchSpecNextFromGapPrefix(count)** | Matching gap prefix implies extended survivor value `count` matches `spec.next(count)` |
| **assertRepeatedExtendedWindowFilteredCIMatchesSpecNextFromGapPrefix(newCI,position)** | CI rebuilt from extended survivors matches `spec.next(position + 1)` under matching gap prefix |
| **assertSpecNextValueAppearsInRepeatedExtendedWindowSurvivors(k)** | If `spec.next(k)` old index is in the scan, then that value appears in extended survivors |
| **assertSpecNextValueAppearsInRepeatedExtendedWindowSurvivorsFromValueBound(k)** | If `spec.next(k)` is bounded by the extended scan endpoint, then it appears in extended survivors |
| **assertRepeatedIntegralSkippedRangeBetweenSpecNextValuesAllMultiples(k,fromPos,untilPos)** | Repeated integral positions skipped between consecutive `spec.next` values are current-head multiples |
| **assertRepeatedExtendedWindowTailHeadMatchesSpecNextSuccessor(k)** | The filtered repeated-integral tail after `spec.next(k)` starts at `spec.next(k + 1)` |
| **assertRepeatedExtendedWindowTailHeadMatchesSpecNextSuccessorFromValueBound(k)** | Value bound by the extended endpoint gives the filtered repeated-integral tail head |
| **assertSpecHeadRejectedByHeadFilter()**             | Proves the raw lower head is rejected by the current head filter |
| **assertRepeatedCycleFullFirstExpandedEndpointRejected()** | Proves the final value of the first expanded scan window is a rejected head multiple |
| **assertSpecNextIsKthSurvivor(nextPeriod,k)**          | `spec.next(k) == cycle(indexOfAccepted(spec.next(k)))`      |
| **assertNextHeadLessThanNewModulus()**                 | `cycle(1) < head * modulus` for `head >= 3, modulus >= 2`   |
| **assertNextHeadLessThanHeadSquared()**                |
`cycle(1) < head^2`                                          |

## 6.6.1 SpecDerivedExtendedWindowProperties (`v1.chapter6.seq.sieve.properties.SpecDerivedExtendedWindowProperties`)

Context-specific lemmas for the repeated extended-window survivor scan.

| Lemma | Statement |
|-------|-----------|
| **assertSpecNextHeadOldIndexIsOne(derived)** | `derived.spec.indexOfAccepted(derived.spec.next(0)) == 1` |
| **assertRepeatedExtendedWindowSurvivorsSplitAtSpecNextHead(derived)** | Extended survivor list splits as `spec.next(0) :: firstTail` |
| **assertRepeatedExtendedWindowSurvivorsTailIsFirstTail(derived)** | Extended survivor tail equals the first tail scan |
| **assertRepeatedExtendedWindowTailSplitsAtSpecNextSuccessorFromValueBound(derived,k)** | Bounded filtered tail scan splits as `spec.next(k + 1) :: nextTail` |
| **assertTailValueFollowsConsSplit(tailSurvivors,nextValue,afterNext,index)** | If `tailSurvivors == nextValue :: afterNext`, then `tailSurvivors(index + 1) == afterNext(index)` |
| **assertRepeatedExtendedWindowTailValueFollowsSplitFromValueBound(derived,k,index)** | In-range filtered tail values follow the peeled successor split |
| **assertRepeatedExtendedWindowSurvivorOneMatchesSpecNextFromValueBound(derived)** | Under the extended endpoint bound, extended survivor index `1` equals `spec.next(1)` |
| **assertRepeatedExtendedWindowFirstGapMatchesSpecNextFromValueBound(derived)** | Under the extended endpoint bound, extended survivor gap index `0` equals the first `spec.next` gap |
| **assertRepeatedExtendedWindowFirstGapPrefixFromValueBound(derived)** | Under the extended endpoint bound, the recursive gap-prefix predicate holds for `count == 1` |
| **assertRepeatedExtendedWindowValueOneFromGapPrefixFromValueBound(derived)** | Under the extended endpoint bound, the existing gap-prefix-to-value lemma recovers `extendedSurvivors(1) == spec.next(1)` |

## 6.6.2 SpecDerivedRebuiltCycleProperties (`v1.chapter6.seq.sieve.properties.SpecDerivedRebuiltCycleProperties`)

Context-specific lemmas for rebuilding a cycle from the extended-window survivor gaps.

| Lemma | Statement |
|-------|-----------|
| **assertRepeatedExtendedWindowFilteredCIPositionZeroMatchesSpecNextFromValueBound(derived,newCI)** | Under the endpoint bound and rebuilt-CI contract, the rebuilt integral at position `0` equals `spec.next(1)` |
| **assertRepeatedExtendedWindowGapCycleIntegralPositionZeroMatchesSpecNextFromValueBound(derived,newGapCycle)** | A supplied gap cycle whose values are the extended survivor gaps has integral position `0` equal to `spec.next(1)` |
| **assertRepeatedExtendedWindowCyclePositionOneMatchesSpecNextFromValueBound(derived,newGapCycle)** | A next cycle built from supplied extended survivor gaps satisfies `nextCycle(1) == spec.next(1)` |

## 6.7 SpecCycleSieveEquivalence (`v1.chapter6.seq.sieve.SpecCycleSieveEquivalence`)

39 lemmas (24 public, 15 private). Key public lemmas:

| Lemma                                                                      | Statement                                                                                         |
|----------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------|
| **assertHeadsMatchFromPrimeValues(spec,cycle)**                            | `cycle.head == spec.head.value`                                                                   |
| **assertApplyZeroMatchesFromPrimeValues(spec,cycle)**                      | `cycle(0) == spec(0)`                                                                             |
| **assertSpecCycleApplyMatchesFromSameHeadAndGaps(spec,cycle,period,pos)**  | `cycle(pos) == spec(pos)` for all `pos` given same head/gaps                                      |
| **assertCycleApplyMatchesFromSameHeadAndGaps(cycle1,cycle2,pos)**          | Two cycles with same head+gaps produce identical sequences                                        |
| **assertCurrentApplyOneEqualsSpecNextHead(spec,cycle,period)**             | `cycle(1) == spec.next.head.value`                                                                |
| **assertNextAcceptsMatchesCyclePrimesCoprime(spec,cycle,value)**           | `spec.next.accepts(value) == isCoprime(value, cycle.primes)`                                      |
| **assertWalkGapsAllPositive(cycle)**                                       | `allGreaterThan(walkGaps(cycle), 0)`                                                              |
| **assertFilterValuesMatchTailPrimes(spec,cycle)**                          | `cycle.tailPrimesValues == spec.filterValues`                                                     |
| **assertSpecAcceptsMatchesCycleTailCoprime(spec,cycle,value)**             | `spec.accepts(value) == isCoprime(value, tailPrimesValues)`                                       |
| **assertResiduesContainCoprimeBelowModulus(modulus,filters,residue)**      | Completeness: all coprime residues in `[0, modulus)` in list                                      |
| **assertGenerateResiduesContainOnlyCoprime(modulus,filters,residue,from)** | Soundness: all generated residues are coprime                                                     |
| **assertResiduesAreCoprimeBelowModulus(modulus,filters,residue)**          | Wrapper: all residues are coprime                                                                 |
| **assertFilterListContainsIf(list,value,divisor)**                         | Private: input value with nonzero mod survives `filterList`                                       |
| **assertFilterListContainsOnlyIf(list,value,divisor)**                     | Private: `filterList` output came from input and has nonzero mod                                  |
| **assertExpandedResiduesRepresentPeriod(seq,value)**                       | Every coprime value in `[0, head*modulus)` in expanded residues                                   |
| **assertNextFilteredContainsCoprime(seq,value)**                           | `nextFiltered(seq).contains(value)` for any coprime `value`                                       |
| **assertNextSortedContainsCoprime(seq,value)**                             | `nextSorted(seq).contains(value)` for any coprime `value`                                         |
| **assertNextSortedOnlyContainsFiltered(seq,value)**                        | `nextSorted(seq).contains(value) => nextFiltered(seq).contains(value)`                            |
| **assertModPreservesCoprimeForPrime(v,modulus,p)**                         | If `mod(v,p)!=0` and `mod(modulus,p)==0` then `mod(mod(v,modulus),p)!=0` (made public 2026-07-05) |
| **assertModPreservesCoprimeRec(v,modulus,prefixProd,remaining)**           | Per-list recursive variant: `mod(v,modulus)` coprime to all `remaining`                           |
| **assertModPreservesCoprime(v,modulus,primes)**                            | `mod(v,modulus)` coprime to `primes` whenever `v` is and `modulus == product(primes)`             |

## 6.8 CycleUtils (`v1.chapter6.seq.sieve.CycleUtils`)

| Lemma                            | Statement                            |
|----------------------------------|--------------------------------------|
| **assertAllLessThanTransitive**  | `allLessThan` is transitive          |
| **assertAllLessThanAppend**      | `allLessThan(A++B, bound)` from both |
| **assertCheckNonNegativeAppend** | Non-negative preserved by ++         |

## 6.9 SpecDerivedBySurvivors (`v1.chapter6.seq.sieve.SpecDerivedBySurvivors`)

7 verified lemmas (A = B = C next-stage proof spine). Wraps `SpecDerivedSieveSequence`.

> **Design note:** This wrapper should compose already canonical facts, not
> create a second proof universe. If a lemma here duplicates a statement already
> available from `SpecDerivedSieveSequence`, `SpecCycleSieveEquivalence`, or the
> pipeline objects, it should remain only when it is the exact load-bearing form
> required by the next-stage proof spine.

| Lemma                                               | Statement                                                                                                                       |
|-----------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------|
| `assertSpecNextFilterEqCyclePrimes()`               | `spec.next.filterValues == cyclePrimes`                                                                                         |
| `assertNextHeadResidueIsSpecNextHead()`             | `mod(cycle(1), head*modulus) == spec.next.head.value` — rotation anchor                                                         |
| `assertHeadModulusEqualsSpecNextFilterModulus()`    | `head*modulus == spec.next.tailPrimorial` — load-bearing identity                                                               |
| `assertCanonicalCycleNextMatchSpecNext(nextPeriod)` | Merged lemma: canonical gaps = `spec.next.gapList` + rotation + modulus + same-head + same-gaps (cycle from canonical GapCycle) |
| `assertSpecCanonicalCycleNextMatch(nextPeriod)`     | Composes above — Spec = Canonical = Cycle for next stage                                                                        |
| `assertCycleNextApplyEqualsSpecNext(nextPeriod, k)` | **`cNext.apply(k) == spec.next(k)` for any k** — next-stage apply equality, returns the equality explicitly                     |
| `assertRepeatedCycleProof(nextPeriod)`              | Side proof using `repeatedCycle` + `assertRepeatedCycleApplyMatches` + `assertSurvivorGapEqualsSpecNextGap`                     |

**A = B = C — fully verified for current and next stages.**

Previously contained 20 expansion bridge + survivor chain lemmas. All removed in 2026-07-05 cleanup —
they were not called from the spine proof.

---

### §6.6 SpecDerivedSieveSequence — 14 methods (trimmed from 62)

| Lemma                                                      | Statement                                                       |
|------------------------------------------------------------|-----------------------------------------------------------------|
| `assertApplyMatches(k)`                                    | **`cycle(k) == spec(k)` for any k** — current-stage equivalence |
| `assertNextHeadMatches()`                                  | `cycle(1) == spec.next.head.value`                              |
| `assertPrimesMatch()`                                      | Prime list structural equality                                  |
| `primorialMatchesProduct(...)`                             | Primorial-to-product bridge                                     |
| `assertCycleModulusEqualsSpecFilterModulus()`              | `cycle.modulus == spec.tailPrimorial`                           |
| `assertNextHeadLessThanNewModulus()`                       | `cycle(1) < head*modulus` — rotation bound                      |
| `assertNextCycleGapsMatchSpecNext(nextPeriod)`             | Canonical next gaps = `spec.next.gapList`                       |
| `assertNextGapCycleValuesEqualSpecNextGapList(nextPeriod)` | Gap cycle values = gapList                                      |
| `assertSurvivorGapEqualsSpecNextGap(nextPeriod, k)`        | Survivor gap = spec.next gap per index                          |
| `repeatedCycle(times)`                                     | Build repeated gap cycle (ch3 ListRepeatProperties)             |
| `assertRepeatedCycleIntegralMatches(times, pos)`           | Repeated integral = original integral                           |
| `assertRepeatedCycleApplyMatches(times, k)`                | `repeatedCycle(times).apply(k) == cycle.apply(k)`               |
| `assertRepeatedCycleGapMatches(times, pos)`                | Repeated gap = original gap (orphaned)                          |
| `assertRepeatedGapListIndexMatches(times, idx)`            | Index equality for repeated lists (orphaned)                    |

## 6.10 SpecDerivedEquivalence (`v1.chapter6.seq.sieve.SpecDerivedEquivalence`)

4 lemmas (bridge between `SpecDerivedSieveSequence` and `SpecDerivedBySurvivors`).

| Lemma                               | Statement                                                                           |
|-------------------------------------|-------------------------------------------------------------------------------------|
| **assertHeadMatches()**             | `cycle.head == cycle.head` and `cycle.modulus == cycle.modulus` across both classes |
| **assertApplyMatches(k)**           | `cycle(k) == cycle(k)` across both classes                                          |
| **assertGapCycleMatches()**         | `gapCycle.memCycle.values` match across both classes                                |
| **assertNextHeadNewModulusMatch()** | `assertNextHeadLessThanNewModulus()` agrees across both classes                     |

## Lean Mathematical Properties

The separate [Lean project](lean/README.md) checks mathematical properties;
these declarations are not Stainless `.holds` methods or Scala refinement proofs.

| Declaration | Module | Statement |
|---|---|---|
| `PrimeNumbers.rotation_preserves_cyclic_gap_counts` | [RotationInvariance.lean](lean/PrimeNumbers/RotationInvariance.lean) | Left rotation preserves the count of each value for every integer list and natural offset, including duplicate entries and empty lists. |
| `PrimeNumbers.filter_greater_than_two_cannot_strike_both_two_gap_endpoints` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Any natural filter greater than two cannot divide both endpoints at distance two; a prerequisite for distinct copy-filter phases, not the full frequency law. |
| `PrimeNumbers.copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | For a period coprime to the filter, an endpoint copy is divisible by the filter exactly when its index equals negative endpoint times inverse period in ZMod. |
| `PrimeNumbers.two_gap_endpoint_strike_phases_are_distinct` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | A coprime period and a filter greater than two give distinct left/right endpoint strike phases. |
| `PrimeNumbers.exactly_two_copy_index_residues_are_struck` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Exactly two classes in the complete ZMod universe strike either endpoint, for a coprime period and filter greater than two. |
| `PrimeNumbers.surviving_copy_index_residue_count_is_filter_minus_two` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | The complementary classes striking neither endpoint number filter minus two. |
| `PrimeNumbers.complete_copy_run_and_residue_class_counts_agree` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Any residue predicate has equal counts over all residue classes and every translated natural-index interval of length filter. |
| `PrimeNumbers.exactly_two_copies_are_struck_in_every_complete_run` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Exactly two actual copies are struck in every translated natural-index run of length filter. |
| `PrimeNumbers.surviving_copy_count_in_every_complete_run_is_filter_minus_two` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Every translated complete run has filter minus two copies with neither endpoint struck. |
| `PrimeNumbers.finite_copy_run_is_covered_by_rounded_up_complete_blocks` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | Every finite natural-index run is contained in ceiling(length/filter) consecutive complete blocks, including the empty run. |
| `PrimeNumbers.struck_copy_count_in_finite_run_is_at_most_twice_rounded_up_length` | [TwoGapCopyFilters.lean](lean/PrimeNumbers/TwoGapCopyFilters.lean) | A coprime filter greater than two strikes at most twice ceiling(length/filter) copies in every finite natural-index run. |
| `PrimeNumbers.positive_even_gap_different_from_two_is_at_least_four` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | A positive even natural gap other than 2 is at least 4. |
| `PrimeNumbers.gap_in_rotated_repeated_cycle_occurs_in_original_cycle` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | Every entry of a rotated repeated cycle occurs in the old cycle. |
| `PrimeNumbers.sum_of_nonempty_gap_block_is_at_least_gap_lower_bound` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | A nonempty natural-valued block sum is at least the common entry lower bound. |
| `PrimeNumbers.copy_or_merge_step_preserves_gap_lower_bound` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | A structural copy/merge step preserves the old lower gap bound. |
| `PrimeNumbers.copy_or_merge_chain_preserves_gap_lower_bound` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | Any finite chain of structural copy/merge steps preserves the bound. |
| `PrimeNumbers.copy_or_merge_chain_preserves_absence_of_two_gaps` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | Positive even initial gaps without 2 remain without 2 after any `CopyOrMergeChain`. |
| `PrimeNumbers.distinct_source_length_is_at_most_target_length_of_injective_mapping` | [FiniteCounting.lean](lean/PrimeNumbers/FiniteCounting.lean) | A source-restricted injection into a target list bounds the length of a duplicate-free source. |
| `PrimeNumbers.two_gaps_surviving_filters_two_and_three_cannot_overlap` | [TwoGapIsolation.lean](lean/PrimeNumbers/TwoGapIsolation.lean) | Endpoints at offsets 0, 2, 4 cannot all survive filters 2 and 3. |
| `PrimeNumbers.surviving_two_gaps_with_shared_endpoint_have_equal_starts` | [TwoGapIsolation.lean](lean/PrimeNumbers/TwoGapIsolation.lean) | Eligible two-gaps sharing an endpoint have the same start. |
| `PrimeNumbers.surviving_two_gap_starts_are_at_least_six_apart` | [TwoGapIsolation.lean](lean/PrimeNumbers/TwoGapIsolation.lean) | Distinct ordered eligible starts are separated by at least 6. |
| `PrimeNumbers.destroyed_two_gap_count_is_at_most_removed_value_count` | [TwoGapIsolation.lean](lean/PrimeNumbers/TwoGapIsolation.lean) | Distinct eligible destroyed starts, each with a removed endpoint, number at most the removed-list length. |
| `PrimeNumbers.surviving_two_gap_start_has_remainder_five_modulo_six` | [TwoGapIsolation.lean](lean/PrimeNumbers/TwoGapIsolation.lean) | Every eligible two-gap start is 5 modulo 6. |
| `PrimeNumbers.prepending_gap_start_does_not_decrease_close_pair_count` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Prepending a start retains all existing qualifying linear adjacent pairs. |
| `PrimeNumbers.prepending_gap_start_adds_at_most_one_close_pair` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Prepending one start adds at most its single new adjacent pair. |
| `PrimeNumbers.removing_one_gap_start_loses_at_most_two_close_pairs` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Deleting one start at any prefix/suffix boundary loses at most two pairs. |
| `PrimeNumbers.ordered_subsequence_close_pair_loss_is_bounded_with_any_common_prefix` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Actual ordered subsequence deletion loses at most twice the removed-start count, with any common prefix. |
| `PrimeNumbers.increasing_distance_threshold_does_not_decrease_close_pair_count` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | A nondecreasing strict distance threshold preserves every formerly qualifying edge. |
| `PrimeNumbers.removing_starts_loses_at_most_two_close_pairs_per_removed_start` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Main additive bound for ordered subsequences and nondecreasing thresholds: old count <= new count + 2H. |
| `PrimeNumbers.retained_close_pair_count_is_at_least_original_count_minus_twice_removed_count` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Advertised Nat subtraction lower bound: new count >= old count - 2H. |
| `PrimeNumbers.filtering_gap_starts_loses_at_most_two_close_pairs_per_removed_start` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Actual List.filter specialization with exact old-length minus retained-length H. |
| `PrimeNumbers.removing_middle_start_attains_two_pair_loss_bound` | [ClosePairAttrition.lean](lean/PrimeNumbers/ClosePairAttrition.lean) | Filtering 11 out of [5,11,17] at thresholds 8 -> 12 realizes the sharp coefficient 2. |
| `PrimeNumbers.prepending_gap_start_does_not_decrease_maximum_matching_size` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Skipping a prepended start retains every matching on the old path. |
| `PrimeNumbers.every_qualifying_path_matching_is_bounded_by_computed_maximum` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Every valid positional matching has size at most the computed skip/take maximum. |
| `PrimeNumbers.computed_maximum_matching_size_has_a_qualifying_path_matching` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | A valid disjoint matching attains the computed maximum size. |
| `PrimeNumbers.prepending_gap_start_increases_maximum_matching_size_by_at_most_one` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Prepending one start increases the maximum by at most one. |
| `PrimeNumbers.removing_one_gap_start_loses_at_most_one_matching_pair` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Removing any internal start reduces the maximum matching size by at most one. |
| `PrimeNumbers.ordered_subsequence_maximum_matching_loss_is_bounded_with_any_common_prefix` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Actual ordered-subsequence deletion loses at most H matching pairs, with arbitrary common prefix. |
| `PrimeNumbers.qualifying_path_matching_survives_threshold_increase` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Every selected pair and its cardinality remain valid at a nondecreasing threshold. |
| `PrimeNumbers.increasing_distance_threshold_does_not_decrease_maximum_matching_size` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | An attained old maximum still qualifies, so the new maximum on the same path is at least as large. |
| `PrimeNumbers.removing_starts_loses_at_most_one_matching_pair_per_removed_start` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Main matching bound under ordered deletions and threshold increase: old maximum <= new maximum + H. |
| `PrimeNumbers.retained_maximum_matching_size_is_at_least_original_size_minus_removed_count` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Advertised Nat subtraction form: new maximum >= old maximum - H. |
| `PrimeNumbers.filtering_gap_starts_loses_at_most_one_matching_pair_per_removed_start` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Actual List.filter specialization of the coefficient-one maximum-matching bound. |
| `PrimeNumbers.removing_one_endpoint_attains_one_matching_pair_loss_bound` | [ClosePairMatchingAttrition.lean](lean/PrimeNumbers/ClosePairMatchingAttrition.lean) | Filtering 11 out of [5,11] at threshold 8 realizes the sharp coefficient 1. |

Model and counting declarations in the same namespace:

| Declaration | Meaning |
|---|---|
| `CopyOrMergeStep` | Positive cycle repetition, origin rotation, exact partition into nonempty contiguous blocks, and block-sum output. |
| `CopyOrMergeChain` | Zero or finitely many `CopyOrMergeStep` transitions. |
| `SurvivesFiltersTwoAndThree` | Natural-valued endpoint not divisible by 2 or 3; necessary eligibility at later stages. |
| `countCloseAdjacentPairs` | Number of strictly qualifying adjacent pairs on a linear natural-valued path, with no closing edge. |
| `QualifyingPathMatching` | Positional disjoint adjacent-pair witness, built by skipping one start or selecting and consuming two qualifying endpoints. |
| `maximumClosePairMatchingSize` | Skip/take maximum size, justified by checked universal upper bound and attaining witness. |

Checked with pinned Lean 4.19.0. Rotation depends on standard `propext` only;
absence/isolation arithmetic also uses `Quot.sound`, and finite injection/counting
also uses `Classical.choice`. General raw attrition uses `propext` and
`Quot.sound`; its concrete kernel-decide sharpness witness uses no axioms.
Matching universal upper bound/head nondecrease use `propext`; attainment and
general matching attrition use `propext` and `Quot.sound`. Matching threshold
witness transport and concrete sharpness are axiom-free.
No proof holes or custom mathematical axioms.
These model/eligibility results do not establish Lean realization of Scala or
prime-filter transitions. Duplicate removed values conservatively overcount
in the finite destruction bound; a duplicate-free list gives a set count.

| Declaration | Module | Statement |
|---|---|---|
| `PrimeNumbers.filtering_preserves_two_gap_with_surviving_endpoints` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Actual list filtering preserves a consecutive two-gap occurrence when both endpoints survive. |
| `PrimeNumbers.gap_block_with_sum_two_and_entries_at_least_two_is_singleton` | [AbsenceStability.lean](lean/PrimeNumbers/AbsenceStability.lean) | A block with every entry at least two and sum two is exactly [2]. |
| `PrimeNumbers.separated_values_between_two_gap_endpoints_are_empty` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Separation of at least two forbids intermediate source values between endpoints at distance two. |
| `PrimeNumbers.two_gap_endpoints_in_separated_source_are_adjacent` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | An ordered pair at distance two in a source separated by at least two is consecutive. |
| `PrimeNumbers.filtering_cannot_create_two_gap_in_separated_values` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | A two-gap after actual filtering already occurred adjacently in the separated source. |
| `PrimeNumbers.two_gap_occurs_after_filtering_iff_original_gap_and_endpoints_survive` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Exact linear filtering criterion under explicit source separation. |
| `PrimeNumbers.strictly_increasing_values_surviving_filter_two_are_separated` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Strictly increasing values not divisible by two are separated by at least two. |
| `PrimeNumbers.two_gap_occurs_after_divisibility_filter_iff_original_gap_and_neither_endpoint_is_divisible` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Actual divisibility filtering preserves a source two-gap exactly when neither endpoint is divisible, under source separation. |
| `PrimeNumbers.linearTwoGapStarts` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Collect starts of actual adjacent pairs at distance two in order, preserving repeated occurrences; empty/singleton inputs yield empty output, no cyclic closing pair. |
| `PrimeNumbers.linear_two_gap_starts_form_sublist_of_accepted_values` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Scanner output is an occurrence-preserving ordered sublist of accepted values. |
| `PrimeNumbers.linear_two_gap_starts_are_preserved_when_prepending_a_value` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Prepending a source value retains every existing scanned occurrence in order. |
| `PrimeNumbers.start_of_adjacent_two_gap_occurs_in_linear_two_gap_starts` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Every explicit adjacent two-gap occurrence is included by the scanner. |
| `PrimeNumbers.linear_two_gap_start_has_adjacent_source_occurrence` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Every scanned start has an explicit adjacent source occurrence. |
| `PrimeNumbers.linear_two_gap_start_membership_iff_adjacent_source_occurrence` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Exact scanner membership iff an adjacent source occurrence exists. |
| `PrimeNumbers.linear_two_gap_start_survives_divisibility_filter_iff` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Exact membership criterion for the actual filtered scanner population. |
| `PrimeNumbers.linear_two_gap_starts_after_divisibility_filter_equal_retained_original_starts` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Actual linear population-list equality, with strict ordering and uniqueness justified. |
| `PrimeNumbers.surviving_copied_two_gap_indices_in_complete_run_number_filter_minus_two` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Exactly filter minus two indices of one copied two-gap family remain actual filtered gap starts, assuming all source copies occur and source separation. |
| `PrimeNumbers.distinct_surviving_copied_two_gap_starts_in_complete_run_number_filter_minus_two` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | The surviving copied-start image has filter minus two distinct values, with positivity and injectivity derived. |
| `PrimeNumbers.translating_values_preserves_linear_two_gap_occurrence` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | Uniform natural translation preserves actual adjacent two-gap occurrences. |
| `PrimeNumbers.expandAcceptedValuesByPeriod` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Concrete range-ordered translated blocks flattened into an accepted-value expansion; zero copies yields empty, no closing edge is added. |
| `PrimeNumbers.internal_two_gap_copy_occurs_in_concrete_expansion` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Each internal source two-gap occurs contiguously in every in-range concrete translated copy. |
| `PrimeNumbers.expanding_strictly_increasing_values_below_period_preserves_strict_order` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Concrete ordered expansion preserves strict order from strictly increasing canonical values below the period. |
| `PrimeNumbers.expanding_values_surviving_filter_two_by_even_period_preserves_filter_two_eligibility` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Even-period copying preserves nondivisibility by two for every actual expanded value. |
| `PrimeNumbers.expanded_canonical_values_surviving_filter_two_are_separated` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Concrete expansion has two-unit separation from canonical source order/bounds/oddness and even period. |
| `PrimeNumbers.concrete_expansion_of_internal_two_gap_has_filter_minus_two_surviving_starts` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Exactly filter minus two distinct copied starts survive for one internal source two-gap in a concrete expansion, given strict canonical order, values below an even period, filter-two eligibility, and a coprime filter greater than two. Cyclic boundaries and global recurrence remain pending. |
| `PrimeNumbers.cyclicBoundaryCopyRightEndpointMatchesShiftedLeftEndpoint` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | For a cyclic boundary 2-gap crossing the source period, the next copy's first endpoint equals the current copy's last endpoint plus two. |
| `PrimeNumbers.rangeDecompositionAroundTwoConsecutiveCopies` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Splits `List.range numberOfCopies` around two consecutive copy indices and the remaining tail range. |
| `PrimeNumbers.twoConsecutiveCopyBlocksAreAdjacentInExpansion` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Two consecutive translated copy blocks appear adjacent as an infix of the concrete flattened expansion. |
| `PrimeNumbers.cyclicBoundaryTwoGapCopyOccursInConcreteExpansion` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | A source cyclic boundary 2-gap (last + 2 = first + oldPeriod) yields an actual adjacent two-gap occurrence across copy `k` and `k+1` in the concrete expansion. |
| `PrimeNumbers.everyCopiedBoundaryGapOccursInConcreteExpansion` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Every copy index in a complete filter run produces the cyclic-boundary copied two-gap occurrence in an expansion with one extra block. |
| `PrimeNumbers.concrete_expansion_of_cyclic_boundary_two_gap_has_filter_minus_two_surviving_starts` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Premise-based cyclic-boundary survivor/count discharge: if every copied boundary gap occurs in the augmented expansion, exactly filter minus two distinct copied starts survive. |
| `PrimeNumbers.concrete_expansion_of_cyclic_boundary_two_gap_has_filter_minus_two_surviving_starts_from_source_boundary` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Composed cyclic-boundary discharge from explicit source boundary-gap and canonical separation/premises, using the augmented expansion (`nextFilter + 1` blocks). |
| `PrimeNumbers.cyclic_two_gap_copy_occurs_in_concrete_expansion` | [CopyGapSurvival.lean](lean/PrimeNumbers/CopyGapSurvival.lean) | Unified occurrence for one old cyclic 2-gap: an internal `linearTwoGapStarts` start or the wrapping last-to-first-plus-period start occurs in every in-range copied block of the concrete expansion. |
| `PrimeNumbers.odd_endpoint_residue_count_in_one_period` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | In one complete period of any modulus greater than two, exactly `period - 2` residues keep both a residue and its distance-two successor indivisible by the period. |
| `PrimeNumbers.odd_prime_two_gap_start_residue_count` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For an odd prime, exactly `prime - 2` unit residues keep their distance-two shift a unit in `ZMod prime`. |
| `PrimeNumbers.two_two_gap_start_residue_count` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | The factor-two case contributes exactly one unit-pair residue class. |
| `PrimeNumbers.two_gap_start_residue_count_multiplies` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For coprime periods, the unit-pair residue count over `ZMod (m * n)` is the product of the counts over `ZMod m` and `ZMod n` via the CRT ring equivalence. |
| `PrimeNumbers.countTwoGapStartsCoprimeToPeriod` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Canonical natural residues in one period with both distance-two endpoints coprime to the period; total also at period zero. Actual cyclic gap interpretation is a separate obligation. |
| `PrimeNumbers.coprime_two_gap_start_count_equals_unit_pair_residue_count` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For every nonzero period, natural endpoint-coprimality counting equals the unit-pair residue count, via canonical natural representatives. |
| `PrimeNumbers.count_two_gap_starts_multiplies_for_coprime_periods` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Canonical endpoint-coprimality counts multiply across two nonzero coprime periods, by the checked CRT count and natural/residue bridge. |
| `PrimeNumbers.count_two_gap_starts_multiplies_over_pairwise_coprime_factors` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Counts multiply over any finite list of nonzero pairwise coprime factors, including the empty list with period one and count one. |
| `PrimeNumbers.count_two_gap_starts_for_prime` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | A prime factor contributes one canonical endpoint-coprimality class at two and prime-minus-two classes otherwise. |
| `PrimeNumbers.count_two_gap_starts_for_prime_factors` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For any finite set of primes, the canonical endpoint-coprimality count of their product is the product of the explicit factor-two/odd-prime counts; distinctness and pairwise coprimality are derived. |
| `PrimeNumbers.count_two_gap_starts_equals_product_over_odd_prime_factors` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | The canonical count equals the product of prime-minus-two over installed primes greater than two; factor two contributes one, including empty odd-prime products. |
| `PrimeNumbers.count_two_gap_starts_for_primes_below_stage` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For the product of primes strictly below any cutoff, the canonical endpoint-coprimality count is the product of prime-minus-two over odd primes below that same cutoff. |
| `PrimeNumbers.linear_two_gap_start_membership_iff_endpoints_in_separated_source` | [GapFilterAdjacency.lean](lean/PrimeNumbers/GapFilterAdjacency.lean) | In an ordered source with separation at least two, the actual scanner finds a start exactly when both distance-two endpoints occur; source order and adjacency are derived. |
| `PrimeNumbers.acceptedCoprimeValuesInTwoPeriods` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Actual ordered natural range below twice the period, filtered by coprimality to the period; parity and cyclic-count interpretation require separate proofs. |
| `PrimeNumbers.cyclicTwoGapStartsCoprimeToPeriod` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Actual adjacent two-gap scanner on the two-period coprime-survivor list, retaining starts in the first period so wrapping endpoints can occur in the second. |
| `PrimeNumbers.accepted_coprime_values_in_two_periods_are_separated` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Coprime survivors in the actual two-period range have ordered separation at least two whenever the period is even; odd eligibility is derived from coprimality. |
| `PrimeNumbers.cyclic_two_gap_start_membership_iff_coprime_endpoints` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For an even period at least two, actual cyclic scanner membership is exactly first-period start bounds and coprimality of both endpoints; wrapping endpoint bounds are proved. |
| `PrimeNumbers.cyclic_two_gap_starts_have_no_duplicates` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Actual cyclic scanned starts have no duplicates, from the range, accepted filter, scanner sublist and first-period filter; no period assumptions required. |
| `PrimeNumbers.cyclic_two_gap_start_count_equals_coprime_endpoint_count` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | For an even period at least two, actual cyclic scanner list length equals the canonical endpoint-coprimality count, with multiplicities justified by Nodup. |
| `PrimeNumbers.cyclic_two_gap_count_for_installed_primes` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Actual cyclic scanner length for a finite installed-prime set containing two is the product of prime-minus-two over odd installed primes; period bounds and evenness are derived. |
| `PrimeNumbers.cyclic_two_gap_count_for_primes_below_stage` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Exact actual cyclic two-gap count for primes strictly below any stage head greater than two, equal to the odd-prime product with the empty product and wrapping gap included. |
| `PrimeNumbers.coprime_to_installed_prime_product_iff_survives_every_filter` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Coprimality to an installed-prime product is exactly nondivisibility by every installed prime, including the empty installed set. |
| `PrimeNumbers.cyclic_two_gap_count_is_positive_for_installed_primes` | [GlobalGapCount.lean](lean/PrimeNumbers/GlobalGapCount.lean) | Every finite installed-prime set containing two has a strictly positive complete-period cyclic two-gap count, including the empty odd-prime product; no local-window placement follows. |
| `PrimeNumbers.copied_gap_start_residue_map_is_bijective` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | Coprimality of old period and batch modulus makes copy residue to translated gap-start residue an actual bijection, by unit multiplication and translation. |
| `PrimeNumbers.copied_two_gap_residue_count_equals_batch_endpoint_count` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | For a nonzero batch modulus coprime to the old period, exactly the canonical batch endpoint-count number of copy-index residues keep both copied endpoints units. |
| `PrimeNumbers.copied_two_gap_endpoint_count_in_complete_batch_run` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | Every translated complete natural copy-index run has exactly the canonical batch endpoint count of copies whose two endpoints are coprime to the batch modulus, under nonzero modulus and period coprimality. |
| `PrimeNumbers.copied_two_gap_endpoint_count_surviving_prime_batch` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | In every complete natural batch-product run, exactly the product of prime-minus-two copied endpoint pairs survive every incoming odd prime; empty batch included. Actual scanner realization remains separate. |
| `PrimeNumbers.copied_canonical_start_is_below_combined_period` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | An old canonical start lifted by an in-range batch copy index lies strictly inside the combined period, by explicit Nat monotonicity. |
| `PrimeNumbers.copied_cyclic_two_gap_occurs_iff_batch_endpoints_survive` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | For an old cyclic two-gap, a lifted copy is a cyclic two-gap start in the combined period iff both copied endpoints stay coprime to the batch modulus, for in-range copy indices and even old period. |
| `PrimeNumbers.copied_two_gap_survivor_count_in_complete_batch_run` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | In one complete batch run, exactly the product of prime-minus-two lifted copies of a fixed old cyclic two-gap survive as actual cyclic two-gap starts of the combined period. |
| `PrimeNumbers.copied_start_families_from_distinct_old_starts_are_disjoint` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | Lifted copy families of two distinct old starts below the old period never coincide, via residue equality modulo the old period. |
| `PrimeNumbers.cyclic_two_gap_count_multiplies_by_prime_batch` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | The combined-period cyclic two-gap start count equals the old-period count times the product of prime-minus-two over one incoming odd-prime batch: the checked §3.3 recurrence at the cyclic-start-count level. |
| `PrimeNumbers.combined_period_two_gap_start_decomposes_into_old_start_and_copy_index` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | A combined-period two-gap start reduces to an old-period start by residue and an in-range copy index by quotient, using the canonical div/mod decomposition and coprimality transfer. |
| `PrimeNumbers.combined_period_two_gap_starts_are_lifted_old_starts` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | Every combined-period cyclic two-gap start lies in the lifted copy family of some old-period start: the subset half of the explicit lifted-copy partition. |
| `PrimeNumbers.combined_period_two_gap_starts_equal_surviving_lifted_old_starts` | [BatchedGapSurvival.lean](lean/PrimeNumbers/BatchedGapSurvival.lean) | Combined-period cyclic two-gap starts equal the biUnion over old-period starts of the actual endpoint-surviving lifted copy indices: the exact lifted-copy partition. |
| `PrimeNumbers.cyclicClusterStartsCoprimeToPeriod` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Canonical starts whose nine-value window contains exactly four consecutive coprime survivors at offsets 0, 2, 6, 8, including wrapping endpoints. |
| `PrimeNumbers.cyclic_cluster_starts_for_period_six` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | The exact cyclic cluster-start list for period six is `[5]`, including endpoints 5, 7, 11, 13 across period boundaries. |
| `PrimeNumbers.cluster_intermediate_offsets_are_not_coprime` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | If six divides the period and the first two cluster endpoints are coprime, every intermediate offset 1, 3, 4, 5, 7 is rejected by divisor two or three. |
| `PrimeNumbers.cyclic_cluster_start_membership_iff_coprime_endpoints` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | When six divides the period, actual cyclic cluster membership is equivalent to the first-period start bound and coprimality of all four endpoints, with consecutive adjacency derived. |
| `PrimeNumbers.copied_cyclic_cluster_occurs_iff_batch_endpoints_survive` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Each in-range copy of an actual old cyclic cluster occurs at the combined period exactly when its four endpoints are coprime to the batch period. |
| `PrimeNumbers.surviving_cluster_copy_count_in_every_complete_run_is_filter_minus_four` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For an incoming prime at least five coprime to the old period, every translated complete natural copy-index run has exactly filter-minus-four indices avoiding all four endpoint strikes. |
| `PrimeNumbers.copied_cyclic_cluster_survivor_count_is_filter_minus_four` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Exactly filter-minus-four indices of one actual old cyclic cluster yield actual combined-period clusters when the incoming prime is at least five and coprime to the old period. |
| `PrimeNumbers.distinct_copied_cyclic_cluster_survivor_count_is_filter_minus_four` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Those surviving copied-cluster indices give exactly filter-minus-four distinct starts, by deriving positive old period and injectivity. |
| `PrimeNumbers.combined_period_cluster_starts_are_surviving_lifted_old_starts` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For positive old period divisible by six, the actual combined-period cluster-start set equals the union of surviving lifted old-cluster families, by canonical quotient/remainder reconstruction. |
| `PrimeNumbers.cyclic_cluster_starts_have_no_duplicates` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Actual canonical cyclic cluster lists are duplicate-free for every period, justifying occurrence-preserving finite-set counts. |
| `PrimeNumbers.cyclic_cluster_count_multiplies_by_next_prime` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For six dividing the old period and an incoming coprime prime at least five, the actual cyclic cluster count multiplies by filter-minus-four, using the full disjoint family partition. |
| `PrimeNumbers.cyclic_cluster_count_for_prime_batch_after_six` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Starting from period six, any finite set of incoming primes at least five gives actual cyclic cluster count equal to the product of prime-minus-four, including the empty batch. |
| `PrimeNumbers.cyclic_cluster_count_for_installed_primes` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For any finite installed-prime set containing two and three, the actual cyclic cluster count equals the product of prime-minus-four over installed primes at least five. |
| `PrimeNumbers.cyclic_cluster_count_for_primes_below_stage` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For stage head greater than three, actual cyclic clusters at the product of primes strictly below the head are counted by the product of prime-minus-four over installed primes at least five. |
| `PrimeNumbers.cyclic_cluster_count_is_positive_for_installed_primes` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Every finite installed-prime set containing two and three has a positive actual complete-period cyclic cluster count, including the base-six empty large-prime product. |
| `PrimeNumbers.cyclic_cluster_count_increases_for_incoming_prime_above_five` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For a positive actual old cluster count, an incoming coprime prime above five strictly increases the complete-period count, by the checked recurrence. |
| `PrimeNumbers.composite_below_square_has_prime_divisor_below_cutoff` | [SafeWindowPrimality.lean](lean/PrimeNumbers/SafeWindowPrimality.lean) | Every composite natural value at least two strictly below the cutoff squared has a prime divisor below that cutoff. |
| `PrimeNumbers.coprime_value_below_square_is_prime_when_smaller_primes_are_installed` | [SafeWindowPrimality.lean](lean/PrimeNumbers/SafeWindowPrimality.lean) | Installed coverage of every prime below a cutoff and product coprimality certify primality of each value at least two strictly below the cutoff squared. |
| `PrimeNumbers.safe_window_pair_with_coprime_endpoint_product_is_prime_pair` | [SafeWindowPrimality.lean](lean/PrimeNumbers/SafeWindowPrimality.lean) | For a prime cutoff, a supplied distance-two pair above the cutoff with its right endpoint strictly below the cutoff squared and coprime endpoint product has both endpoints prime. |
| `PrimeNumbers.coprime_value_survives_filters_two_and_three` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | Coprimality to a period divisible by six implies survival of both filters two and three, without a period positivity assumption. |
| `PrimeNumbers.cyclic_two_gap_endpoints_survive_filters_two_and_three` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | An actual canonical cyclic two-gap in a period at least two divisible by six has both natural endpoints eligible under filters two and three. |
| `PrimeNumbers.cyclic_two_gaps_with_shared_endpoint_have_equal_starts` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | Actual canonical cyclic two-gaps sharing a literal natural endpoint have equal starts. |
| `PrimeNumbers.cyclic_two_gaps_with_shared_endpoint_residue_have_equal_starts` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | Actual canonical cyclic two-gaps sharing an endpoint residue modulo the period have equal starts, including wrapping endpoints. |
| `PrimeNumbers.struck_cyclic_two_gap_count_is_at_most_removed_residue_count` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | Actual canonical cyclic two-gap starts hit at endpoint residues inject into the supplied removed-residue list; duplicate removals conservatively overcount. |
| `PrimeNumbers.cyclic_two_gap_occurs_after_periodic_removal_iff_endpoints_survive` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | Actual first-period scanner membership after periodic residue removal is equivalent to old cyclic membership and survival of both endpoint residues. |
| `PrimeNumbers.cyclic_two_gap_disappearance_count_after_periodic_removal_is_bounded` | [CyclicGapIsolation.lean](lean/PrimeNumbers/CyclicGapIsolation.lean) | The actual old cyclic starts absent after periodic residue removal number at most the supplied removed-residue list length, preserving occurrences and wrapping endpoints. |
| `PrimeNumbers.two_gap_starts_in_eligible_window_after_divisibility_filter` | [LocalWindowDeletion.lean](lean/PrimeNumbers/LocalWindowDeletion.lean) | Restricting the actual scanner to a half-open window with both endpoints inside commutes with a divisibility filter: post-filter starts equal pre-filter window starts whose endpoints survive. |
| `PrimeNumbers.local_two_gap_window_deletion_capacity` | [LocalWindowDeletion.lean](lean/PrimeNumbers/LocalWindowDeletion.lean) | For separated accepted values surviving filters two and three, actual pre-filter two-gap starts with both endpoints in a window are at most the post-filter window starts plus accepted values in that window struck by the next filter. No abundance claim. |
| `PrimeNumbers.accepted_strike_multiplier_is_at_least_two` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | A multiple of the incoming prime in the square-safe window has multiplier at least two, since one copy lies below the next prime head. |
| `PrimeNumbers.accepted_strike_multiplier_is_below_incoming_prime_square` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | Under Bertrand's explicit external bound Q < 2*r, any multiplier of r below Q^2 is strictly below r^2. |
| `PrimeNumbers.accepted_strike_multiplier_is_at_most_floor_bound` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | Every multiple of r below Q^2 has multiplier at most floor((Q^2 - 1)/r). |
| `PrimeNumbers.prime_at_least_cutoff_is_coprime_to_primes_below_cutoff` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | A prime at least a cutoff is coprime to the product of all primes strictly below that cutoff. |
| `PrimeNumbers.accepted_local_strike_iff_prime_multiplier_between_incoming_prime_and_floor` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | For prime r >= 5 and next prime head Q with Bertrand's bound Q < 2*r, a value in [Q, Q^2) divisible by r and coprime to the installed primes below r is exactly r times a prime multiplier in [r, floor((Q^2 - 1)/r)]. |
| `PrimeNumbers.accepted_local_strike_count_equals_prime_multiplier_count` | [LocalFilterStrikes.lean](lean/PrimeNumbers/LocalFilterStrikes.lean) | Division by r bijects accepted struck values in [Q, Q^2) onto prime multipliers in [r, floor((Q^2 - 1)/r)], giving the exact local strike count A(r,Q). |
| `PrimeNumbers.value_coprime_to_installed_primes_survives_filters_two_and_three` | [LocalWindowSurvival.lean](lean/PrimeNumbers/LocalWindowSurvival.lean) | Coprimality to the product of primes strictly below an incoming prime at least five implies survival of filters two and three. |
| `PrimeNumbers.pre_filter_accepted_values_below_are_separated` | [LocalWindowSurvival.lean](lean/PrimeNumbers/LocalWindowSurvival.lean) | Ordered accepted values below a bound before installing an incoming prime at least five are pairwise separated by at least two. |
| `PrimeNumbers.struck_pre_filter_values_count_equals_accepted_strike_values_card` | [LocalWindowSurvival.lean](lean/PrimeNumbers/LocalWindowSurvival.lean) | Local accepted struck values filtered out of the ordered pre-filter list inside [Q, Q^2) have length equal to the cardinality of acceptedStrikeValues. |
| `PrimeNumbers.local_two_gap_survival_threshold` | [LocalWindowSurvival.lean](lean/PrimeNumbers/LocalWindowSurvival.lean) | Conditional Section 4.4 threshold: for prime r >= 5 and next prime head Q with Bertrand's bound Q < 2*r, more pre-filter two-gaps with both endpoints in [Q, Q^2) than A(r,Q) forces at least one surviving two-gap in that window. Does not prove the local-abundance antecedent. |
| `PrimeNumbers.accepted_position_count_for_prime` | [ClusterProportion.lean](lean/PrimeNumbers/ClusterProportion.lean) | A prime period r has exactly r - 1 accepted positions (units modulo r). |
| `PrimeNumbers.accepted_position_count_multiplies_for_coprime_periods` | [ClusterProportion.lean](lean/PrimeNumbers/ClusterProportion.lean) | Accepted-position counts multiply across coprime periods via the Chinese remainder equivalence on units. |
| `PrimeNumbers.cluster_accepted_position_proportion_scales_by_prime_ratio` | [ClusterProportion.lean](lean/PrimeNumbers/ClusterProportion.lean) | Cross-multiplied Section 3.4 proportion law: installing an incoming prime r >= 5 coprime to a period M divisible by 6 multiplies the cluster proportion among accepted positions by (r - 4)/(r - 1). |
| `PrimeNumbers.weighted_deletion_step` | [WeightedDeletionConservation.lean](lean/PrimeNumbers/WeightedDeletionConservation.lean) | One weighted deletion step in any commutative ring: `downstreamWeight * excess = upstreamWeight * oldPopulation - downstreamWeight * newPopulation` given the excess definition and weight recurrence. |
| `PrimeNumbers.weighted_deletion_telescopes` | [WeightedDeletionConservation.lean](lean/PrimeNumbers/WeightedDeletionConservation.lean) | Finite weighted deletion conservation (Section 5.1 algebraic form): over m layers, `∑ weight(i+1) * (a(i)*N(i) - N(i+1)) = weight(0)*N(0) - weight(m)*N(m)` in any commutative ring. |
| `PrimeNumbers.weighted_deletion_telescopes_with_terminal_weight_one` | [WeightedDeletionConservation.lean](lean/PrimeNumbers/WeightedDeletionConservation.lean) | Boundary-normalized Section 5.1 identity: when the terminal weight is one, the weighted excess sum equals initial weighted population minus realized final population. |
| `PrimeNumbers.filter_seven_admissible_residues_eq_explicit_list` | [FilterSevenLocalization.lean](lean/PrimeNumbers/FilterSevenLocalization.lean) | The 21 admissible pre-filter-7 two-gap start residues mod 210 (classes 11,17,29 mod 30) are exactly the article's ordered explicit list. |
| `PrimeNumbers.filter_seven_centered_weights_eq_explicit_list` | [FilterSevenLocalization.lean](lean/PrimeNumbers/FilterSevenLocalization.lean) | The centered weights (scaled by 7) at those admissible residues are the article's explicit 21-term sequence with six harmful +5 and fifteen harmless -2 entries. |
| `PrimeNumbers.filter_seven_complete_period_cancels` | [FilterSevenLocalization.lean](lean/PrimeNumbers/FilterSevenLocalization.lean) | The centered weights sum to zero over a complete period 210 (Section 7). |
| `PrimeNumbers.filter_seven_cumulative_sums_stay_between_boundaries` | [FilterSevenLocalization.lean](lean/PrimeNumbers/FilterSevenLocalization.lean) | Cumulative sums of the centered-weight period stay in [-8, 10], giving cyclic subsum absolute value at most 18 (Section 7). |
| `PrimeNumbers.filter_seven_weight_has_period_210` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | The scaled centered filter-seven weight on natural values has period 210 because 30 and 7 divide 210. |
| `PrimeNumbers.filter_seven_weight_sum_over_complete_period` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Six harmful +5 and fifteen harmless -2 residues cancel to zero over one period 210 (Section 7). |
| `PrimeNumbers.filter_seven_cumulative_weight_residue_bound` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Cumulative scaled weight at any residue below 210 lies in [-8, 10], verified as a finite residue check. |
| `PrimeNumbers.filter_seven_cumulative_weight_shifted_by_period` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Shifting a cumulative-weight boundary by 210 leaves the cumulative sum unchanged, by induction using the period and complete-period cancellation. |
| `PrimeNumbers.filter_seven_cumulative_weight_period_blocks` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | A boundary plus any number of complete 210-blocks has the same cumulative weight as the boundary alone. |
| `PrimeNumbers.filter_seven_cumulative_weight_depends_only_on_residue` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Every cumulative-weight boundary equals the cumulative weight at its residue modulo 210. |
| `PrimeNumbers.filter_seven_cumulative_weight_in_boundaries` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Cumulative scaled weight stays in [-8, 10] for every natural boundary, not only residues below one period. |
| `PrimeNumbers.filter_seven_interval_weight_equals_cumulative_difference` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | A finite interval's scaled weight sum equals the difference of the cumulative weights at its two endpoints. |
| `PrimeNumbers.filter_seven_interval_weight_stays_between_minus_eighteen_and_eighteen` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Article Section 7 sharp arbitrary-interval bound: every finite interval's scaled weight sum lies in [-18, 18]. |
| `PrimeNumbers.filter_seven_int_weight_matches_nat_weight` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Article Section 7 signed bridge: the filter-seven weight of `startValue + offsetFromStart` for any integer start equals the natural weight at the start's residue modulo 210 plus the offset. |
| `PrimeNumbers.filter_seven_int_interval_weight_stays_between_minus_eighteen_and_eighteen` | [FilterSevenIntervalBound.lean](lean/PrimeNumbers/FilterSevenIntervalBound.lean) | Article Section 7 sharp signed-interval bound: every finite interval of consecutive integers has scaled weight sum in [-18, 18]. |
| `PrimeNumbers.filter_seven_signed_interval_squared_magnitude_is_at_most_324` | [FilterSevenEnergy.lean](lean/PrimeNumbers/FilterSevenEnergy.lean) | Every signed finite interval has squared natural magnitude of its scaled filter-seven sum at most 324, including empty intervals. |
| `PrimeNumbers.filter_seven_signed_interval_energy_bound_cleared_denominators` | [FilterSevenEnergy.lean](lean/PrimeNumbers/FilterSevenEnergy.lean) | For a natural numerator scale, five times the scale-weighted squared interval magnitude is bounded by 30 times 54 times the scale. Rational coefficient transport remains separate. |
| `PrimeNumbers.filter_seven_energy_coefficient_identity_cleared_denominators` | [FilterSevenEnergy.lean](lean/PrimeNumbers/FilterSevenEnergy.lean) | In any commutative ring, the two relations 3w=7P and 10alpha=7w imply 30alpha=49P; actual chain instantiation remains separate. |
| `PrimeNumbers.prime_filter_at_least_five_does_not_divide_cluster_offset_differences` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | A prime filter at least five divides none of the cluster offset differences 2, 4, 6, 8, the arithmetic core of four distinct (2,4,2) endpoint classes. |
| `PrimeNumbers.cluster_endpoint_strike_phases_are_distinct` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Two different (2,4,2) endpoint offsets at least five give distinct strike phases, since one shared copy index would force the prime filter to divide a difference of 2, 4, 6 or 8. |
| `PrimeNumbers.exactly_four_copy_index_residues_are_struck` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | For a prime filter at least five, exactly four copy-index residues strike one of the four cluster endpoints, by explicit set equality with the four distinct strike phases. |
| `PrimeNumbers.surviving_copy_index_residue_count_is_filter_minus_four` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | The surviving copy-index residue count for a (2,4,2) cluster is filter minus four, by the struck/surviving complement partition. |
| `PrimeNumbers.three_divides_one_of_three_consecutive_offsets` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | Among `start`, `start + 2` and `start + 4`, at least one is divisible by three, by the three residue cases. |
| `PrimeNumbers.not_three_consecutive_values_all_coprime_when_three_divides_period` | [ClusterGapCount.lean](lean/PrimeNumbers/ClusterGapCount.lean) | If three divides the period, three consecutive values cannot all be coprime to it, the no-new-cluster core for merged gaps of size 2 and 4. |
