# Partial Lean proof

Let T = C(2d,d). All intervals below are ordinary, inclusive intervals. The names in the table are in namespace `Recover` unless indicated.

| Claim | Coverage | Where to look |
|---|---|---|
| Theorem 1, upper bound M ≤ 2k+T | PROVED in full for every positive k,d | [allUpper and theoremOne](lean/AllSizes.lean) |
| Theorem 1, attainment for k ≥ max(1,T−1−2d) | PROVED in full | [generalLower and exactCapacity](lean/Capacity.lean), theoremOne |
| Eventual 2k+O_d(1), exact d=3 from k=13 and d=4 from k=61 | PROVED in full | [fixedExcess](lean/Fixed.lean), [exactThree and questionTwo](lean/Family.lean), [exactFour](lean/Checks.lean) |
| Printed walk, k=13, d=3 | PROVED in full, including optimality by exactThree | [lower13](lean/Example.lean) |
| §2 separation, isolation and at most d fixed coordinates | PROVED in full for the clipped criterion and full windows | [criterion](lean/Decoder.lean), [uniqueStep and capacity](lean/Tree.lean), few |
| §2 inversion, injectivity, preservation | PROVED in part. The decoder specification at singleton intervals forces inversion. The face membership equivalence is explicit in preservation. No separate image or injectivity theorem. | [Checks](lean/Checks.lean) |
| §2 signed sets and skew inequality | PROVED in full for the needed inequality using a different proof | allUpper, [Skew.skew](lean/Polynomial.lean) |
| §§3–4 walk and timing | PROVED in part as construction details. One ranking and its separating windows are verified. No theorem for every tie order, the all-zero start or the full schedule of individual flips in general. Recovery and length are fully proved. | [divide](lean/Order.lean), [built](lean/Construction.lean) |
| §5 triple charge, strict packing, hybrid obstruction | NOT covered | |
| §§6–7 high rate, dimension, both tradeoffs, algorithms, cyclic guarantee and addition | NOT covered | |
| §8 Python runs, counts, prior work and open cases | NOT covered | |

## Statement comparison

* [Words](lean/Decoder.lean) takes a natural position and coordinate to a Boolean. Only positions below M and coordinates below n = k+d matter. Fixed quantifies over every position from l through r. Face requires the specified value on every fixed coordinate and imposes no other restrictions. Recoverable asks for **one** total D on bit streams with output below M and l ≤ D(u) ≤ r for every face member, l ≤ r < M and r ≤ l+k. Padding a finite input by zeros gives a finite decoder from such a D. Conversely a finite decoder can ignore the tail. There is no hidden adjacency constraint. M=0 cannot admit D. The reverse separation implication explicitly requires M>0.
* Witness means opposite constants on [max(0,x−k),x] and [y,min(M−1,y+k)]. Separated requires a coordinate below n for every x<y<M. Decoding takes the greatest feasible start with zero included as fallback. Adjacent endpoints supply distinct step witnesses in any k steps. AtBit tests constancy on [z,z+k]. The list ids filters coordinates by this test. With m=M−2k truncated at zero, leftSet at x<m uses those starting at x. rightSet uses those starting at x+k with complemented signs. literal is 2i plus the Boolean digit. Padding only the right list with repeated −1 cannot create an intersection. Outside the used rows leftSet is empty.
* [Span](lean/Span.lean) uses integer columns, sums and integer multiples. A row polynomial has exactly its left list as roots. For each right list the product of evaluations is zero above the diagonal and nonzero on it. The degree-d monomials in d+1 coefficients are counted by bin d d. Division-free elimination bounds the number of rows. This replaces the determinant expansion. The extra hypothesis T ≤ 2k+2 belongs to shortUpper alone. **It is absent from allUpper.**
* bin has boundary values 1 and Pascal addition, so bin a b counts choices of a from a+b. Natural subtraction in the threshold agrees with the stated maximum with 1. Capacity is expressed by a uniform bound and an attaining list. Params derives m=T−1, d≤m≤k+2d from the hypotheses. With positions shifted by k, physical coordinate i starts at 1. The same bit can serve cuts i and i+k+d. front ranks cuts recursively, using increasing cuts on the last comb. Times L and R are the left rank minus d and 2k+m+1+d minus the reflected rank. Out-of-range flips disappear. Filler i>m is true from i−d up to but excluding k+i. Initial column complements have no effect on separation. leftTail, middle and rightTail give the needed opposite windows directly.
* For the printed example, walk takes the parity of occurrences in the first j flips. Its 45 entries are the printed numbers minus one. check tests each facing pair using constantOn over the full windows. sound proves sufficiency. exactThree and questionTwo use the general proof independently. At k=13 the length 46 exceeds 44. As a test outside the attainment range, belowThreshold combines the four-position pulse (bit i true for i<j≤i+k+1) with the upper bound at k=1,d=3.

## Rebuilding and trust

Run `sh check.sh` in this directory with Python 3 and Lean 4.19.0 on PATH. You may also set `LEAN` to the executable. The script uses the installed standard library, builds serially in a fresh temporary directory, prints the axioms and compares them with [the recorded output](lean/AXIOMS.txt). It needs no downloads.

The proof checks rely on Lean's kernel and standard library. The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The following theorems also depend on `Lean.ofReduceBool` and therefore trust native evaluation and the compiler. `Recover.lower13` alone uses `native_decide`. Neither clause of Theorem 1 depends on it.

As with the paper, the formalization and its review used AI extensively. No human expert or journal has reviewed this work.
