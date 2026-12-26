# Exact capacity of recoverable codes with three extra bits

GitHub user dIHlHIb · [Six-page paper](paper.pdf) · [LaTeX source](paper.tex)

## Problem and prior work

[Bund, Lenzen and Medina, Definition 3.4](https://arxiv.org/pdf/2602.06467v1#page=6)
study an ordered list of distinct binary words. For any interval of at most
$k+1$ entries, fix the bits on which they agree and let the others vary
independently. One decoder must map every resulting word back into every
applicable interval. Write $M(n,k)$ for the largest number of entries
on $n$ bits. Intervals do not wrap. A step may change several bits.

I-Wei Tseng gave the [pairwise criterion and small exact values](https://doi.org/10.5281/zenodo.24887001)
and [the two-extra-bit theorem](https://doi.org/10.5281/zenodo.24935027).
Tseng’s [three-extra-bit study, version 2](https://doi.org/10.5281/zenodo.25174925)
reports the lower bounds below and proves optimality at $k=5$ among
single-bit walks. The [two-tag Johnson construction](https://doi.org/10.5281/zenodo.25086753)
gives $2k+13$ entries for every $k\ge5$. Both sources leave the
unrestricted maximum open from $k=5$.

In Section 4 of version 2, Tseng asks “Is $M(k+3,k)=2k+O(1)$?” and
extends Question 1 to any fixed number of extra bits. Question 2 asks
“Is $M(k+3,k)=2k+18$ for all $k\ge7$?”
The earlier paper [Exact capacity of recoverable codes at fixed excess length](https://github.com/dIHlHIb/recoverable-codes)
by dIHlHIb answered yes to Question 1 and no to Question 2. It proved
$M(k+3,k)=2k+20$ for $k\ge13$ and left $5\le k\le12$ open.

## Results

| $k$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Prior lower bound | 28 | 29 | 32 | 34 | 36 | 38 | 40 | 42 |
| **Exact maximum** $M(k+3,k)$ | **28** | **29** | **32** | **34** | **36** | **38** | **40** | **43** |

All eight upper bounds allow simultaneous changes. Each lower witness uses
one change per step. In particular, 43 values fit on 15 bits at $k=12$.
This gives a smaller counterexample to Question 2.
The offset $M(k+3,k)-2k$ drops from 18 to 17 at $k=6$, returns to 18
through $k=11$, rises to 19 at $k=12$, and equals 20 from $k=13$.

For positive $k,d$, put $T=\binom{2d}{d}$ and $K=T-1-2d$.
The paper proves the following results.

* Theorem 2 gives a finite minimization for $M(k+d,k)$ over individual
  bit histories on at most $T-1$ central steps. It keeps parity for long
  gaps. The search space at fixed $d$ is bounded independently of $k$.
* Section 5 gives an exact tree and matching criterion when the central
  span is at most $2k+2$.
* Theorem 3 recovers the earlier offset $T$ for $k\ge K$.
  For $d\ge4$ the offset is $T-1$ at $K-1$ and $T-2$ from $K-d$ to
  $K-2$ inclusive. The offset is at most $T-2$ for $T/2-2\le k\le K-2$.

The binomial cutoff and eventual construction are from the earlier paper.
The short-gap simplification also builds on earlier work in this project.
All three are proved here. The
contributions of this note are the finite unrestricted maxima above,
the general profile rule and the near-threshold results. The proof uses
[Frankl's skew set-pair bound](https://doi.org/10.1016/S0195-6698(82)80025-5).
For the related local covering problem see
[Damásdi, Felsner, Girão, Keszegh, Lewis, Nagy and Ueckerdt](https://doi.org/10.1137/20M1313684).

## Reproduce the numbers

Run from this directory with Python 3.10 or newer. Only the standard
library is needed. The command is offline and takes a few seconds on
the tested system.

```sh
python3 -B verify.py
```

The first table prints the eight maxima. The remaining columns count
interval-resolution incidences, expanded states, branches rejected by
row or column capacity, branches rejected by incompatible cuts, and
distinct sets used. Compare with Section 4. Failure raises an exception.

* [walks.txt](walks.txt) has one row per $k$, giving $k$, the number of
  entries and a string of zero-based hexadecimal bit indices. Start at
  zero. The decoder test in [verify.py](verify.py) enumerates every
  resolution of every allowed interval and intersects legal output sets.
* [upper.txt](upper.txt) contains 1,456 rows. Each gives $k$ and $k+4$
  distinct central cuts in decimal. For a putative extra entry the
  verifier branches on all ways to witness the longest remaining uncovered
  short pair. It rejects a branch only for excessive demands at a row or
  column, or after checking every pair of cuts of a listed set against
  that branch's own exclusion intervals. The sets need no trusted
  provenance. To regenerate them, run
  `python3 -B verify.py --generate > regenerated.txt` and compare with
  `upper.txt`. This slower mode considers all subsets of the specified size.
* [profiles.py](profiles.py) implements the finite decision problem
  `find_cover(k, m, d)` and the conversion `construct(columns, k, m)`
  for a valid cover. [tests.py](tests.py) checks 24 small decisions,
  a gap requiring three changes, and 18 constructions at or near the
  threshold. It exhausts lists starting at zero on the three cubes
  $(n,k)=(3,1),(3,2),(4,2)$ and tests the reductions where applicable.
  Ten damaged or incomplete inputs must be rejected.

To rebuild the PDF, run `pdflatex -no-shell-escape paper.tex` twice
with Latin Modern, AMS math and symbols, booktabs, xcolor, geometry
and hyperref installed.

## Lean proofs

[Three.maxima](lean/Maxima.lean) proves all eight exact maxima in Theorem 1.
For each $k$ it gives a recoverable list and bounds the length of **every**
recoverable list, including lists with simultaneous changes. Lean checks
the lower walks and replays eight [upper certificates](certificates/)
by named native evaluations. The checker soundness proof applies to
arbitrary certificate data.

Lean also proves the pairwise criterion, the general binomial cutoff,
the upper direction of Theorem 2 including long gaps, and all upper
inequalities in Theorem 3. These general proofs use no native evaluation.
The converse construction in Theorem 2, the tree and matching equivalence,
and the general lower constructions in Theorem 3 remain outside the
formalization.

Run `sh check.sh` with Python 3.10+, `cc` and Lean 4.19.0 on PATH,
or set `LEAN` to the Lean executable. The serial offline check regenerates
the certificates, builds with the Lean standard library, compares the
axiom reports and requires three deliberate errors to be rejected.
See [STATUS.md](STATUS.md) for statements and trust assumptions and
[PROOF.md](PROOF.md) for the certificate format and mathematical arguments.

## Limits

The eight results combine hand arguments with exhaustive finite checks.
The tests for general parameters illustrate the proofs and do not
establish them. The reference profile search is exponential or worse
and intended for tiny instances. We do not assert that single-bit
walks always suffice, or that the short-gap reduction preserves long
gaps. No conclusions concern cyclic intervals, circuit size or latency.
The exact values at $k=2,3,4$ cited in the paper are Tseng's reported
computations. They are outside this reproduction.

The proofs, programs and text were produced with heavy use of AI systems.
One independent AI review re-derived the proofs. No human expert or journal
has reviewed them.

## Citation and licenses

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). Code and
certificate data are under MIT. The paper and documentation are under
CC BY 4.0.
