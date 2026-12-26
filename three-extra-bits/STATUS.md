# Lean verification status

**Lean proves all eight exact maxima in Theorem 1.** For each column,
[Three.maxima](lean/Maxima.lean) proves existence at the displayed length
and an upper bound for every recoverable list. The concrete witnesses in
[Three.attainable](lean/Walks.lean) use a single flip per step by
construction. There is no separate theorem about Hamming distance.

| $k$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $n=k+3$ | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| $M(n,k)$ | 28 | 29 | 32 | 34 | 36 | 38 | 40 | 43 |

`Three.Maximum n k B` means that some list of length $B$ is recoverable and
that $M\le B$ whenever `Recoverable w n M k`. The latter definition in
[Decoder.lean](lean/Decoder.lean) quantifies over one decoder for the
entire cube and all intervals of span at most $k$. There is no wrap,
and steps may change several coordinates. [Recover.distinct](lean/Checks.lean)
derives distinctness. [Three.attainable](lean/Walks.lean) uses the eight
flip lists from [walks.txt](walks.txt). In particular $43>2\cdot12+18$
answers Question 2 negatively.

## General statements

Write $T=\binom{2d}{d}$ and $K=T-1-2d$. Lean defines the binomial by
Pascal recursion and uses natural subtraction for $K$. For $d=1$ the
truncation to zero leaves the stated positive-$k$ range unchanged.

| Claim | Lean coverage |
|---|---|
| Pairwise criterion | [Recover.criterion](lean/Decoder.lean) proves both directions for every positive list length. |
| Binomial cutoff | [Cuts.binomial](lean/Cutoff.lean) proves $M(k+d,k)\le 2k+T$ without a restriction on gaps. [Skew.pairs](lean/Skew.lean) proves the required set-pair inequality. |
| Theorem 2, upper direction | [Cuts.profiles_of_recoverable](lean/Profiles.lean) proves feasibility for every $m$ with $2k+m<M$. [Cuts.finite_max_upper](lean/Cutoff.lean) proves that a largest feasible $1\le u<T$ exists for $d\ge1$ and every length is at most $2k+u+1$. Feasibility expresses $D_k(m)\le d$ directly by a covering list with all three cost inequalities. |
| Section 5 | [Cuts.Box.bound](lean/Pascal.lean) proves the recursive size bound for short spans. The tree and matching equivalence is unproved here. |
| Theorem 3, upper direction | [Cuts.eventual_upper](lean/Threshold.lean) gives offset at most $T$ for every $k$. For $d\ge4$, `Cuts.first_loss` gives at most $T-1$ at $K-1$, `Cuts.second_loss` gives at most $T-2$ from $T/2-2$ through $K-2$, and `Cuts.near_upper` specializes this to $K-d$ through $K-2$. |

Lean does not yet construct a list from arbitrary feasible profiles or
prove the general attainability claims of Theorem 3. The exact values
reported for $k=2,3,4$ are outside this verification. The Lean statements
do not certify the implementations or running counts of the paper's
Python programs.

## Rebuild and trust

Run `sh check.sh` with Lean 4.19.0, Python 3.10 or newer and a C99 compiler
available as `cc`. Set `LEAN` to the executable if needed. No Mathlib,
package manager or network access is needed. The script uses a fresh
temporary directory under this directory and runs one build at a time
with `-j1`. Each stored gzip file is unpacked and compared byte for byte
with the output of [certify.c](certify.c). Lean embeds the uncompressed
bytes with `include_str` and checks the entire stream. The original
`upper.txt` and Python search are independent of this build.

[AXIOMS.txt](lean/AXIOMS.txt) records the reports for all named theorems.
The build checks the reports and rejects proof holes, additional axiom
declarations and unsafe declarations. Apart from the native evaluations,
the reports use at most `propext`, `Classical.choice` and `Quot.sound`.

* The 16 direct `native_decide` sites are `Three.walk5_ok` through
  `Three.walk12_ok` and `Three.cert5` through `Three.cert12`.
  They depend on `Lean.ofReduceBool`, trusting Lean's compiler and runtime.
* Their downstream dependencies are `Three.attainable`, `Three.upper5`
  through `Three.upper12` and `Three.maxima`. The generic checker theorem
  [Cuts.upper](lean/Replay.lean) and all general results above are free of
  native evaluation.
* The negative tests ask Lean to accept a repeated cut in the first
  $k=5$ leaf (`duplicateCut`), a missing final child at $k=6$
  (`missingChild`), and the $k=7$ certificate with bound 31
  (`strongerBound`). Each named test must fail specifically because its
  evaluated proposition is false. A build error or crash fails the test.

See [PROOF.md](PROOF.md) for how the proof works. The formalization used
AI assistance and has not had human expert or journal review.
