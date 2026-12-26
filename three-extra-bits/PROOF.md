# How the upper proofs work

The finite certificates and the general bounds share a single reduction
from the decoder condition. The certificate uses absolute positions.
Cut $t$ enters position $t$. To prove an upper bound $B$, suppose the list
has length $M>B$ and use cuts $1,\ldots,B$. Windows in the original list
are still clipped at $0$ and $M-1$.

## Keeping simultaneous changes

[Isolation.lean](lean/Isolation.lean) smooths each coordinate separately.
Start at its first value. At every subsequent position copy the original
value if its forward window of span $k$ is constant. Otherwise keep the
previous value. A constant forward window survives, as does a constant
backward window. For the latter, start at its left end, where either the
forward test succeeds or the window starts at position zero.

A jump of the smoothed coordinate persists for the next $k$ positions
or to the list end. For opposite facing windows at $x<y$ with
$y-x\le2k+2$, let $t$ be the first departure from the value at $x$.
Any later jump through $y$ would occur at or after $t+k+1$, so its value
would persist through $y$. The first such later jump would restore the
value at $x$, a contradiction. The constant windows exclude all other
jumps on the same coordinate in $(x-k,y+k]$ within the list.

[Bounds.lean](lean/Bounds.lean) keeps **two independent facts** at each
cut. Some coordinate jumps there with no earlier jump in $(L_t,t)$,
and some coordinate jumps there with no later jump in $(t,R_t]$ up to
$B$. These coordinates can differ. Adjacency initializes
$L_t=\max(0,t-1-k)$ and $R_t=t+k$. For a short pair $(x,y)$ there is
a cut $x<t\le y$ where both facts survive the update

$$
L_t\gets\min(L_t,\max(0,x-k)),\qquad R_t\gets\max(R_t,y+k).
$$

Each side can independently keep its old witness or use the new one.
This avoids the need to transform the code to one change per step.

## Certificate format and soundness

Each file in [certificates](certificates/) holds one gzip-compressed
preorder tree. In the uncompressed stream, byte $48+z$ represents the
integer $z$. The root starts with the adjacency bounds. The parameters
$n,B,k$ are fixed in [Maxima.lean](lean/Maxima.lean).

* **Split**. Two numbers $x,y$ with $0<x<y\le B$ and $y-x\le2k+2$
  are followed by exactly $y-x$ subtrees. In increasing order, each
  child updates one possible cut $x+1,\ldots,y$ of the parent state.
  The positive first byte reserves zero for a leaf.
* **Leaf**. A zero is followed by $n+1$ cut numbers in $[1,B]$.
  Start the interval $[a,b]$ at the first cut. For each new cut $t$,
  require either $t<a$ and $R_t\ge b$, or $t>b$ and $L_t<a$.
  Enlarge the interval to include $t$. The new inward witness cannot
  equal any previously chosen coordinate because each already jumps
  inside $[a,b]$. A complete leaf thus requires $n+1$ distinct bits.
* **Replay**. [Replay.lean](lean/Replay.lean) returns the next unread
  position on success. Running out of recursion depth fails. Acceptance
  requires ending exactly at the end of the stream. The proof
  `read_child` extracts the child for any possible cut. For a smoothed list
  satisfying `Supply` for every short pair, `replay_false` proves by
  induction that replay cannot succeed from any state satisfying both
  per-cut promises (`Valid`). Thus `Cuts.upper` applies to arbitrary data,
  regardless of how the pair choices and leaf orders were found.

The generator still performs a finite search. It uses the paper's
longest-gap order but finds contradictions using a dynamic program over
all cuts, including both tails. If two extreme cuts $a<b$ are incompatible,
then $a$ reaches $b$ or $b$ reaches $a$. That extreme can be removed
and appended last when growing a leaf. The generator maximizes the number
of cuts for each pair of extrema and follows the stored choices backwards.
Lean never needs to solve this optimization or verify the search heuristic.
The same leaf rule deals with excessive row or column demands and
incompatible central cuts.

| $k$ | $B$ | Splits | Leaves | Uncompressed bytes |
|---:|---:|---:|---:|---:|
| 5 | 28 | 59,814 | 354,743 | 3,667,058 |
| 6 | 29 | 13,564 | 72,701 | 826,839 |
| 7 | 32 | 10,021 | 55,233 | 682,838 |
| 8 | 34 | 4,861 | 20,308 | 273,726 |
| 9 | 36 | 5,958 | 24,010 | 348,056 |
| 10 | 38 | 7,455 | 29,286 | 454,200 |
| 11 | 40 | 8,999 | 34,745 | 573,918 |
| 12 | 43 | 11,568 | 47,916 | 837,708 |

## General cutoff and profiles

[Rank.lean](lean/Rank.lean) counts distinct coordinates jumping on
$(l,r]$ by the maximum length of a list of such distinct coordinates.
Write this count as $f(l,r)$. It is monotone under interval inclusion
and bounded by $k+d$. An isolated cut in the interval strictly increases
the count over either side. Adjacency then gives at least $k$ different
coordinates in every $k$ steps.

Thus at most $d$ literals are fixed on each central facing window.
[Cutoff.lean](lean/Cutoff.lean) uses the left literals $A_i$ and
complemented right literals $B_i$. They are disjoint at equal indices
and intersect for $A_i,B_j$ when $i<j$. Encode literals as positive
integers and pad $A_i$ with zeros to length $d$.

[Skew.lean](lean/Skew.lean) assigns column $j$ the polynomial
$P_j(X)=\prod_{b\in B_j}(X-b)$. Row $i$ has entries
$\prod_{a\in A_i}P_j(a)$. It vanishes to the right of its nonzero
diagonal. The rows lie in the integer span of the degree-$d$ monomials
in the $d+1$ coefficient vectors, multiplied coordinatewise. There are
$\binom{2d}{d}$ such monomials by Pascal recursion.
[Span.lean](lean/Span.lean) proves the triangular row bound by eliminating
one generator at a time with integer cross multiplication.

[Profiles.lean](lean/Profiles.lean) retains every active coordinate.
Its steps are the central jumps. Its left limit is the last left-tail
jump or zero. Its right limit is the largest central endpoint whose
required right tail has no jump. Spacing gives the profile inequalities.
Counting silent coordinates on either tail gives the two budget inequalities.
A direct induction identifies the parity of the intervening jumps with
the difference of the endpoint values, for **every** gap. Combining
this necessity with the cutoff yields `Cuts.finite_max_upper`.

## The first two losses

[Pascal.lean](lean/Pascal.lean) bounds a central interval $[a,b]$
of span at most $2k+2$ by budgets $i,j$ when
$f(a-k,b)\le k+i$ and $f(a,b+k)\le k+j$. A split spends one unit of
the first budget on the left child and one unit of the second on the
right child. This proves the cap $\binom{i+j}{i}$ on the number of entries.

Take $d\ge4$ and the central interval $[k,b]$ with $b=k+m$, where
$k+2d+1\le m\le2k+2$ and $m+1\ge\binom{2d}{d}-1$. The cap leaves room for
at most one missing entry, so at least one child is full.
Reflect the counts if needed so that it is the right child. Following
right children to budgets $(d,2)$ forces two intervals to use every bit,

$$
f(b-k-d,b)=f(b-k-2d,b-d)=k+d.
$$

Descend on the left until the split $t$ is at most $b-k-d$. Its node
ends at some $z\ge b-k-d$. If $z+k\ge b$, adding cut $t$ on the left
of the first saturated interval would require another bit. Otherwise
the right child has at least $2d$ entries even with one entry missing,
so $t\le b-k-2d$. Now $z+k\ge b-d$ gives the same contradiction using
the second saturated interval. This proves the upper inequalities directly
from the counts. The argument uses no matching construction.

The Lean source for the upper direction of Theorem 2 is
[lean/Threshold.lean](lean/Threshold.lean).
