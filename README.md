# Exact capacity of recoverable codes at fixed excess length

[Bund, Lenzen and Medina](https://arxiv.org/pdf/2602.06467v1#page=14) discuss the gap between preservation and recovery. [Tseng, version 2, questions 1 and 2 on pages 3–4](https://doi.org/10.5281/zenodo.25174925) asks two questions. Question 1: is M(k+3,k) = 2k + O(1), and more generally M(k+r,k) = 2k + O_r(1) for fixed r? Question 2: “Is M(k + 3, k) = 2k + 18 for all k ≥ 7?” Here M(N,k) is the largest number of positions on N bits. Question 2 is posed as a question, supported there by lower bounds for 7 ≤ k ≤ 12. The one- and two-coordinate maxima are due to earlier work by Tseng.

The [paper](paper.pdf) proves that for each fixed d ≥ 1, the greatest number of positions on k+d bits is **2k + binomial(2d,d)** once k ≥ max(1, binomial(2d,d)−1−2d). Every binary resolution of each interval of at most k steps must be decoded by one common decoder into that interval. So the answer to Question 1 is yes. The answer to Question 2 is no, because M(k+3,k) = 2k + 20 for k ≥ 13. For k=13 on 16 bits the optimum is 46, where 2k + 18 is 44. The condition on k is sufficient and is not claimed to be necessary. For three extra bits the cases 5 ≤ k ≤ 12 were left open by the first version; they are settled in [three-extra-bits](three-extra-bits/), see below. Page 4 gives all 45 flips of the example.

The paper also proves strictness of the original packing bound when k,d ≥ 2 and gives an explicit high-rate construction. The exact capacity theorem uses ordinary intervals. The cyclic construction on page 7 has separate hypotheses. The results do not establish physical circuit performance.

## Second paper: the eight open cases with three extra bits

The folder [three-extra-bits](three-extra-bits/) settles M(k+3,k) for 5 ≤ k ≤ 12, also when several bits may change at once: 28, 29, 32, 34, 36, 38, 40 and 43. The value 43 at k = 12 improves the earlier lower bound of 42. Upper bounds come with exhaustive rejection certificates and lower bounds with explicit walks; [its README](three-extra-bits/README.md) gives the command (`python3 -B verify.py` in that folder) and the limits. Its proofs were produced and re-derived by AI systems in the same way as the first paper; no human expert has reviewed them.

## Reproduce

Use Python 3.10 or later in this directory. All checks use integer arithmetic, need no third-party modules and run without network access.

```sh
python3 -B check.py
```

- [tree.py](tree.py) constructs actual words. [preorder.py](preorder.py) independently checks occurrence times. Each checks 2,348,650 endpoint pairs over 29 parameter choices. The driver additionally verifies the exact printed 46-word example using all the words in each window, then intersects the allowed decoder outputs of every reachable 16-bit word.
- [packing.py](packing.py) searches short unrestricted lists and checks the signed sets. [identifications.py](identifications.py) tests the block argument. [skew.py](skew.py) checks the determinant identity and pool-size calculation.
- [faces.py](faces.py) simulates Gray walks. [decoder.py](decoder.py) uses direct encoding formulas and intersects the allowed decoder outputs. The counts are 3,771 intervals, 18,646 reachable words across the cases and 17,476 no-overflow interval pairs.

The final line is `PASS`. The [source](paper.tex) builds with pdfLaTeX and the AMS packages. Selecting d much larger than in the examples makes the exact tree grow rapidly.

### Authorship and review

GitHub user **dIHlHIb**. The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. No human expert or journal has reviewed this work.

The original text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code, tests and original machine-readable data are licensed under MIT. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

## Partial Lean proof

Lean proves **both clauses of Theorem 1** for all positive k and d, with arbitrary changes between successive words. The upper bound holds even below the construction threshold. Lean also verifies the 46-word example and the answers to both questions. The stricter packing estimate, high-rate and cyclic codes, efficient algorithms and addition result in §§5–7 remain paper proofs. A separate Lean development in [three-extra-bits](three-extra-bits/STATUS.md) proves all eight maxima of the second paper, using native evaluation for the finite checks.

Run `sh check.sh` here with Python 3 and Lean 4.19.0. Set `LEAN` if the executable is outside PATH. See [STATUS.md](STATUS.md) for the statement comparison, limits and [axiom reports](lean/AXIOMS.txt). Some proofs rely on native evaluation. The guide names every affected theorem.
