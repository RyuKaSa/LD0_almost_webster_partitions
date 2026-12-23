# Almost Webster partitions: the problem

_The text below was written by Claude Opus 5.6 and is copied without change from the original attempt._

## The problem

For a density d with 0 < d ≤ 1, the **Webster sequence** of d has the terms w(n) = ⌈(n − 1/2)/d⌉, n = 1, 2, 3, …
These are the ideal positions of a product with the rate d on a production line, or of the seats of a party with the vote share d
(Webster / Sainte-Laguë method).

Take densities with the sum 1. Their exact Webster sequences usually do not divide the positive integers between them: some positions
are used more than one time, and others are empty. How far must the terms move to give a partition?

## Known before this attempt

X. Li, *Webster sequences, apportionment problems, and just-in-time sequencing* ([arXiv:2006.16237v4](https://arxiv.org/abs/2006.16237), Discrete Applied Mathematics 306 (2022), 52-69):

- **Theorem 2.2:** if α, β, γ are irrational, α + β + γ = 1, β < 1/2 and α < γ, then there is a partition into the exact sequence of α and two
  sequences with an error of at most 1.
- **Rational densities (Section 8, open question):** an approximation argument gives an error of at most 2. The paper asks if the error 1 is possible. For
  (7/20, 3/20, 1/2), the paper's algorithm does not give it.
- **Weaker hypotheses (Section 8):** the algorithm can fail if β > 1/2 or α > γ. The paper says that a different construction may work.
- **k sequences (Section 8):** the paper gives a lower bound for the error, but no upper bound.

## The theorems

1. **Main theorem.** Let α, β, γ > 0, α + β + γ = 1 and α < 1/2 (rational, irrational or mixed). Then there is a partition into the exact Webster sequence of α
   and two sequences with an error of at most 1.
2. **The limit 1/2 is sharp.** For (1/2, 1/4, 1/4) there is no such partition.
3. **k sequences, sequence x exact.** The error E is possible if 2E(1 − d_x) > k − 2.
4. **k sequences, no exact sequence.** The error ⌊k/2⌋ is always possible.
5. **Best possible.** For k equal densities 1/k, an error smaller than ⌊k/2⌋ is not possible.

Theorem 1 answers the question on rational densities. It also removes the hypotheses β < 1/2 and α < γ. At most one of three densities is 1/2 or more,
so at least two of the three sequences can be the exact one.

## Why it is useful

- On a production line and in an election, the densities are always rational (units divided by total units). Li's theorem with the error 1 did not
  include these cases.
- The rule is simple and fast: sort the units, then fill the free positions. See [HOW-TO-USE.md](HOW-TO-USE.md).
- The bound ⌊k/2⌋ depends only on the number of products, not on the demands.
