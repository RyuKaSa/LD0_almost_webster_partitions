# Almost Webster partitions: the solution

_The text below was written by Claude Opus 5.6 and is copied without change from the original attempt._

## The rule

Call the terms of the sequences that are not exact "jobs". The value w(n) is the ideal position of a job. The free slots are the positive integers that
the exact sequence does not use. **Put the K-th job (in the order of the ideal positions) in the K-th free slot.**
This is the classical "earliest due date" order (Inman and Bulfin, 1991). The new part is the bound on the distance.

## The proof for three sequences

Let A(m), B(m), C(m) be the number of terms ≤ m of the three Webster sequences. A(m) is mα rounded to the nearest integer:
mα − 1/2 < A(m) ≤ mα + 1/2. The same is true for B and C.

The job of rank K has its ideal position at the first m with B(m) + C(m) ≥ K. The free slot of rank K is the first m with m − A(m) ≥ K.
Thus all errors are at most 1 if, for each m:

1. B(m) + C(m) ≤ (m + 1) − A(m + 1), and
2. m − A(m) ≤ B(m + 1) + C(m + 1).

**Proof of 1.** B(m) + C(m) + A(m + 1) ≤ mβ + mγ + (m + 1)α + 3/2 = m + α + 3/2 < m + 2, because α < 1/2.
The left side is an integer, so it is at most m + 1.

**Proof of 2.** A(m) + B(m + 1) + C(m + 1) > mα + (m + 1)(1 − α) − 3/2 = m − α − 1/2 > m − 1. It is an integer, so it is at least m. ∎

The proof uses only the rounding rule. It does not use that the densities are irrational.

## k sequences

In the same proof, 3/2 becomes k/2 and the shift 1 becomes E. With one exact sequence this gives the condition 2E(1 − d_x) > k − 2.
With no exact sequence, E = ⌊k/2⌋ is sufficient.

## Why the bounds are sharp

- **(1/2, 1/4, 1/4):** the exact sequence is 1, 3, 5, … and the first terms of the other two are both 2. With the error 1, the two moved first terms are in
  {1, 2, 3}. The numbers 1 and 3 are not free, so both terms must be 2. This is not possible.
- **k equal densities:** all first terms are the same number. After the move, they are k different numbers in an interval of 2E + 1 numbers.
  So 2E + 1 ≥ k, and E ≥ ⌊k/2⌋.

## How to read the Lean file

You must read only the input and the output.

| Lines | Content |
|---|---|
| 1-62 | **Input:** header, `IsWebster` (36-37), `total` (40-42), `IsPartition` (48-52), `Within` (55-56), `triple` (59-62) |
| 780-786 | **Output, main theorem:** `webster_three` |
| 809-812 | **Output:** `half_is_sharp` |
| 689-695, 737-741 | **Output, k sequences:** `webster_one_exact`, `webster_all_perturbed` |
| 833-837 | **Output:** `floor_half_is_optimal` |
| 856-858, 875-878, 891-893 | **Output:** `webster_exists`, `webster_three_rational`, `paper_example` |
| 898-905 | **Output:** `#print axioms` |

- `IsWebster d w`: w(n) is the integer with (n − 1/2)/d ≤ w(n) < (n − 1/2)/d + 1 for each n ≥ 1. This is ⌈(n − 1/2)/d⌉.
- `IsPartition k s`: the k sequences are positive and strictly increasing, and each positive integer is a term of exactly one of them, one time.
- `Within E s w`: |s(n) − w(n)| ≤ E for each n ≥ 1, written without subtraction.
- `R` is any linearly ordered field, so rational, irrational and mixed densities are included.
- `webster_exists` and `webster_three_rational` show that the hypotheses can be true. Thus the theorems are not empty.

## Limits

- For α ≥ 1/2, some triples have a partition with the error 1 and others do not. The exact description of these triples is not known to us.
- Theorem 3 (one exact sequence) gives a sufficient condition for k > 3. We did not prove that it is necessary.
- The Lean file uses ⌈(n − 1/2)/d⌉. With the other rule for ties, ⌊(n − 1/2)/d⌋ + 1, a test of 268,320 triples also found no failure, but this is not in Lean.
