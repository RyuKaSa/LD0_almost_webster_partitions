# Verification

Three separate levels. A higher level does not replace a lower level.

## Level 1: Lean kernel

- **Status:** passed, 2026-12-23.
- **Command:** `lean proof/Proof.lean` with Lean 4.29.0, core library only. No errors, no warnings. Run two times: in the original session (x86_64 Linux), and again for this repo (arm64 macOS, about 3 s).
- **Output:** 8 lines, one for each final theorem, all with `[propext, Classical.choice, Quot.sound]`. These are the three standard axioms of Lean.
- **Replay:** `leanchecker Proof` and `leanchecker --fresh Proof` both passed, on both systems.
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.

## Level 2: statement fidelity (Claude, AI review)

- **Status:** passed with notes, 2026-12-23.
- **Compared with:** X. Li, arXiv:2006.16237v4 (text of the full PDF, 27 pages): the definition of the Webster sequence, Theorem 2.2 and Section 8.
- **Matches:** the sequence ⌈(n − 1/2)/α⌉; the partition of the positive integers; the exact sequence for α; the errors in {−1, 0, 1} for β and γ.
- **Stronger than the question:** the hypotheses of Theorem 2.2 (β < 1/2, α < γ) give α < 1/2. The Lean theorem needs only α < 1/2.
- **Note 1:** the original session read only extracts of the paper. For this repo, Claude compared the statements with the text of the PDF: Definition 2.1 and Theorem 2.2 (p. 6),
  Section 8 (pp. 23-24). They match. The question on rational densities (p. 24) is: "One can ask if one can obtain perturbation errors at most 1 in the case of rational densities".
- **Note 2:** Section 8 says that errors of at least ⌈k/2⌉ are necessary for k sequences, because of k equal densities. For odd k this does not agree with our theorem 4,
  which gives ⌊k/2⌋. Example: for k = 3 and equal densities, all first terms are 2, and 1, 2, 3 is a solution with the error 1. So the remark is correct for
  even k, and ⌊k/2⌋ is the correct value for odd k. This does not change the theorems of the paper.
  The PDF (p. 24) has this remark as described here.
- **Note 3 (what is not in Lean):** the Lean theorems say that a partition of all positive integers *exists*. They do not say that the sorting rule of
  [HOW-TO-USE.md](HOW-TO-USE.md) gives it, or that it repeats with the period D. The paper's motivation is a finite sequence 1, …, D with d_i terms for each product.
  This follows from the proof in [solution.md](solution.md): exactly d_i ideal positions of product i are ≤ D, so the number of jobs and the number of free slots up to D are equal,
  and the rule fills each period separately. `partition.py` also checks it for each input.
- **Limits of this review:** it was done by the same AI model (Claude Opus 5.6) that wrote the proof. It does not replace level 3.

### Second AI review (Claude Opus 5.6, 2026-12-31)

RyuKaSa left the review of this theorem to Claude. This is a second AI review in a new session. It is not a human review.

- **Lean:** the file compiles again with the same 8 lines of output, and `leanchecker Proof` passes. The file is identical to the original one.
- **Statement:** all input definitions and all final theorems were read next to the text of arXiv:2006.16237v4: Definition 2.1, Theorem 2.2 and Section 8. They match. `IsWebster` is equation (2.2), `Within 1` is equation (2.3), and `webster_three` keeps α exact, as in Theorem 2.2.
- **Written proof:** the two inequalities in [solution.md](solution.md) were derived again step by step. They are correct.
- **New numerical test** (written from the definitions, exact integers, not using the programs of this repo; the script is not in the repo): the sorting rule has an error of at most 1 for all 44,550 rational triples with denominator ≤ 90, α < 1/2 and β ≤ γ. 660,574 random k-tuples (2 ≤ k ≤ 9) agree with theorems 3 and 4. For (1/2, 1/4, 1/4) there is no solution with the error 1 on one period.
- **Notes 2 and 3:** both are correct. In note 2, the paper says that perturbations of ⌈k/2⌉ are necessary for k equal densities. For odd k this is one too many: the error ⌊k/2⌋ is reached for k = 1 to 11 in the test.

## Numerical checks (independent of the proof)

All were run again for this repo (arm64 macOS), with the same results.

- `webster.c`: a matching algorithm that does not use the rule. It agrees with the theorem for all 180,960 rational triples with denominator ≤ 130.
- `ksweb.c`: 4,000,000 random k-tuples (k ≤ 8), no violation of theorems 3 and 4.
- `partition.py`: 60,000 random inputs (k ≤ 7), no error above the guaranteed error. (The test script is not in the repo.)
- `tie.c`: the other rule for ties, 268,320 triples, no failure.

## Level 3: human review (RyuKaSa)

- **Status:** not done. RyuKaSa left this review to Claude (see "Second AI review" above).
- **To read:** `proof/Proof.lean` lines 1-62 (input) and the output lines in the table of [solution.md](solution.md), next to Definition 2.1 and Theorem 2.2 (p. 6) and Section 8 (pp. 23-24) of the paper. Also judge notes 2 and 3.
- **Expert review:** not yet.
