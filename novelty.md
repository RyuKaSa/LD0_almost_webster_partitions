# Novelty

**Status:** no earlier proof found.

This is not a claim that the result is new. It means that the searches below found no earlier proof.

## Search 1 (23 December 2026, before and directly after the proof)

- The source paper (the question is open there) and the 8 works that cite it (OpenAlex).
- Full text of these public repositories: n1stal/conjecture-lab, lefttosolve2/open-math-agents, google-deepmind/formal-conjectures,
  google-deepmind/formal-papers-2020.
- The Palomar registry (data API), and web searches in the language of number theory and of production scheduling.

Only google-deepmind/formal-papers-2020 has the paper. It proves the numbered theorems of the paper in Lean. Its README says that the remarks on
rational densities and on k sequences are not included.

## Search 2 (23 December 2026, after the proof, from 10:38 UTC)

- Full text of the-omega-institute/trureturing (120,340 files, version of 23 December 2026) and 1337isnot1337/solved-conjectures (17,840 files, version of
  22 December 2026): the arXiv number, the DOI, the title words, the author, the formula, "just-in-time", "apportionment", "earliest due date" and "Beatty". No match for this problem.
- The citing works again: the same 8 works, no new work.
- The literature on just-in-time sequencing (Kubiak, Steiner and Yeomans, Inman and Bulfin): abstracts, surveys and extracts. No bound on the distance from
  the ideal position was seen.

## Search 3 (23 December 2026, by Claude, when this repo was made)

- GitHub code search and issue search for the arXiv number, the DOI and "Webster sequence(s)"; arXiv search for "Webster sequences" and "almost Webster";
  the citing works in OpenAlex (8) and Semantic Scholar (6). No earlier proof found.
- google-deepmind/formal-papers-2020, file `Extensions.lean` (README and theorem statements read): it has results outside the hypotheses β < 1/2 and α < γ, but only
  about the sequences of the paper's Algorithm 2.3. It does not treat rational densities, a different construction, or k sequences.

## Related work that does not contain the result

- **Inman and Bulfin (1991):** the same order rule ("earliest due date"), for a different objective (sum of the squared errors).
- **Tijdeman (1980); Holroyd and Propp; Angel, Holroyd, Martin and Propp ([arXiv:0910.1077](https://arxiv.org/abs/0910.1077)):** partitions for all densities in which the *number of terms*
  up to m has an error of at most 1. This is a different condition. Li's Remark 2.8 says that a small error of the counts does not give a small error of the positions.

## Limits

- W. Kubiak, *Proportional Optimization and Fairness* (Springer, 2009), was not read (no access). In general, the search was online only: an earlier proof that is not digitized can be missed. The bound ⌊k/2⌋ with no exact sequence (theorems 4 and 5) could be there or in other
  scheduling literature. The answer to Li's question (theorem 1, one exact sequence) is less probable there.
- MathSciNet and zbMATH were not searched (no access). GitHub issues and pull requests were searched only by keyword.
- The proof is short. An expert may know it, or it may be in a paper in other words.

## Further checks

- [ ] Ask the author of the question (Xiaomin Li)
- [ ] Look in Kubiak's book for a bound on the distance from the ideal position
