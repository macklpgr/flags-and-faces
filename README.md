# Bárány's question on flags and faces of polytopes: dimensions five and six

A complete flag of a convex polytope of dimension d is a chain of faces, one of each dimension 0, 1, …, d−1. Let F be the number of complete flags and N the number of nonempty faces, including the polytope itself. Bárány asked whether F ≤ C·N, where C depends only on d.

This was known for d ≤ 4. The paper proves it for d = 5 and d = 6.

> **Dimension five.** F ≤ 432·f₂, where f₂ is the number of polygonal faces, and F < 204·N.
>
> **Dimension six.** F ≤ 10²¹·N.

**The question stays open for every d ≥ 7.** There the paper proves weaker bounds:

- d = 7: F = O(N^(4/3)). Up to a constant factor F is the number of incident pairs of a polygon and a three-dimensional face.
- every fixed d ≥ 3: F = O(N^c) with an explicit c < 2, for example 28/19 for d = 8 and 3/2 for d = 9. The number of faces of one middle dimension can take the place of N.
- a similar bound, with a larger exponent below 2, for finite graded lattices of rank at least 4 in which every interval of rank two has exactly two inner elements.

The proof in dimension six rests on an inequality for five-polytopes: any set of polygonal faces is at most four times as large as the set of their edges. This uses the [hard Lefschetz theorem for nonrational polytopes](https://arxiv.org/abs/math/0112087) of Kalle Karu.

Earlier work: Andriy Bondarenko and Daria Poliakova ([arXiv:2612.40105](https://arxiv.org/abs/2612.40105)) record the linear bound for d ≤ 4, prove F = O(N^(4/3)) for d = 5 and a bound of order N⁴ for all d, and mention that their method can give N².

The paper: [PDF](paper/main.pdf), [source](paper/main.tex).

## What is checked by computer, and what is not

| statement | Lean |
|---|---|
| d = 5, F ≤ 432·f₂ | yes: `Barany.five_intrinsic` |
| d = 5, F < 204·N, and the version for manifolds | no |
| polygons and edges of five-polytopes | no |
| **d = 6** | **no** |
| d = 7 | no |
| every d, by one middle face number (Theorem 5) | yes: `Barany.single_rank_intrinsic`, `Barany.sign_power` |
| lattices (Theorem 6) and the consequence for polytopes | yes: `Wider.power`, `Barany.subquadratic` |

The proof in dimension six is ordinary mathematics and depends on Karu's published theorem.

`lean/` was built from scratch on 28 December 2026 with Lean 4.37.1 and Mathlib v4.37.1 (5,049 jobs, using compiled Mathlib files). The 36 modules of the proof were then replayed in Lean's kernel with `leanchecker`, without errors ([log](lean/replay.log)). To build it yourself:

```sh
cd lean
lake exe cache get
lake build
```

`Audit.lean` prints the main statements and the axioms behind them. They are `propext`, `Classical.choice` and `Quot.sound`, the standard three ([output](lean/audit-output.txt)).

## Tests

The programs in `check/` test the text of the paper on small cases, in exact arithmetic. They need only Python 3.8 or later and take a few seconds.

- `counts.py`: the identities and inequalities behind the bounds on 14 polytopes of dimension five, 24 of dimension six and 8 of dimension seven
- `stress.py`: the linear system in the proof for five-polytopes has only the zero solution, on 15 examples
- `cells.py`: the finite combinatorics at the end of the proof in dimension six, and the constant

`sh check/all.sh` runs them and compares the result with `check/output.txt`. They do not replace the proofs.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra, in Codex, found the theorems and the proofs and wrote the first drafts and the Lean files. Claude Opus 5.6 merged the drafts into this paper, derived the proofs again line by line, worked out the constant in dimension six and wrote the tests. A separate session of Claude Opus 5.6 read the proof in dimension six and found no gap.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
