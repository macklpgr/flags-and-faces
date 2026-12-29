# Bárány's question on flags and faces of polytopes: dimensions five and six

[Hexagon 2612.10434](https://hexagonmath.org/2612.10434) · [interactive page](https://onlytheorems.com/paper/flags-and-faces)

A complete flag of a convex polytope of dimension d is a chain of faces, one of each dimension 0, 1, …, d−1. Let F be the number of complete flags and N the number of nonempty faces, including the polytope itself. Bárány asked whether F ≤ C·N, where C depends only on d.

This was known for d ≤ 4. The paper proves it for d = 5 and d = 6.

> **Dimension five.** F ≤ 432·f₂, where f₂ is the number of polygonal faces, and F < 204·N.
>
> **Dimension six.** F ≤ 10¹⁷·N.

**The question stays open for every d ≥ 7.** There the paper proves weaker bounds:

- d = 7: F = O(N^(4/3)). Up to a constant factor F is the number of incident pairs of a polygon and a three-dimensional face.
- every fixed d ≥ 3: F = O(N^c) with an explicit c < 2, for example 28/19 for d = 8 and 3/2 for d = 9. The number of faces of one middle dimension can take the place of N.
- a similar bound, with a larger exponent below 2, for finite graded lattices of rank at least 4 in which every interval of rank two has exactly two inner elements.

The proof in dimension six rests on an inequality for five-polytopes: any set of polygonal faces is at most four times as large as the set of their edges. The paper proves it twice: once with the [hard Lefschetz theorem for nonrational polytopes](https://arxiv.org/abs/math/0112087) of Kalle Karu, and once from first principles, in Appendix A.

Earlier work: Andriy Bondarenko and Daria Poliakova ([arXiv:2612.40105](https://arxiv.org/abs/2612.40105)) record the linear bound for d ≤ 4, prove F = O(N^(4/3)) for d = 5 and a bound of order N⁴ for all d, and mention that their method can give N².

The paper: [PDF](paper/main.pdf), [source](paper/main.tex).

**Changes in version 1.1.0.** The constant in dimension six went down from 10²¹ to 10¹⁷ through a shorter proof, an elementary proof of the inequality for five-polytopes was added, so that dimension six no longer depends on Karu's theorem, and Lean now checks the theorem in dimension six assuming the inequality f₂ ≤ 4·f₁ for five-polytopes, with a larger constant.

## What is checked by computer, and what is not

| statement | Lean |
|---|---|
| d = 5, F ≤ 432·f₂ | yes: `Barany.five_intrinsic` |
| d = 5, F < 204·N, and the version for manifolds | no |
| polygons and edges of five-polytopes | no |
| **d = 6**, F ≤ 10¹⁷·N | **no**. Lean proves F ≤ 8.98·10¹⁸·N assuming f₂ ≤ 4·f₁ for five-polytopes, see below |
| d = 7 | no |
| every d, by one middle face number (Theorem 5) | yes: `Barany.single_rank_intrinsic`, `Barany.sign_power` |
| lattices (Theorem 6) and the consequence for polytopes | yes: `Wider.power`, `Barany.subquadratic` |

### Dimension six in Lean

**Lean checks the theorem in dimension six for real six-polytopes assuming the inequality for five-polytopes, with the constant 8.98·10¹⁸.** The paper's sharper constant 10¹⁷ and the inequality for five-polytopes itself are proved on paper only, the inequality twice: with Karu's theorem and in Appendix A. So dimension six is not fully verified in Lean.

The main statement is `SixFlags.six_of_configuration`. Here a polytope is the convex hull of a finite set of points of affine dimension six in a finite-dimensional real normed space, F counts chains of its nonempty proper convex extreme subsets of dimensions 0, …, 5, and N counts its nonempty convex extreme subsets.

- **Assumed:** `SixFlags.Cubic.ConfigurationBound`, which says f₂ ≤ 4·f₁ for every five-polytope. This is the case of the paper's inequality |U| ≤ 4·|∂U| in which U is the set of all polygons. In Lean it is stated for finitely many vectors that span a real space of dimension six, lie on an affine hyperplane h = 1 and are all exposed: the exposed subsets whose span has dimension 3 (the polygons) number at most four times those whose span has dimension 2 (the edges). There is no other assumption.
- **Proved:** F ≤ 8,978,450,801,040,000,000·N for every six-polytope.

Two statements need no assumption at all:

- `SixFlags.six_residual`: F ≤ C·B with the same C and B = max(N, f₂ + ⌈[f₀₃ − 4f₀₂]₊/6⌉, f₃ + ⌈[f₂₅ − 4f₃₅]₊/6⌉). The inequality for five-polytopes, applied to vertex figures and to facets, makes B = N.
- `SixFlags.six_intrinsic`: F ≤ 144·f₂₃, where f₂₃ is the number of pairs of a polygon and a three-dimensional face containing it.

Everything else is derived in Lean from the actual face lattice: Euler's formula for its intervals, the planar counts, the counts of defects, the form of the exact cells, the local contradiction and the count of moves. The formal proof follows a variant of Sections 4 and 5 of the paper. It counts the defects of a cell differently and uses five moves instead of four, which explains the larger constant.

### Building

`lean/` was built from scratch on 28 December 2026 with Lean 4.37.1 and Mathlib v4.37.1, using compiled Mathlib files: each of the 74 modules was compiled with `lean -o` in import order ([log](lean/build-log.txt)), and all 74 were then replayed in Lean's kernel with `leanchecker`, without errors ([log](lean/replay.log)). We did not use `lake build`: on this project it printed many millions of warnings about Mathlib's module system and stopped with a stack overflow. To build it yourself:

```sh
cd lean
lake exe cache get
./build.sh
```

`Audit.lean` prints the main statements and the axioms behind them. They are `propext`, `Classical.choice` and `Quot.sound`, the standard three ([output](lean/audit-output.txt)).

## Tests

The programs in `check/` test the text of the paper on small cases, in exact arithmetic. They need only Python 3.8 or later and take less than a minute.

- `counts.py`: the identities and inequalities behind the bounds, on 14 polytopes of dimension five, 24 of dimension six and 8 of dimension seven
- `stress.py`: the linear map in Lemma 9, for five-polytopes, is onto, on 15 examples
- `cells.py`: the finite combinatorics at the end of the proof in dimension six, and the constants
- `positivity.py`: the three lemmas of Appendix A, on the 140 vertex links of 12 five-polytopes

`sh check/all.sh` runs them and compares the result with `check/output.txt`. They do not replace the proofs.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra, in Codex, found the theorems and the proofs and wrote the first drafts and the Lean files. Claude Opus 5.6 merged the drafts into this paper, derived the proofs again line by line, worked out the constant in dimension six and wrote the tests. For version 1.1.0 GPT-6.3 Astra found the shorter count and the elementary proof in Appendix A and wrote the new Lean files for dimension six. Claude Opus 5.6 checked and wrote up both, reduced the last step of the paper from five moves to four (the Lean proof keeps five), rebuilt the Lean files and checked that the formal statements say what the paper says. A separate session of Claude Opus 5.6 read version 1 of the proof in dimension six and found no gap.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
