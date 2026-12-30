# Bárány's question on flags and faces of polytopes: dimensions five and six

[Hexagon 2612.10434](https://hexagonmath.org/2612.10434) · [interactive page](https://onlytheorems.com/paper/flags-and-faces)

A complete flag of a convex polytope of dimension d is a chain of faces, one of each dimension 0, 1, …, d−1. Let F be the number of complete flags and N the number of nonempty faces, including the polytope itself. Bárány asked whether F ≤ C·N, where C depends only on d.

This was known for d ≤ 4. The paper proves it for d = 5 and d = 6.

> **Dimension five.** F ≤ 432·f₂, where f₂ is the number of polygonal faces, and F < 204·N.
>
> **Dimension six.** F ≤ 10¹⁷·N.

**The question stays open for every d ≥ 7.** There the paper proves weaker bounds:

- d = 7: F = O(N^(4/3)). Up to a constant factor F is the number of incident pairs of a polygon and a three-dimensional face. The [follow-up paper](https://github.com/macklpgr/seven-sixths-flags) improves the exponent to 7/6.
- every fixed d ≥ 3: F = O(N^c) with an explicit c < 2, for example 28/19 for d = 8 and 3/2 for d = 9. The number of faces of one middle dimension can take the place of N.
- a similar bound, with a larger exponent below 2, for finite graded lattices of rank at least 4 in which every interval of rank two has exactly two inner elements.

The proof in dimension six rests on an inequality for five-polytopes: any set of polygonal faces is at most four times as large as the set of their edges. The paper proves it twice: once with the [hard Lefschetz theorem for nonrational polytopes](https://arxiv.org/abs/math/0112087) of Kalle Karu, and once from first principles, in Appendix A.

Earlier work: Andriy Bondarenko and Daria Poliakova ([arXiv:2612.40105](https://arxiv.org/abs/2612.40105)) record the linear bound for d ≤ 4, prove F = O(N^(4/3)) for d = 5 and a bound of order N⁴ for all d, and mention that their method can give N².

The paper: [PDF](paper/main.pdf), [source](paper/main.tex).

**Version 1.3.0.** Lean proves the polygon inequality for every set of polygons. This completes the proof of F ≤ 10¹⁷·N for every real six-polytope.

**Version 1.2.0.** Lean proved both five-dimensional flag bounds and reduced the six-dimensional theorem to the all-polygons case of the inequality.

**Version 1.1.0.** The paper lowered the six-dimensional constant from 10²¹ to 10¹⁷ and added the elementary proof in Appendix A. The first Lean proof in dimension six had the same hypothesis and used a larger constant.

## What Lean checks

| Statement | Verification |
|---|---|
| d = 5, F ≤ 432f₂ | `Barany.five_intrinsic` |
| d = 5, F < 204N | [`Barany.five_sharp`](lean/Five/Sharp.lean) |
| d = 5, any set U of polygons, \|U\| ≤ 4\|∂U\| | [`SixFlags.selected_polygons`](lean/Six/SelectedPolygons.lean) |
| d = 6, F ≤ 10¹⁷N | [`SixFlags.six_of_five_polygons`](lean/Six/Polygons.lean) |
| d = 6 with both local degrees ≤ 13 | [`SixFlags.six_of_local_degrees`](lean/Six/Degrees.lean) gives F ≤ 10¹⁷N directly |
| One middle face number (Theorem 5) | `Barany.single_rank_intrinsic`, `Barany.sign_power` |
| Lattices (Theorem 6) and the polytope consequence | `Wider.power`, `Barany.subquadratic` |

The manifold corollary and the dimension-seven estimate in this paper are proved in the text only.

### The polygon inequality

The Lean proof joins a new centre of each polygon to all its vertices. On an m-gon this gives m triangles and m spokes. Each old edge supplies four parameters, and each spoke supplies one. [The equations on the triangles](lean/Six/Spokes.lean) can take arbitrary prescribed values. To prove this, [a trace pairing](lean/Six/Trace.lean) represents the balanced tensors, [the vertex calculation](lean/Six/Index.lean) controls the kernel on the original vertex links, and [the centre calculation](lean/Six/Assembly.lean) makes the remaining contributions vanish.

For a family U extend the prescribed values by zero on all other triangles. Only the distinct edges ∂U and the spokes of U occur in the selected equations. Each polygon gives one independent way to vary its spoke parameters without changing the values. With s spokes, rank and nullity give s + |U| ≤ s + 4|∂U|. Taking all polygons gives [`SixFlags.five_polygons`](lean/Six/Polygons.lean).

### Dimension six

The statements concern finite convex hulls of affine dimension six in finite-dimensional real normed spaces. F counts flags of nonempty proper faces, one in each dimension from 0 through 5. N counts all nonempty faces, including the whole hull.

[`SixFlags.Cubic.configuration_iff`](lean/Six/Homogeneous.lean) identifies the hypothesis of `SixFlags.six_of_configuration` with the ordinary hull inequality `SixFlags.FivePolygons`. The lift sends each point p to (p,1). The linear rank of each lifted nonempty face is one greater than its affine dimension. The proof also goes back from height-one configurations to hulls. It allows redundant generators and hulls in a larger ambient space.

The four-move argument now gives the factor 10¹⁷. At a marked edge it suffices to test the figures at its two ends and the facets through it. Three consequences use no global five-dimensional inequality.

- `SixFlags.six_residual` gives F ≤ 10¹⁷ B, where B = max(N, f₂ + ⌈[f₀₃ − 4f₀₂]₊/6⌉, f₃ + ⌈[f₂₅ − 4f₃₅]₊/6⌉). Here fᵢⱼ counts incident pairs of faces of dimensions i and j. The polygon inequality applied to vertex figures and dually gives B = N.
- `SixFlags.six_intrinsic` gives F ≤ 144f₂₃ for every real six-polytope.
- If each edge belongs to at most 13 polygons and each four-face has at most 13 three-faces, Lean proves the two incidence estimates directly.

### Building

Use Lean 4.37.1 and the pinned Mathlib v4.37.1. To reproduce the release from a fresh checkout, run

```sh
cd lean
lake exe cache get
./build.sh
```

The [build](lean/build-log.txt) compiled all 111 project modules in import order with `lean -j1 -o`. The separate [kernel replay](lean/replay.log) with `leanchecker` covered the same 111 modules. [Audit.lean](lean/Audit.lean) prints the definitions, theorem statements and axiom dependencies. All 111 [axiom reports](lean/audit-output.txt) use only `propext`, `Classical.choice` and `Quot.sound`. An axiom report does not remove the hypotheses in the printed statement.

## Tests

The programs in `check/` test the text of the paper on small cases, in exact arithmetic. They need only Python 3.8 or later and take less than a minute.

- `counts.py`: the identities and inequalities behind the bounds, on 14 polytopes of dimension five, 24 of dimension six and 8 of dimension seven, plus two degree tests at 13 and 14
- `stress.py`: the linear map in Lemma 9, for five-polytopes, is onto, on 15 examples
- `cells.py`: the finite combinatorics at the end of the proof in dimension six, and the constants
- `positivity.py`: the three lemmas of Appendix A, on the 140 vertex links of 12 five-polytopes

`sh check/all.sh` runs them and compares the result with `check/output.txt`. They do not replace the proofs.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra, in Codex, found the theorems and the proofs and wrote the first drafts and the Lean files. Claude Opus 5.6 merged the drafts into this paper, derived the proofs again line by line, worked out the constant in dimension six and wrote the tests. For version 1.1.0 GPT-6.3 Astra found the shorter count and the elementary proof in Appendix A and wrote the new Lean files for dimension six. Claude Opus 5.6 checked and wrote up both, reduced the last step of the paper from five moves to four (the Lean proof then used five), rebuilt the Lean files and checked that the formal statements say what the paper says. A separate session of Claude Opus 5.6 read version 1 of the proof in dimension six and found no gap.

For version 1.2.0 Codex extended the Lean proofs, updated the manuscript and ran the tests. Separate Codex sessions checked the argument and challenged the new statements.

For version 1.3.0 Codex developed and formalised the proof with polygon centres, revised the manuscript and ran the checks. A separate Codex session checked the argument.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
