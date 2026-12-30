import Six.Polygon

/-! The polygon inequality for a chosen family, conditional on the cubic
coefficient equations. A triangle uses only the three columns indexed by
its sides. Restricting to the selected polygons therefore retains the
full rank on their triangles. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
    {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

namespace Cubic.Frame

/-- A set of triangles costs at most the total dimension of the parameter
spaces for any collection of columns containing all their sides. -/
theorem rank_on (s : Frame g) (r : g.Realization W) (c : s.coeffs r)
    (J : Finset s.I) (A : Finset s.T)
    (inc : ∀ t ∈ A, s.e t ∈ J ∧ s.f t ∈ J ∧ s.d t ∈ J) :
    A.card ≤ ∑ u ∈ J, (g.rk (s.parent u) - 2) := by
  let z : Frame g := {
    I := ↥J
    T := ↥A
    finiteI := inferInstance
    finiteT := inferInstance
    a := fun j => s.a j.val
    b := fun j => s.b j.val
    parent := fun j => s.parent j.val
    left := fun j => s.left j.val
    right := fun j => s.right j.val
    low := fun j => s.low j.val
    high := fun j => s.high j.val
    ne := fun j => s.ne j.val
    i := fun t => s.i t.val
    j := fun t => s.j t.val
    k := fun t => s.k t.val
    e := fun t => ⟨_,(inc t.val t.property).1⟩
    f := fun t => ⟨_,(inc t.val t.property).2.1⟩
    d := fun t => ⟨_,(inc t.val t.property).2.2⟩
    le1 := fun t => s.le1 t.val
    le2 := fun t => s.le2 t.val
    le3 := fun t => s.le3 t.val
    ends := fun t => s.ends t.val }
  have h : z.coeffs r := by
    intro w
    obtain ⟨u,l,hu,hl,hw⟩ := c (fun t => if ht : t ∈ A then w ⟨t,ht⟩ else 0)
    refine ⟨u,fun j : ↥J => l j.val,hu,fun j : ↥J => hl j.val,?_⟩
    intro t
    have ht := hw (t : ↥A).val
    rw [dite_eq_left t.property] at ht
    exact ht
  rw [← Fintype.card_coe,← sum_coe_sort]
  exact z.readout_rank r (z.onto r h)

end Cubic.Frame

namespace Fan
variable [Fintype L] (U : Finset (P g))

private def selected : E g → Prop
  | .inl a => ∃ p ∈ U, a.val ≤ p.val
  | .inr d => d.1 ∈ U

omit [Fintype L] in
private theorem spoke_selected (p : P g) (hp : p ∈ U) (v : V g)
    (vp : v.val ≤ p.val) (n : apex g p ≠ v) :
    selected U (spoke g p v vp n) := by
  unfold spoke
  split
  · exact ⟨p,hp,sup_le (apex_le g p) vp⟩
  exact hp

private theorem selected_triangles :
    (univ.filter (fun t : T g => t.1 ∈ U)).card =
      U.card + (univ.filter (fun d : D g => d.1 ∈ U)).card := by
  have eq : U.card = ∑ p : P g, if p ∈ U then 1 else 0 := by
    rw [← card_filter]
    simp
  rw [eq,card_filter,card_filter,Fintype.sum_sigma,Fintype.sum_sigma,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  by_cases h : p ∈ U
  · simpa [h] using polygon_triangles g p
  simp [h]

private theorem selected_columns :
    (∑ u ∈ univ.filter (selected U), (g.rk ((frame g).parent u) - 2)) =
      4 * ((univ : Finset (O g)).filter fun a => ∃ p ∈ U, a.val ≤ p.val).card +
      (univ.filter (fun d : D g => d.1 ∈ U)).card := by
  change (∑ u ∈ univ.filter (selected U), (g.rk (carrier g u) - 2)) = _
  rw [sum_filter,Fintype.sum_sum_type,card_filter,card_filter,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a _
    simp [selected,carrier,g.top]
  · apply sum_congr rfl
    intro d _
    simp [selected,carrier,d.1.property]

/-- The selected polygons of a fixed realization and the union of their
edges. Only the cubic equations for this realization are used. -/
theorem subset_of_coeffs (r : g.Realization W) (c : (frame g).coeffs r) :
    U.card ≤ 4 * ((univ : Finset (O g)).filter fun a => ∃ p ∈ U, a.val ≤ p.val).card := by
  have inc (t : T g) (ht : t ∈ univ.filter fun t : T g => t.1 ∈ U) :
      e g t ∈ univ.filter (selected U) ∧ f g t ∈ univ.filter (selected U) ∧
      h g t ∈ univ.filter (selected U) := by
    have hp := (mem_filter.mp ht).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,spoke_selected U _ hp _ _ _⟩,
      mem_filter.mpr ⟨mem_univ _,t.1,hp,t.2.property.1⟩,
      mem_filter.mpr ⟨mem_univ _,spoke_selected U _ hp _ _ _⟩⟩
  have h : (univ.filter (fun t : T g => t.1 ∈ U)).card ≤
      ∑ u ∈ univ.filter (selected U), (g.rk ((frame g).parent u) - 2) :=
    (frame g).rank_on r c _ _ inc
  rw [selected_triangles,selected_columns] at h
  exact Nat.le_of_add_le_add_right h

/-- For every family of polygons, at most four polygons per distinct
incident edge, assuming cubic surjectivity. -/
theorem subset_of_cubics (hl : CubicSurjectivity) (r : g.Realization W) (U : Finset (P g)) :
    U.card ≤ 4 * ((univ : Finset (O g)).filter fun a => ∃ p ∈ U, a.val ≤ p.val).card :=
  subset_of_coeffs U r (hl r)

end Fan
end SixFlags
