import Six.Polygons

/-!
# A chosen family of polygons

Restrict the readout to the triangles of the chosen polygons. Each
old edge contributes a single parameter space, shared by every selected
polygon containing it. Each polygon retains all its spokes and its own
alternating dependency.
-/

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
namespace Spokes

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)

open Chambers in
theorem readout_surjective [FiniteDimensional ℝ E] : Function.Surjective (readout r) := by
  obtain ⟨A,V⟩ := valid_exists r
  obtain ⟨h,q,coarse,hp,hl⟩ := coarse_exists r
  apply onto r
  apply of_triples r
  apply triples_of_geometry (r := r) (A := A.relabel (labels g)) (h := h ∘ labels g)
  apply V.actual.geometry (A.unit_relabel (labels g) V.unit) hp hl
  intro v
  obtain ⟨D⟩ := V.link coarse v.val v.property (vertex_active V v)
  exact ⟨Trace.Shell.Link.relabel (A := A) (h := h) (labels g) (.inl (.inl v)) D⟩

namespace Selected
open Cubic (place)
variable (U : Finset (Fan.P g))

def edges := (univ : Finset (Fan.O g)).filter fun a => ∃ p ∈ U, a.val ≤ p.val

abbrev Triangles := {t : Triangle g // t.1 ∈ U}
abbrev Radii := {s : Radial g // s.1 ∈ U}

abbrev Outer := ∀ e : ↥(edges U), ↥(outer r e.val).ker
abbrev Inner := ∀ s : Radii U, ↥(inner r s.val).ker

def output : Outer r U × Inner r U →ₗ[ℝ] (Triangles U → ℝ) where
  toFun w t :=
    (w.1 ⟨t.val.2.val,mem_filter.mpr ⟨mem_univ _,t.val.1,t.property,t.val.2.property⟩⟩).val
      (place r (show t.val.1.val ≤ ⊤ from le_top)) +
    (w.2 ⟨src t.val,t.property⟩).val (place r (dst t.val).2.property) +
    (w.2 ⟨dst t.val,t.property⟩).val (place r (src t.val).2.property)
  map_add' u v := by ext; simp; ring
  map_smul' c u := by ext; simp; ring

/-- Extend the prescribed triangle values by zero, solve once on the
whole polytope, and discard all parameters outside the family. -/
theorem output_surjective (surj : Function.Surjective (readout r)) :
    Function.Surjective (output r U) := by
  intro w
  obtain ⟨f,hf⟩ := surj (fun t => if ht : t.1 ∈ U then w ⟨t,ht⟩ else 0)
  refine ⟨(fun e => f.1 e.val,fun s => f.2 s.val),funext fun t => ?_⟩
  have eq := congrFun hf t.val
  rw [dite_eq_left t.property] at eq
  exact eq

theorem count : Fintype.card (Triangles U) = Fintype.card (Radii U) := by
  unfold Triangles Radii Triangle Radial
  rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter,
    Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ U
  · simp [h,Fintype.card_subtype]
    exact (Fan.polygon_size g p).symm
  simp [h]

def scaleOn (q : InnerParams r) : (↥U → ℝ) →ₗ[ℝ] Outer r U × Inner r U where
  toFun c := (0,fun s => c ⟨s.val.1,s.property⟩ • q s.val)
  map_add' c d := by ext <;> simp [add_smul]
  map_smul' a c := by ext <;> simp [mul_smul]

variable [FiniteDimensional ℝ E]

theorem dependencies : U.card ≤ finrank ℝ (output r U).ker := by
  obtain ⟨q,zero,nz⟩ := dependence r
  have h (c : ↥U → ℝ) : scaleOn r U q c ∈ (output r U).ker := by
    apply LinearMap.mem_ker.mpr
    ext t
    let a := c ⟨t.val.1,t.property⟩
    change (0 : Dual ℝ (Sweep.plane r ⊤)) (place r (show t.val.1.val ≤ ⊤ from le_top)) +
      (a • (q (src t.val)).val) (place r (dst t.val).2.property) +
      (a • (q (dst t.val)).val) (place r (src t.val).2.property) = 0
    rw [LinearMap.zero_apply,zero_add,LinearMap.smul_apply,LinearMap.smul_apply,
      ← smul_add,zero,smul_zero]
  let A := (scaleOn r U q).codRestrict (output r U).ker h
  have inj : Function.Injective A := by
    intro c d eq
    funext p
    obtain ⟨x,n⟩ := nz p.val
    let s : Radii U := ⟨⟨p.val,x⟩,p.property⟩
    have t : c p • q s.val = d p • q s.val :=
      congrArg (fun v : ↥(output r U).ker => v.val.2 s) eq
    exact smul_left_injective ℝ (M := ↥(inner r s.val).ker) (m := q s.val) n t
  have : Module.Finite ℝ ↥(output r U).ker :=
    FiniteDimensional.finiteDimensional_submodule (K:=ℝ) (V:=Outer r U × Inner r U) (output r U).ker
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at bound
  exact bound

theorem outer_rank : finrank ℝ (Outer r U) = 4 * (edges U).card := by
  have : ∀ i : ↥(edges U), Module.Free ℝ ↥(outer r i.val).ker :=
    fun i => Module.Free.of_divisionRing ℝ ↥(outer r i.val).ker
  unfold Outer
  rw [finrank_pi_fintype]
  simp [outer_width,mul_comm]

theorem inner_rank : finrank ℝ (Inner r U) = Fintype.card (Radii U) := by
  have : ∀ i : Radii U, Module.Free ℝ ↥(inner r i.val).ker :=
    fun i => Module.Free.of_divisionRing ℝ ↥(inner r i.val).ker
  unfold Inner
  rw [finrank_pi_fintype]
  simp [inner_width]

include r in
theorem bound : U.card ≤ 4 * (edges U).card := by
  have : Module.Free ℝ (Outer r U) := Module.Free.of_divisionRing ℝ (Outer r U)
  have : Module.Free ℝ (Inner r U) := Module.Free.of_divisionRing ℝ (Inner r U)
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=ℝ)
    (V:=Outer r U × Inner r U) (V₂:=Triangles U → ℝ) (output r U)
  rw [LinearMap.range_eq_top.mpr (output_surjective r U (readout_surjective r)),finrank_top,
    finrank_pi,finrank_prod,inner_rank,outer_rank,count] at eq
  have h := dependencies r U
  omega

end Selected
end Spokes

open Kalai.Hull

/-- For every family of polygons of a real five-polytope, count each
edge of the family once, even when several selected polygons share it. -/
theorem selected_polygons
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V}
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 5)
    (U : Finset {s : Faces P // faceRank s = 3}) :
    U.card ≤ 4 * Nat.card {a : Faces P // faceRank a = 2 ∧ ∃ p ∈ U, a ≤ p.val} := by
  obtain ⟨W,rfl⟩ := poly
  have nonempty : W.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,coe_empty,convexHull_empty] at dim
    have e : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (Set.empty_subset _))
    rw [e,AffineSubspace.direction_bot,finrank_bot] at dim
    omega
  obtain ⟨i,hi⟩ := nonempty
  let p := fun j : ↥W => j.val
  have eq : Set.range p = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨j,rfl⟩; exact j.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  revert U
  rw [← eq] at dim ⊢
  intro U
  have hr : Exposed.rank (Exposed.lift p) ⊤ = 6 := by
    rw [Barany.rank_lift_intrinsic p ⟨i,hi⟩,dim]
  let L := Exposed.Face (Exposed.lift p)
  let g : Grading L 6 := Exposed.grading _ hr
  let S := (facesEquiv p).symm
  have rk (x : L) : faceRank (S x) = g.rk x := faceRank_lift p x
  let e : Fan.P g ≃ {s : Faces (convexHull ℝ (Set.range p)) // faceRank s = 3} :=
    Equiv.subtypeEquiv S.toEquiv (fun x => by change _ ↔ faceRank (S x) = 3; rw [rk])
  let A := U.map e.symm.toEmbedding
  let B := Spokes.Selected.edges A
  have k : A.card ≤ 4 * B.card := Spokes.Selected.bound (Exposed.realization _ hr) A
  have m : A.card = U.card := card_map _
  rw [m] at k
  refine k.trans (Nat.mul_le_mul_left _ ?_)
  let : Fintype (Faces (convexHull ℝ (Set.range p))) := Fintype.ofEquiv L S.toEquiv
  have hit (a : ↥B) : faceRank (S a.val.val) = 2 ∧ ∃ y ∈ U, S a.val.val ≤ y.val := by
    obtain ⟨x,hx,le⟩ := (mem_filter.mp a.property).2
    obtain ⟨y,hy,yx⟩ := mem_map.mp hx
    change e.symm y = x at yx
    have ex : e x = y := by rw [← yx,e.apply_symm_apply]
    refine ⟨(rk _).trans a.val.property,y,hy,?_⟩
    rw [← ex]
    exact S.monotone le
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun a : ↥B => ⟨S a.val.val,hit a⟩)
    (fun _ _ h => Subtype.ext (Subtype.ext (S.injective (congrArg Subtype.val h))))

end SixFlags
