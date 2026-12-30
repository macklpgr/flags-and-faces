import Six.Homogeneous
import Six.Subset

/-! Ordinary hull statements for the local degree test and for the
conditional bound on a selected family of polygons. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Hull
namespace SixFlags
section Lattice
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

open ShadowCount in
/-- The degree in the vertex figure at v of the point corresponding
to an edge e counts exactly the polygons through e. -/
theorem degree_figure {v : L} (hv : g.rk v = 1) (e : Set.Ici v) :
    degree (figure hv) e = (above g 3 e.val).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨h,l⟩ := mem_filter.mp hx
    have r : g.rk x.val - 1 = 2 := cells_iff.mp h
    exact up_iff.mpr ⟨by omega,l⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  intro x hx
  obtain ⟨rx,ex⟩ := up_iff.mp hx
  refine ⟨⟨x,e.property.trans ex⟩,mem_filter.mpr ⟨cells_iff.mpr ?_,ex⟩,rfl⟩
  change g.rk x - 1 = 2
  omega

open ShadowCount in
theorem shadow_of_degrees (h : ∀ e : L, g.rk e = 2 → (above g 3 e).card ≤ 13) :
    (polyTable g).H ≤ 4*(polyTable g).L := by
  rw [← mass_H,← mass_L,mass,mass,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have rv := level_iff.mp hv
  have deg (e) (he : e ∈ cells (figure rv) 1) : degree (figure rv) e ≤ 13 := by
    have re : g.rk e.val - 1 = 1 := cells_iff.mp he
    rw [degree_figure]
    exact h e.val (by omega)
  have q := bounded_degree (figure rv) deg
  rw [figure_count,figure_count] at q
  exact q

end Lattice

section Hull
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Set V}

/-- Primal and dual degrees at edges of a six-polytope. -/
def LocalDegrees (P : Set V) : Prop :=
  (∀ e : Faces P, faceRank e = 2 →
      Nat.card {t : Faces P // faceRank t = 3 ∧ e ≤ t} ≤ 13) ∧
  (∀ d : Faces P, faceRank d = 5 →
      Nat.card {r : Faces P // faceRank r = 4 ∧ r ≤ d} ≤ 13)

private theorem at_rank {I : Type} [Fintype I] (p : I → V) {d : ℕ}
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range p))).direction = d) (hd : 0 < d) :
    (convexHull ℝ (Set.range p)).Nonempty ∧ Exposed.rank (Exposed.lift p) ⊤ = d+1 := by
  rcases isEmpty_or_nonempty I with em | hi
  · rw [Set.range_eq_empty,convexHull_empty] at dim
    have e : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (Set.empty_subset _))
    rw [e,AffineSubspace.direction_bot,finrank_bot] at dim
    omega
  obtain ⟨i⟩ := hi
  exact ⟨⟨p i,subset_convexHull ℝ _ (Set.mem_range_self _)⟩,
    by rw [Barany.rank_lift_intrinsic p i,dim]⟩

/-- In this class of six-polytopes no polygon inequality is assumed. -/
theorem six_of_local_degrees
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) (h : LocalDegrees P) :
    Nat.card (ProperFlags P 6) ≤ 10^17 * ordinaryCount P := by
  obtain ⟨W,rfl⟩ := poly
  let p := fun i : ↥W => i.val
  have eq : Set.range p = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← eq] at dim h ⊢
  obtain ⟨hn,hr⟩ := at_rank p dim (by decide)
  let L := Exposed.Face (Exposed.lift p)
  let g : Grading L 7 := Exposed.grading _ hr
  let S := (facesEquiv p).symm
  have rk (x : L) : faceRank (S x) = g.rk x := faceRank_lift p x
  have a (e : L) (re : g.rk e = 2) : (above g 3 e).card ≤ 13 := by
    have b := h.1 (S e) ((rk e).trans re)
    let t := Equiv.subtypeEquiv S.toEquiv
      (p:=fun x => x ∈ above g 3 e) (q:=fun y => faceRank y = 3 ∧ S e ≤ y)
      (fun x => by change _ ↔ faceRank (S x) = 3 ∧ S e ≤ S x; rw [up_iff,rk,S.le_iff_le])
    rw [← Nat.card_congr t,Nat.card_eq_fintype_card,Fintype.card_coe] at b
    exact b
  have b (e : Lᵒᵈ) (re : g.dual.rk e = 2) : (above g.dual 3 e).card ≤ 13 := by
    change 7 - g.rk (OrderDual.ofDual e) = 2 at re
    let d := OrderDual.ofDual e
    have rd : g.rk d = 5 := by unfold d; omega
    have u := h.2 (S d) ((rk d).trans rd)
    let t := Equiv.subtypeEquiv S.toEquiv
      (p:=fun x => x ∈ below g 4 d) (q:=fun y => faceRank y = 4 ∧ y ≤ S d)
      (fun x => by change _ ↔ faceRank (S x) = 4 ∧ S x ≤ S d; rw [down_iff,rk,S.le_iff_le])
    rw [← Nat.card_congr t,Nat.card_eq_fintype_card,Fintype.card_coe] at u
    have seteq : above g.dual 3 e = (below g 4 d : Finset L) := by
      ext x
      rw [up_iff]
      change (7 - g.rk (OrderDual.ofDual x) = 3 ∧ OrderDual.ofDual x ≤ d) ↔
        OrderDual.ofDual x ∈ below g 4 d
      rw [down_iff]
      exact and_congr_left fun _ => by omega
    rw [seteq]
    exact u
  refine le_trans (proper_le_flags p hn 6) ?_
  rw [Hull.flagCount_eq,Exposed.flagCount_eq _ hr,ordinary_eq p,Hull.faceCount_eq,
    Exposed.faceCount_eq]
  apply Local.flags_of_need (Exposed.realization _ hr) le_rfl
  · have s := shadow_of_degrees (g:=g) a
    have n := table_count g
    change Local.need g ≤ Fintype.card L - 1
    unfold Local.need
    omega
  · have s := shadow_of_degrees (g:=g.dual) b
    have n : (polyTable g.dual).faces.card ≤ Fintype.card L - 1 := table_count g.dual
    change Local.need g.dual ≤ Fintype.card L - 1
    unfold Local.need
    omega

/-- A chosen family of polygons in a real hull and its distinct incident
edges. In particular, the face counts do not refer to a triangulation. -/
theorem subset_intrinsic (hl : CubicSurjectivity)
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 5)
    (U : Finset {s : Faces P // faceRank s = 3}) :
    U.card ≤ 4 * Nat.card {a : Faces P // faceRank a = 2 ∧ ∃ p ∈ U, a ≤ p.val} := by
  obtain ⟨W,rfl⟩ := poly
  let p := fun i : ↥W => i.val
  have eq : Set.range p = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  revert U
  rw [← eq] at dim ⊢
  intro U
  obtain ⟨_,hr⟩ := at_rank p dim (by decide)
  let L := Exposed.Face (Exposed.lift p)
  let g : Grading L 6 := Exposed.grading _ hr
  let S := (facesEquiv p).symm
  have rk (x : L) : faceRank (S x) = g.rk x := faceRank_lift p x
  let e : Fan.P g ≃ {s : Faces (convexHull ℝ (Set.range p)) // faceRank s = 3} :=
    Equiv.subtypeEquiv S.toEquiv (fun x => by change _ ↔ faceRank (S x) = 3; rw [rk])
  let A := U.map e.symm.toEmbedding
  let B := (univ : Finset (Fan.O g)).filter fun a => ∃ x ∈ A, a.val ≤ x.val
  have k : A.card ≤ 4 * B.card := Fan.subset_of_cubics hl (Exposed.realization _ hr) A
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

end Hull
end SixFlags
