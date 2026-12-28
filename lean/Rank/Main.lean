import Rank.Telescope
import Five.Intrinsic

/-! Intrinsic single-rank bounds for finite convex hulls.
The comparison with geometric faces adapts Five/Intrinsic.lean. -/
noncomputable section
open scoped Classical
open Module Kalai Kalai.Hull Set SignBound
namespace Barany

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {d x : ℕ}

/-- All nonempty convex extreme subsets of affine dimension k. -/
def RankFaces (P : Set V) (k : ℕ) :=
  {S : Set V // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S ∧
    finrank ℝ (affineSpan ℝ S).direction = k}

private theorem rank_aux {ι : Type} [Fintype ι] (v : ι → V)
    (hn : (convexHull ℝ (range v)).Nonempty)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = d)
    (hx : 2 ≤ x) (hx' : x+2 ≤ d+1) :
    Nat.card (ProperFlags (convexHull ℝ (range v)) d) ^ (D (d+1) x) ≤
      (scale (d+1)) ^ (A (d+1)+D (d+1) x) *
      Nat.card (RankFaces (convexHull ℝ (range v)) (x-1)) ^ (A (d+1)) := by
  let P := convexHull ℝ (range v)
  let L := Exposed.Face (Exposed.lift v)
  let S := (facesEquiv v).symm
  let h := fun x : L => if (S x).val.Nonempty then
    finrank ℝ (affineSpan ℝ (S x).val).direction + 1 else 0
  have hm : StrictMono h := by
    intro x y hxy
    have lt : (S x).val ⊂ (S y).val := S.strictMono hxy
    obtain ⟨z,hz,_⟩ := nonempty_of_ssubset lt
    have hy : (S y).val.Nonempty := ⟨z,hz⟩
    simp only [h,hy,↓reduceIte]
    split
    next hx => exact Nat.succ_lt_succ (face_dim_lt (S x).property
      (convex_convexHull _ _) (S y).property.subset hx lt)
    next => omega
  have ht : h ⊤ ≤ d+1 := by
    have w := Submodule.finrank_mono (AffineSubspace.direction_le
      (affineSpan_mono ℝ (S ⊤).property.subset))
    simp only [h]
    split <;> omega
  refine le_trans (Nat.pow_le_pow_left (proper_le_flags v hn d) _) ?_
  rw [flagCount_eq]
  by_cases hex : Nonempty {C : Fin (d+2) → L // StrictMono C}
  · obtain ⟨C⟩ := hex
    let k := Exposed.rank (Exposed.lift v)
    let g := Exposed.grading (Exposed.lift v) (r:=k ⊤) rfl
    have hi : d+1 ≤ g.rk ⊤ := by
      have hk : StrictMono (fun i => g.rk (C.val i)) := g.strict.comp C.property
      have l (i : Fin (d+2)) : i.val ≤ g.rk (C.val i) := by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have z := hk (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          simp only [Fin.val_succ,Fin.val_castSucc] at *
          omega
      exact (l (Fin.last (d+1))).trans (g.strict.monotone le_top)
    have b := g.bot
    have gap := rank_gap g h hm ⊥ ⊤ bot_le
    have hr : Exposed.rank (Exposed.lift v) ⊤ = d+1 := by
      change g.rk ⊤ = d+1
      omega
    let G := Exposed.grading (Exposed.lift v) hr
    have eq (x : L) : h x = g.rk x := by
      have := rank_gap g h hm ⊥ x bot_le
      have := rank_gap g h hm x ⊤ le_top
      omega
    let R := Finset.univ.filter (fun X : L => G.rk X = x)
    have ex (y : ↥R) : (S y.val).val.Nonempty ∧
        finrank ℝ (affineSpan ℝ (S y.val).val).direction = x-1 := by
      have w : h y.val = x := (eq y.val).trans ((Finset.mem_filter.mp y.property).2)
      simp only [h] at w
      split at w
      next ha => exact ⟨ha,by omega⟩
      next => omega
    let toFace : ↥R → RankFaces P (x-1) :=
      fun x => ⟨(S x.val).val,(ex x).1,(S x.val).property.convex (convex_convexHull _ _),
        (S x.val).property.isExtreme,(ex x).2⟩
    have inj : Function.Injective toFace :=
      fun _ _ e => Subtype.ext (S.injective (Subtype.ext (congrArg (fun z : RankFaces P (x-1) => z.val) e)))
    let enc : RankFaces P (x-1) → L := fun x => facesEquiv v
      ⟨x.val,isExposed_of_extreme v x.property.2.2.1 x.property.2.1⟩
    let _ : Finite (RankFaces P (x-1)) := Finite.of_injective enc (fun _ _ e =>
      Subtype.ext (congrArg (fun z : Faces P => z.val) ((facesEquiv v).injective e)))
    have w := Nat.card_le_card_of_injective toFace inj
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at w
    rw [Exposed.flagCount_eq _ hr]
    exact le_trans (single_rank (Exposed.realization _ hr) hx hx')
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _))
  · let _ : IsEmpty {C : Fin (d+2) → L // StrictMono C} := not_nonempty_iff.mp hex
    change Fintype.card {C : Fin (d+2) → L // StrictMono C} ^ D (d+1) x ≤ _
    have hD : 0 < D (d+1) x := by
      unfold D
      have := Nat.mul_le_mul (show 2 ≤ 2*x by omega) (show 2 ≤ d+1-x by omega)
      omega
    rw [Fintype.card_eq_zero,zero_pow hD.ne']
    exact Nat.zero_le _

/-- Intrinsic power estimate in terms of a single rank. In rank r=d+1 the
two exponents are 2x(r-x)-2 on flags and (r-1)(r-2) on the chosen faces. -/
theorem single_rank_intrinsic {P : Set V}
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = d)
    (hx : 2 ≤ x) (hx' : x+2 ≤ d+1) :
    Nat.card (ProperFlags P d) ^ (D (d+1) x) ≤
      (scale (d+1)) ^ (A (d+1)+D (d+1) x) *
      Nat.card (RankFaces P (x-1)) ^ (A (d+1)) := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  refine rank_aux v ?_ dim hx hx'
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at dim
  have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
  rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
  omega
end Barany

namespace Barany
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Set V} {d : ℕ}

private theorem rank_le_nonempty (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (k : ℕ) : Nat.card (RankFaces P k) ≤ ordinaryCount P := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw]
  let Q := convexHull ℝ (range v)
  let U := {S : Set V // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ Q S}
  let enc : U → Exposed.Face (Exposed.lift v) := fun x => facesEquiv v
    ⟨x.val,isExposed_of_extreme v x.property.2.2 x.property.2.1⟩
  let _ : Finite U := Finite.of_injective enc (fun _ _ e =>
    Subtype.ext (congrArg (fun z : Faces Q => z.val) ((facesEquiv v).injective e)))
  let f : RankFaces Q k → U := fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩
  exact Nat.card_le_card_of_injective f (fun _ _ e =>
    Subtype.ext (congrArg (fun z : U => z.val) e))

/-- The middle rank gives a bound by all nonempty faces of P, including P. -/
theorem sign_power (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) (hd : 3 ≤ d) :
    Nat.card (ProperFlags P d) ^ (D (d+1) ((d+1)/2)) ≤
      (scale (d+1)) ^ (A (d+1)+D (d+1) ((d+1)/2)) *
      ordinaryCount P ^ (A (d+1)) := by
  exact le_trans (single_rank_intrinsic poly dim
    (by omega : 2 ≤ (d+1)/2) (by omega))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rank_le_nonempty poly _) _))
end Barany
