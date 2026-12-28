import Rank.Local
import Kalai.RealSupport
import Wider.Profile

/-! A power bound by a single rank, from nested sign estimates. -/
noncomputable section
open Kalai Kalai.Grading Real Finset Wider
open scoped Classical
namespace SignBound
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  {g : Grading L r} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (h : g.Realization E) {x : ℕ}

/-- Exponent of the face count. -/
def A (r : ℕ) := (r-1)*(r-2)

/-- Exponent of the complete flag count. -/
def D (r x : ℕ) := 2*x*(r-x)-2

def scale (r : ℕ) := 4*r.factorial

private theorem const_le (hx : x < r) :
    log (x+1).factorial + 1 ≤ log (scale r) := by
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at b
  have c : 1 ≤ log (4:ℝ) := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, log_pow]
    norm_num at b ⊢
    linarith
  have a := log_le_log (by positivity : (0:ℝ) < (x+1).factorial)
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.factorial_le hx))
  unfold scale
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  norm_num
  linarith

private theorem exchange (g : Grading L r) (hx : x ≤ r) :
    W g.dual (r-x) r = W g 0 x := by
  rw [← show r-r=0 from Nat.sub_self r]
  have w := g.abundance_reversed (show r-x ≤ r by omega) le_rfl
  unfold abundance at w
  simp only [Nat.sub_self,Nat.sub_zero,Nat.sub_sub_self hx] at w ⊢
  exact sub_left_inj.mp w

include h in
private theorem step (hx : x < r) :
    (x:ℝ) * (W g 0 x - log (scale r)) ≤
      ((x:ℝ)-2) * (W g 0 (x+1) - log (scale r)) := by
  have z := h.dual.short_up (a:=r-(x+1)) (b:=x) (by omega)
  rw [show r-(x+1)+(x+1)=r by omega, show r-(x+1)+1=r-x by omega] at z
  rw [← exchange g hx.le,← exchange g hx]
  have hp : 0 < (g.dual.flags : ℝ) := Nat.cast_pos.mpr g.dual.flags_pos
  have a := mul_le_mul_of_nonneg_left (const_le hx) hp.le
  unfold W
  field_simp
  linarith only [z,a]

include h in
theorem telescope (hx : 2 ≤ x) (hr : x ≤ r) :
    (A r:ℝ) * (W g 0 x - log (scale r)) ≤
      (A x:ℝ) * (log g.flags - log (scale r)) := by
  induction hr using Nat.decreasingInduction with
  | self => rw [full_w]
  | of_succ x hr ih =>
    have p : 0 < (x:ℝ) := Nat.cast_pos.mpr (by omega)
    have q : 0 ≤ (x:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hx)
    have z := mul_le_mul_of_nonneg_left (step h hr) (Nat.cast_nonneg (α:=ℝ) (A r))
    have u := mul_le_mul_of_nonneg_left (ih (by omega)) q
    have e : ((x:ℝ)-2) * A (x+1) = x * (A x:ℝ) := by
      unfold A
      rw [show x+1-1=x by omega, show x+1-2=x-1 by omega]
      push_cast [Nat.cast_sub (show 1 ≤ x by omega),Nat.cast_sub hx]
      ring
    rw [← mul_assoc,← mul_assoc,e] at u
    apply le_of_mul_le_mul_left _ p
    linarith only [u,z]

/-- Cardinality of the chosen rank in the original lattice. -/
def rankSize (g : Grading L r) (x : ℕ) := (univ.filter (fun X : L => g.rk X = x)).card

/-- The fiber count follows Kalai/PriceWindows.lean, retaining only the cut rank. -/
private theorem rank_cost (g : Grading L r) {a k b : ℕ} (ha : a ≤ k) (hk : k ≤ b) (hb : b ≤ r) :
    g.Hraw a b k ≤ log (rankSize g k) := by
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  rw [g.hraw_log ha hk hb, winLog, ← sum_sub_distrib]
  have e : log (rankSize g k) = (∑ _C : g.Flag, log (rankSize g k)) / (g.flags : ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,eq_div_iff hp.ne',mul_comm]
    rfl
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_on_classes (fun C : g.Flag => C.window a b) (fun C => C.self_window _ _)
    (fun _ _ h => Flag.window_eq h)
  intro C
  let S := univ.filter (fun X : L => g.rk X = k)
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_filter.mpr
    ⟨mem_univ _,C.rank (hk.trans hb)⟩⟩)
  have hw : 0 < ((C.window a b).card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  have ht (D : g.Flag) : 0 < ((D.slice a b k).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,D.self_slice _ _ _⟩)
  let f := fun D : g.Flag => ((D.slice a b k).card : ℝ)⁻¹
  have row : ∑ D ∈ C.window a b, f D ≤ S.card := by
    rw [← sum_fiberwise_of_maps_to (g := fun D : g.Flag => D.get k) (t := S) (by
      intro D hd
      exact mem_filter.mpr ⟨mem_univ _,D.rank (hk.trans hb)⟩)]
    refine le_trans (b := ∑ _x ∈ S, (1:ℝ)) (sum_le_sum ?_) (by simp)
    intro X _
    let T := (C.window a b).filter (fun D => D.get k = X)
    rcases T.eq_empty_or_nonempty with h | ⟨D,hd⟩
    · change ∑ D ∈ T, f D ≤ _
      simp [h]
    obtain ⟨hD,rfl⟩ := mem_filter.mp hd
    rw [← Flag.window_eq hD]
    change ∑ E ∈ D.slice a b k, f E ≤ _
    rw [sum_congr rfl (g := fun _ => ((D.slice a b k).card : ℝ)⁻¹)
      (fun E he => by unfold f; rw [Flag.slice_eq he]),sum_const,nsmul_eq_mul,mul_inv_cancel₀ (ht D).ne']
  have z := sum_log_rel (C.window a b)
    (fun D => (C.window a b).card / ((D.slice a b k).card:ℝ)) (fun _ => (S.card:ℝ))
    (fun D _ => div_pos hw (ht D)) (fun _ _ => hs) (by
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left row hw.le)
        (inv_nonneg.mpr hs.le)).trans_eq (mul_inv_cancel_right₀ hs.ne' _))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) z
  intro D hd
  rw [Flag.window_eq hd,log_div hw.ne' (ht D).ne']

private theorem split (hx : 2 ≤ x) (hr : x+2 ≤ r) :
    (A x:ℝ) + A (r-x) = A r - (D r x:ℝ) := by
  have h1 : 2 ≤ 2*x*(r-x) := by
    have t := Nat.mul_le_mul (show 1 ≤ 2*x by omega) (show 2 ≤ r-x by omega)
    omega
  unfold A D
  simp only [Nat.cast_mul,Nat.cast_sub h1,
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_sub (show 2 ≤ r by omega),
    Nat.cast_sub (show 1 ≤ x by omega),Nat.cast_sub hx,
    Nat.cast_sub (show 1 ≤ r-x by omega),Nat.cast_sub (show 2 ≤ r-x by omega),
    Nat.cast_sub (show x ≤ r by omega)]
  push_cast
  ring

include h in
theorem single_rank_log (hx : 2 ≤ x) (hr : x+2 ≤ r) :
    D r x * log g.flags ≤ (A r + (D r x:ℝ))*log (scale r) +
      A r * log (rankSize g x) := by
  have a := telescope h hx (by omega)
  have b := telescope h.dual (x:=r-x) (by omega) (by omega)
  rw [dual_w g (by omega : r-x ≤ r),Nat.sub_sub_self (by omega : x ≤ r),g.flags_dual] at b
  have z := rank_cost g (Nat.zero_le x) (by omega : x ≤ r) le_rfl
  rw [H,full_w] at z
  have u := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (A r))
  have v := congrArg (fun q : ℝ => q * (log g.flags - log (scale r))) (split hx hr)
  linarith only [a,b,u,v]

theorem rankSize_pos (g : Grading L r) (hx : x ≤ r) : 0 < rankSize g x := by
  obtain ⟨C⟩ := Fintype.card_pos_iff.mp g.flags_pos
  exact card_pos.mpr ⟨C.get x,mem_filter.mpr ⟨mem_univ _,C.rank hx⟩⟩

include h in
/-- An integer power estimate in terms of a single rank. -/
theorem single_rank (hx : 2 ≤ x) (hr : x+2 ≤ r) :
    g.flags^(D r x) ≤ (scale r)^(A r + D r x) * (rankSize g x)^(A r) := by
  have hz := single_rank_log h hx hr
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  have hn : 0 < (rankSize g x:ℝ) := Nat.cast_pos.mpr (rankSize_pos g (by omega))
  have hc : 0 < (scale r:ℝ) := by unfold scale; positivity
  have u : (g.flags:ℝ)^(D r x) ≤ (scale r:ℝ)^(A r + D r x) * (rankSize g x:ℝ)^(A r) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
      Nat.cast_add]
    exact hz
  exact_mod_cast u

end SignBound
