import Kalai.Pair
/-! A strict subquadratic estimate in every fixed rank. -/
noncomputable section
open Kalai Kalai.Grading Real Finset
open scoped Classical
namespace Wider
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  (g : Grading L r) {i j x : ℕ}

def W (i j : ℕ) : ℝ := g.winLog i j / g.flags

theorem short (h : j ≤ i+1) : W g i j = 0 := by
  have a := g.abund_short h
  have b : (j-i).factorial = 1 := by
    rcases show j-i=0 ∨ j-i=1 by omega with e|e <;> rw [e] <;> rfl
  unfold abundance at a
  rw [b,Nat.cast_one,log_one,sub_zero] at a
  exact a

theorem two (hr : 2 ≤ r) : W g 0 2 ≤ log 2 := by
  have h (C : g.Flag) : (C.window 0 2).card ≤ 2 := by
    obtain ⟨u,v,_,w⟩ := g.diamond (C.mono (show 0 ≤ 2 from by decide))
      (by rw [C.rank hr,C.rank (Nat.zero_le _)])
    refine le_trans (card_le_card_of_injOn (t:={u,v}) (fun D : g.Flag => D.get 1) ?_ ?_)
      (by simpa using card_insert_le u ({v} : Finset L))
    · intro D hd
      have H : D.get 1 ∈ Set.Ioo (C.get 0) (C.get 2) := by
        rw [← Flag.mem_window.mp hd 0 (by omega) (by omega),
          ← Flag.mem_window.mp hd 2 hr (by omega)]
        exact ⟨D.strict (by omega) (by omega),D.strict (by omega) hr⟩
      rw [w] at H
      simpa using H
    · intro D hd E he eq
      apply Grading.Flag.ext
      intro k hk
      by_cases a : k=1
      · subst k; exact eq
      · exact (Flag.mem_window.mp hd k hk (by omega)).trans
          (Flag.mem_window.mp he k hk (by omega)).symm
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm]
  unfold winLog
  calc
    _ ≤ ∑ _ : g.Flag, log 2 := sum_le_sum fun C _ => log_le_log
      (Nat.cast_pos.mpr (C.window_pos _ _)) (by exact_mod_cast h C)
    _ = _ := by simp [flags]

theorem H (a b k : ℕ) : g.Hraw a b k = W g a b - W g a k - W g k b := by
  simp only [W,Hraw,sub_div]

theorem convex_step (hi : i+2 ≤ r) :
    W g 0 (i+1) - W g 0 i ≤ W g 0 (i+2) - W g 0 (i+1) := by
  have z := g.fine_mask (x:=i+1) (l:=0) (f:=i) (u:=1) (b:=i+2)
    (by omega) (by omega) hi (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, H, g.abund_short (le_refl (i+1))] at z
  rw [short g (le_refl (i+1)),short g (le_refl (i+2)),short g (Nat.le_succ (i+2))] at z
  linarith only [z]

theorem slope (hx : 2 ≤ x) (hr : x+1 ≤ r) :
    W g 0 x ≤ log 2 + ((x:ℝ)-2) * (W g 0 (x+1) - W g 0 x) := by
  induction x,hx using Nat.le_induction with
  | base => simpa using two g (by omega)
  | succ x hx ih =>
    push_cast
    have a : 0 ≤ (x:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hx)
    have h := mul_le_mul_of_nonneg_left (convex_step g hr) a
    linarith only [convex_step g hr,h,ih (by omega)]

theorem top_cost (k : ℕ) (hk : k ≤ r) :
    g.Hraw 0 r k ≤ log (Fintype.card L) := by
  let : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  have z := g.Hraw_le (Nat.zero_le k) hk le_rfl
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  refine z.trans_eq ?_
  simp only [Grading.Flag.bot,Grading.Flag.top,Icc_bot_top,card_univ,
    sum_const,nsmul_eq_mul,Grading.flags] at hp ⊢
  field_simp

theorem dual_w (h : i ≤ r) : W g.dual 0 i = W g (r-i) r := by
  have w := g.abundance_reversed (Nat.zero_le _) h
  rw [Nat.sub_zero] at w
  unfold abundance at w
  rw [Nat.sub_zero,show r-(r-i)=i by omega] at w
  exact sub_left_inj.mp w

theorem full_w : W g 0 r = log g.flags := by
  have w := g.full_abundance
  rw [abundance,Nat.sub_zero,log_div (Nat.cast_pos.mpr g.flags_pos).ne' (by positivity)] at w
  exact sub_left_inj.mp w

theorem adjacent (hx : 0 < x) (hl : x+x ≤ r) (hu : r ≤ x+x+1) :
    W g 0 (x+1) + W g x r ≤ log (Fintype.card L) + log r.factorial := by
  have z := (g.pair_extended (f:=0) (y:=x+x) hx (by omega) hl (by omega)).trans
    (top_cost g x (by omega))
  rw [H,H,short g (Nat.zero_le 1),short g hu] at z
  simp only [abundance, ← show ∀ i j, W g i j = g.winLog i j / g.flags from fun _ _ => rfl,
    Nat.sub_zero, Nat.add_sub_cancel_left] at z
  have prod : (x+1).factorial * x.factorial ≤ r.factorial := by
    have b := Nat.choose_le_choose x (show x+1 ≤ r by omega)
    rw [Nat.choose_succ_self_right] at b
    rw [Nat.factorial_succ,← Nat.choose_mul_factorial_mul_factorial (show x ≤ r by omega)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ b) (Nat.factorial_le (by omega))
  have e : log (x+1).factorial + log x.factorial ≤ log r.factorial := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast prod)
  linarith only [e,z]

end Wider

