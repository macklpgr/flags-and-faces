import Wider.Profile
import Kalai.Hull

noncomputable section
open Kalai Kalai.Grading Real Finset
open scoped Classical
namespace Wider
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  (g : Grading L r) {x : ℕ}

def S (i : ℕ) := W g 0 i + W g.dual 0 i

private theorem mid (hx : 2 ≤ x) (hl : x+x ≤ r) (hu : r ≤ x+x+1) :
    2 * log g.flags - 2 * log (Fintype.card L) ≤ S g x + S g (r-x) ∧
    S g (x+1) + S g (r-x) ≤ 2 * log (Fintype.card L) + 2 * log r.factorial := by
  have a := top_cost g x (by omega)
  have b := top_cost g.dual x (by omega)
  have c := adjacent g (by omega : 0 < x) hl hu
  have d := adjacent g.dual (by omega : 0 < x) hl hu
  rw [H,full_w] at a b
  rw [g.flags_dual] at b
  have ca : Fintype.card Lᵒᵈ = Fintype.card L := rfl
  rw [ca] at b d
  have u : W g.dual 0 (r-x) = W g x r := by
    rw [dual_w g (by omega : r-x ≤ r), show r-(r-x)=x by omega]
  have v : W g 0 (r-x) = W g.dual x r := by
    rw [← show r-r=0 from Nat.sub_self r ]
    exact (show W g.dual x r = W g (r-r) (r-x) by
      have w := g.abundance_reversed (show x ≤ r by omega) le_rfl
      unfold abundance at w
      simp only [Nat.sub_self,Nat.sub_zero] at w ⊢
      exact sub_left_inj.mp w).symm
  simp only [S,u,v]
  constructor <;> linarith only [a,b,c,d]

theorem power_log (hr : 4 ≤ r) :
    ((r:ℝ) - 3) * log g.flags ≤ ((r:ℝ)-3) * log r.factorial +
      (2*(r:ℝ)-7) * log (Fintype.card L) := by
  let x := r/2
  have hx : 2 ≤ x := by omega
  have hl : x+x ≤ r := by omega
  have hu : r ≤ x+x+1 := by omega
  obtain ⟨a,b⟩ := mid g hx hl hu
  have c : S g x ≤ 2 * log 2 + ((x:ℝ)-2) * (S g (x+1) - S g x) := by
    unfold S
    linarith only [slope g hx (by omega),slope g.dual hx (by omega)]
  have f : S g x + S g (r-x) ≤ 4 * log 2 + ((r:ℝ)-4) * (S g (x+1)-S g x) := by
    rcases show r=x+x ∨ r=x+x+1 by omega with e | e
    · rw [show r-x=x by omega,show (r:ℝ)=(x:ℝ)+x by exact_mod_cast e]
      linarith only [c]
    · rw [show r-x=x+1 by omega,show (r:ℝ)=(x:ℝ)+x+1 by exact_mod_cast e]
      linarith only [c]
  have k : 2 * log 2 ≤ log r.factorial := by
    rw [← show ((2 : ℕ):ℝ) = 2 by norm_num, ← Real.log_pow]
    have : 4 ≤ r.factorial := le_trans (by decide : 4 ≤ Nat.factorial 4) (Nat.factorial_le hr)
    apply Real.log_le_log (by positivity)
    norm_num
    exact_mod_cast this
  have h : S g (x+1) - S g x ≤
      4 * log (Fintype.card L) + 2 * log r.factorial - 2 * log g.flags := by
    linarith only [a,b]
  have j := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ r-4 from sub_nonneg.mpr (by exact_mod_cast hr))
  linarith only [a,f,j,k]

/-- Subquadratic in the size of any finite graded diamond lattice of rank r ≥ 4.
The power on the cardinality is 2 − 1/(r−3), after taking roots. -/
theorem power (hr : 4 ≤ r) :
    g.flags^(r-3) ≤ r.factorial^(r-3) * (Fintype.card L)^(2*r-7) := by
  have h := power_log g hr
  have ha : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  have hb : 0 < (Fintype.card L:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have z : (g.flags:ℝ)^(r-3) ≤ (r.factorial:ℝ)^(r-3) * (Fintype.card L:ℝ)^(2*r-7) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
      Nat.cast_sub (show 3 ≤ r by omega),Nat.cast_sub (show 7 ≤ 2*r by omega)]
    push_cast
    exact h
  exact_mod_cast z

end Wider

namespace Barany
open Set Module Kalai.Hull
/-- Every full-dimensional finite convex hull in a real normed space of
dimension d ≥ 3. The extra face in the right-hand count is the empty face. -/
theorem subquadratic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} {d : ℕ}
    (poly : ∃ S : Finset V, P = convexHull ℝ (S : Set V))
    (hint : (interior P).Nonempty) (dim : finrank ℝ V = d) (hd : 3 ≤ d) :
    Nat.card (ProperFlags P d) ^ (d-2) ≤
      (d+1).factorial ^ (d-2) * (ordinaryCount P+1) ^ (2*d-5) := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  have hr : Exposed.rank (Exposed.lift v) ⊤ = d+1 := by rw [Exposed.rank_lift v hv,dim]
  rw [ordinary_eq v,faceCount_eq,Exposed.faceCount_eq,proper_eq_flags v hn dim,
    flagCount_eq,Exposed.flagCount_eq _ hr]
  rw [Nat.sub_add_cancel (show 1 ≤ Fintype.card (Exposed.Face (Exposed.lift v))
    from Fintype.card_pos)]
  have w := Wider.power (Exposed.grading _ hr) (by omega)
  rw [show d+1-3=d-2 by omega,show 2*(d+1)-7=2*d-5 by omega] at w
  exact w
end Barany

