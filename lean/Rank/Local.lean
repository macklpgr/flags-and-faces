import Rank.Short
import Kalai.Fine

/-! Shortened local sign bound on arbitrary windows of a realized lattice.
The permutation and fiber identities adapt Kalai/ShiftAffine.lean. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading.Realization

section
variable {I V K : Type*} [Fintype I] [Fintype V] [Fintype K] [Nonempty I] [Nonempty K]

private theorem code_bound (f : I → K) (S A : I → Finset V)
    (sub : ∀ i, A i ⊆ S i) (sep : ShortSeparated f S A)
    (p : V → ℝ) (pos : ∀ v, 0 < p v) (mass : ∑ v, p v = 1) :
    ∑ i, ∑ v ∈ A i, log (p v) ≤
      Fintype.card I * (log (Fintype.card K) + 1 - log (Fintype.card I)) := by
  let c := fun i => (f i,A i)
  have hi : Function.Injective c := by
    intro i j e
    by_contra ne
    have e₁ : f i = f j := congrArg Prod.fst e
    have e₂ : A i = A j := congrArg Prod.snd e
    rcases sep i j ne e₁ with ⟨v,a,b⟩|⟨v,a,b⟩
    · exact b (sub j (e₂ ▸ a))
    · exact b (sub i (e₂.symm ▸ a))
  let u := fun t : K × Finset V => ∏ v ∈ t.2, p v
  have weight : ∑ i, u (c i) ≤ Fintype.card K * exp 1 := by
    rw [← sum_image hi.injOn]
    have inc : univ.image c ⊆ (univ : Finset K) ×ˢ (univ : Finset V).powerset := by
      intro t _; simp
    refine (sum_le_sum_of_subset_of_nonneg (f:=u) inc
      (fun _ _ _ => prod_nonneg (fun i _ => (pos i).le))).trans ?_
    rw [sum_product]
    unfold u
    simp only [← prod_one_add,sum_const,card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_rhs => rw [← mass,exp_sum]
    exact prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (pos _).le)
      (fun i _ => (add_comm _ _).trans_le (add_one_le_exp (p i)))
  have ci : 0 < (Fintype.card I:ℝ) := by positivity
  have ck : 0 < (Fintype.card K:ℝ) := by positivity
  have h := sum_log_rel univ (fun i => u (c i))
    (fun _ => Fintype.card K * exp 1 / Fintype.card I)
    (fun i _ => prod_pos (fun j _ => pos j)) (by intros; positivity) (by
      simp_rw [div_eq_mul_inv (u _)]
      rw [← sum_mul,← div_eq_mul_inv,card_univ,div_le_iff₀ (by positivity),mul_div_cancel₀ _ ci.ne']
      exact weight)
  rw [sum_const,card_univ,nsmul_eq_mul,log_div (by positivity) ci.ne',
    log_mul ck.ne' (exp_pos _).ne',log_exp] at h
  simp only [u,c,log_prod (fun i _ => (pos i).ne')] at h
  exact h

private theorem both_codes [DecidableEq V] (f : I → K) (S A : I → Finset V)
    (sub : ∀ i, A i ⊆ S i) (sp : ShortSeparated f S A)
    (sn : ShortSeparated f S (fun i => S i \ A i))
    (p : V → ℝ) (pos : ∀ v, 0 < p v) (mass : ∑ v, p v = 1) :
    ∑ i, ∑ v ∈ S i, log (p v) ≤
      2 * (Fintype.card I * (log (Fintype.card K) + 1 - log (Fintype.card I))) := by
  have a := code_bound f S A sub sp p pos mass
  have b := code_bound f S (fun i => S i \ A i) (fun i => sdiff_subset) sn p pos mass
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add b a)
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (sum_sdiff (sub i)).symm)
end

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  {g : Grading L r} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (h : Realization g E) {a b : ℕ}

private def z (C : g.Flag) (a b : ℕ) (v : L) : ℝ :=
  ((C.window a (a+b)).filter (fun D => D.get (a+1) = v)).card / (C.window a (a+b)).card

private theorem z_pos (C : g.Flag) (hr : a+b ≤ r) (_hb : 0 < b)
    {v : L} (hv : v ∈ windowAtoms C a b) : 0 < z C a b v := by
  obtain ⟨low,rk,hi⟩ := (mem_filter.mp hv).2
  have hw := C.window_pos a (a+b)
  have h : 0 < (C.tickets a (a+b) v).card :=
    (Flag.pricing g (le_refl a) (le_refl (a+b)) hr (Nat.le_add_right _ _)).pos C v
  rw [Flag.tickets,ite_eq_left ⟨low,hi⟩,rk] at h
  unfold z
  positivity

private theorem promo_sum (C : g.Flag) (hr : a+(b+1) ≤ r) (w : L → ℝ) :
    ∑ i : ↥(C.window a (a+(b+1))), ∑ j ∈ range b,
      w ((g.promote a (a+j+1) i.val).get (a+1)) =
    b * ∑ D ∈ C.window a (a+(b+1)), w (D.get (a+1)) := by
  rw [sum_comm]
  have eq (j : ℕ) (hj : j ∈ range b) :
      ∑ i : ↥(C.window a (a+(b+1))), w ((g.promote a (a+j+1) i.val).get (a+1)) =
      ∑ D ∈ C.window a (a+(b+1)), w (D.get (a+1)) := by
    let p := g.promote a (a+j+1)
    let W := C.window a (a+(b+1))
    have ht := mem_range.mp hj
    have incl (D : g.Flag) (hd : D ∈ W) : p D ∈ W := by
      rw [show W = D.window a (a+(b+1)) from (Flag.window_eq hd).symm]
      exact Flag.window_sub (by omega : a+j+1 ≤ a+(b+1))
        (g.promote_mem D (by omega : a < a+j+1) (by omega))
    have e : W.image p = W := eq_of_subset_of_card_le (image_subset_iff.mpr incl)
      (card_image_of_injective _ p.injective).ge
    rw [← sum_subtype (C.window a (a+(b+1))) (fun _ => Iff.rfl)
      (fun D => w ((p D).get (a+1)))]
    exact (sum_image (f := fun D : g.Flag => w (D.get (a+1))) (s := W)
      p.injective.injOn).symm.trans (congrArg (fun T => ∑ D ∈ T, w (D.get (a+1))) e)
  rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul]

private theorem z_sum (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b) (w : L → ℝ) :
    ((C.window a (a+b)).card:ℝ) * ∑ v : ↥(windowAtoms C a b), z C a b v.val * w v.val =
    ∑ D ∈ C.window a (a+b), w (D.get (a+1)) := by
  let W := C.window a (a+b)
  let U := windowAtoms C a b
  have maps (D : g.Flag) (hd : D ∈ W) : D.get (a+1) ∈ U :=
    mem_filter.mpr ⟨mem_univ _,(Flag.mem_window.mp hd _ (by omega : a ≤ r) (.inl le_rfl)).ge.trans
      (D.mono (Nat.le_succ _)),D.rank (by omega),
      (D.mono (by omega : a+1 ≤ a+b)).trans (Flag.mem_window.mp hd _ hr (.inr le_rfl)).le⟩
  have hg := sum_fiberwise_of_maps_to (s:=W) (t:=U) (g:=fun D => D.get (a+1))
    maps (fun D => w (D.get (a+1)))
  rw [← sum_subtype U (fun _ => Iff.rfl) (fun v => z C a b v*w v),← hg,mul_sum]
  apply sum_congr rfl
  intro v _
  have eq (D : g.Flag) (hD : D ∈ W.filter (fun D => D.get (a+1) = v)) :
      w (D.get (a+1)) = w v := congrArg w (mem_filter.mp hD).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  have hW : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  unfold z
  unfold W at *
  field_simp

private theorem fiber_eq (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b) (D : g.Flag)
    (hd : D ∈ C.window a (a+b)) :
    (C.window a (a+b)).filter (fun F => F.get (a+1) = D.get (a+1)) =
      D.window (a+1) (a+b) := by
  rw [← Flag.window_eq hd]
  ext F
  simp only [mem_filter,Flag.mem_window]
  constructor
  · rintro ⟨hf,eq⟩ j hj h
    by_cases e : j = a+1
    · exact e.symm ▸ eq
    exact hf j hj (by omega)
  · intro hf
    exact ⟨fun j hj h => hf j hj (by omega),hf _ (by omega) (.inl le_rfl)⟩

include h in
private theorem class_bound (C : g.Flag) (hr : a+(b+1) ≤ r) :
    ∑ D ∈ C.window a (a+(b+1)), b *
      (log (D.window (a+1) (a+(b+1))).card - log (D.window a (a+(b+1))).card) ≤
    ∑ D ∈ C.window a (a+(b+1)), 2 *
      (log (b+1).factorial + 1 - log (D.window a (a+(b+1))).card) := by
  let W := C.window a (a+(b+1))
  let Z := fun v : ↥(windowAtoms C a (b+1)) => z C a (b+1) v.val
  have hw : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  let : Nonempty ↥W := ⟨⟨C,C.self_window _ _⟩⟩
  have mass : ∑ v, Z v = 1 := by
    have e := z_sum C hr (Nat.succ_pos _) (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at e
    apply mul_left_cancel₀ hw.ne'
    rw [mul_one]
    exact e
  let w := fun v => log (z C a (b+1) v)
  obtain ⟨f,S,A,sub,_,sp,sn,score⟩ := h.short_coloring C a b hr w
  have cs := both_codes f S A sub sp sn Z
    (fun v => z_pos C hr (Nat.succ_pos _) v.property) mass
  have coeff := (sum_le_sum (s:=univ) (fun i _ => score i)).trans cs
  rw [promo_sum C hr w,short_card_labels,Fintype.card_coe] at coeff
  rw [mul_sum] at coeff
  refine le_trans (le_of_eq ?_) (coeff.trans_eq ?_)
  · apply sum_congr rfl
    intro D hd
    have hp : (0:ℝ) < (D.window (a+1) (a+(b+1))).card := Nat.cast_pos.mpr (D.window_pos _ _)
    unfold w z
    rw [fiber_eq C hr (Nat.succ_pos _) D hd,log_div hp.ne' hw.ne',Flag.window_eq hd]
  · rw [← mul_sum,← nsmul_eq_mul,← sum_const]
    exact congrArg (fun t : ℝ => 2*t) (sum_congr rfl (fun D hd => by rw [Flag.window_eq hd]))

include h in
/-- Local entropy bound averaged over all flags, for every window of rank b+1. -/
theorem short_up (hr : a+(b+1) ≤ r) :
    (b:ℝ) * (g.winLog (a+1) (a+(b+1))-g.winLog a (a+(b+1))) ≤
    2 * (g.flags*(log (b+1).factorial + 1) - g.winLog a (a+(b+1))) := by
  have rel := sum_on_classes (fun C : g.Flag => C.window a (a+(b+1)))
    (fun C => C.self_window _ _) (fun _ _ h => Flag.window_eq h)
    (fun D => b * (log (D.window (a+1) (a+(b+1))).card - log (D.window a (a+(b+1))).card))
    (fun D => 2 * (log (b+1).factorial + 1 - log (D.window a (a+(b+1))).card))
    (fun C => h.class_bound C hr)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at rel
  exact rel

end Kalai.Grading.Realization
