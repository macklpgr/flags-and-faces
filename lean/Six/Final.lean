import Six.Geometric
import geometry.Excess

/-! Cases in which local degree counts suffice with no Lefschetz assumption. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def figureTest (g : Grading L 7) :=
  ∀ v : L, ∀ hv : g.rk v = 1, ShadowCount.localTest (figure hv)

theorem linear_of_tests (r : g.Realization E) (s : figureTest g) (p : figureTest g.dual) :
    g.flags ≤ Six.constant * (Fintype.card L - 1) := by
  apply Local.flags_of_need r le_rfl
  · have a := ShadowCount.shadow_of_tests r s
    have b := table_count g
    unfold Local.need
    omega
  · have a := ShadowCount.shadow_of_tests r.dual p
    have b : (polyTable g.dual).faces.card ≤ Fintype.card L - 1 := table_count g.dual
    unfold Local.need
    omega

end SixFlags
