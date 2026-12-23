import Erdos1159.Weights
import Erdos1159.Incidence
import Erdos1159.Compensation
import Erdos1159.Moments
import Erdos1159.Repair
import Mathlib.Data.Set.Card

/-! Conditional reduction of the line-intersection bound to a finite seed. -/
namespace Erdos1159
open scoped Classical

theorem blocking_of_seed {P L : Type*} [Membership P L] [Fintype L]
    [Configuration.ProjectivePlane P L]
    {S : Finset P} {A : L → Finset P} {b d τ m h w : ℕ}
    (c : Repair.Seed S A b d τ m h w) :
    ∃ V : Set P, V.Finite ∧ V.ncard ≤ S.card + h ∧
      ∀ J : L, 1 ≤ (V ∩ {x : P | x ∈ J}).ncard ∧
        (V ∩ {x : P | x ∈ J}).ncard ≤ b := by
  obtain ⟨U, _,hu,hJ⟩ := Repair.finish c
  refine ⟨U, U.finite_toSet, by simpa using hu, ?_⟩
  intro J
  have he : (U : Set P) ∩ {x : P | x ∈ J} = (sectionOf U J : Set P) := by
    ext x
    simp
  rw [he, Set.ncard_coe_finset]
  exact hJ J

end Erdos1159
