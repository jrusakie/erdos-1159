import Mathlib.Combinatorics.Configuration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
open scoped Classical

/-!
# Incidence inequalities
Only the uniqueness of a crossing is needed. The mass lemma controls the
effect on one row of factors attached to all the other rows through a point.
-/
namespace Erdos1159
noncomputable section

variable {P L : Type*} [Membership P L]

def sectionOf (S : Finset P) (J : L) : Finset P := S.filter (· ∈ J)

def hits (S : Finset P) (J : L) : ℕ := (sectionOf S J).card

@[simp] theorem section_iff {S : Finset P} {J : L} {x : P} :
    x ∈ sectionOf S J ↔ x ∈ S ∧ x ∈ J := mem_filter

theorem hits_zero {S : Finset P} {J : L} :
    hits S J = 0 ↔ ∀ x ∈ S, x ∉ J := by
  simp [hits, sectionOf, Finset.filter_eq_empty_iff]

theorem hits_insert {S : Finset P} {x : P} (hx : x ∉ S) (J : L) :
    hits (insert x S) J = hits S J + if x ∈ J then 1 else 0 := by
  unfold hits sectionOf
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp [hx]
  · simp

theorem hits_disjoint_union {S U : Finset P} (hu : Disjoint S U) (J : L) :
    hits (S ∪ U) J = hits S J + hits U J := by
  unfold hits sectionOf
  rw [filter_union, card_union_of_disjoint]
  exact hu.mono (filter_subset _ _) (filter_subset _ _)

variable [Configuration.Nondegenerate P L]

theorem one_crossing {R J : L} (hne : J ≠ R) {s : Finset P}
    (hs : ∀ x ∈ s, x ∈ R) : hits s J ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hxs,hxj⟩ := section_iff.mp hx
  obtain ⟨hys,hyj⟩ := section_iff.mp hy
  exact (Configuration.Nondegenerate.eq_or_eq hxj hyj (hs x hxs) (hs y hys)).resolve_right hne

theorem crossing_mass {R : L} {s : Finset P} (hs : ∀ x ∈ s, x ∈ R)
    {K : Finset L} (hr : R ∉ K) (f : L → ℝ) (hf : ∀ J ∈ K, 0 ≤ f J) :
    (∑ x ∈ s, ∑ J ∈ K, if x ∈ J then f J else 0) ≤ ∑ J ∈ K, f J := by
  rw [sum_comm]
  apply sum_le_sum
  intro J hJ
  have hne : J ≠ R := fun he => hr (he ▸ hJ)
  have hc : (hits s J : ℝ) ≤ 1 := by exact_mod_cast one_crossing hne hs
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hf J hJ) hc

/-- Two pencils, with the line connecting their centres removed. -/
theorem crossing_product {X : Finset P} (A B : Finset L) (hd : Disjoint A B)
    (u v : L → ℝ) (hu : ∀ J ∈ A, 0 ≤ u J) (hv : ∀ J ∈ B, 0 ≤ v J) :
    (∑ x ∈ X, (∑ J ∈ A, if x ∈ J then u J else 0) *
        (∑ K ∈ B, if x ∈ K then v K else 0)) ≤ (∑ J ∈ A, u J) * ∑ K ∈ B, v K := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro J hJ
  have ht := crossing_mass (R := J) (s := sectionOf X J)
    (fun _ hx => (section_iff.mp hx).2) (K := B) (disjoint_left.mp hd hJ) v hv
  calc
    _ = u J * ∑ x ∈ sectionOf X J, ∑ K ∈ B, if x ∈ K then v K else 0 := by
      rw [mul_sum]
      unfold sectionOf
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (hu J hJ)

end
end Erdos1159
