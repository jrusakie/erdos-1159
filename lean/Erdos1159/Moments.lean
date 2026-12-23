import Erdos1159.Incidence

/-!
# Finite moment and thinning lemmas

The moment expansion in the first phase uses ordered tuples of distinct
centres on one line. The error for multiple simultaneous losses is bounded
by the off-diagonal products. All weights in this file are real.
-/
open Finset
open scoped Classical
noncomputable section
namespace Erdos1159
variable {ι : Type*}

def distinctMass (f : ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, _ => 1
  | k+1, S => ∑ i ∈ S, f i * distinctMass f k (S.erase i)

theorem distinctMass_lower (f : ι → ℝ) (k : ℕ) {S : Finset ι} {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ c)
    (ht : a + k * c ≤ ∑ i ∈ S, f i) : a ^ k ≤ distinctMass f k S := by
  induction k generalizing S with
  | zero => simp [distinctMass]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at ht
    have hh : a ≤ ∑ i ∈ S, f i := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc
      linarith
    calc
      _ = a * a ^ k := pow_succ' _ _
      _ ≤ (∑ i ∈ S, f i) * a ^ k := mul_le_mul_of_nonneg_right hh (pow_nonneg ha _)
      _ ≤ _ := by
        rw [sum_mul, distinctMass]
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hf i hi).1
        apply ih (fun j hj => hf j (mem_of_mem_erase hj))
        linarith [(hf i hi).2, sum_erase_add S f hi]

/-- At each step of the expansion all collisions have already been excluded. -/
theorem distinctMass_upper (f : ι → ℝ) (k : ℕ) {S : Finset ι}
    (hf : ∀ i ∈ S, 0 ≤ f i) : distinctMass f k S ≤ (∑ i ∈ S, f i) ^ k := by
  induction k generalizing S with
  | zero => simp [distinctMass]
  | succ k ih =>
    rw [pow_succ', sum_mul, distinctMass]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hf i hi)
    have h := fun j (hj : j ∈ S.erase i) => hf j (mem_of_mem_erase hj)
    exact (ih h).trans (pow_le_pow_left₀ (sum_nonneg h)
      (sum_le_sum_of_subset_of_nonneg (erase_subset i S) (fun j hj _ => hf j hj)) _)

theorem product_at_most_one (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) : (∏ i ∈ S, (1 - f i)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    exact (mul_le_mul_of_nonneg_left (ih hs)
      (sub_nonneg.mpr (h i (mem_insert_self _ _)).2)).trans (by
        rw [mul_one]
        exact sub_le_self _ (h i (mem_insert_self _ _)).1)

theorem joint_loss_upper (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∏ i ∈ S, (1 - f i)) ≤ ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    have hp := product_at_most_one S f hs
    rw [prod_insert hi, sum_insert hi]
    linarith [ih hs, mul_le_mul_of_nonneg_left hp (h i (mem_insert_self _ _)).1]

theorem joint_loss_error (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    2 * ((∑ i ∈ S, f i) - (1 - ∏ i ∈ S, (1 - f i))) ≤
      (∑ i ∈ S, f i)^2 - ∑ i ∈ S, f i^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    have hc := mul_le_mul_of_nonneg_left (joint_loss_upper S f hs)
      (h i (mem_insert_self _ _)).1
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    nlinarith only [hc, ih hs]

theorem joint_loss_pairs (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    2 * ((∑ i ∈ S, f i) - (1 - ∏ i ∈ S, (1 - f i))) ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j := by
  refine (joint_loss_error S f h).trans_eq ?_
  rw [sq, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, ← sum_erase_add S f hi]
  ring

/-- Exact incidence factor for forcing a particular line to occur in
a star of size k+1. The input p is the nominal empty-line probability. -/
theorem rooted_factor (q k : ℕ) {p : ℝ} (hp : 0 < p) (hk : k ≤ q) :
    ((q:ℝ)+1) * (q.choose k : ℝ) * p ^ k /
      (((q+1).choose (k+1) : ℝ) * p ^ (k+1)) =
    ((k:ℝ)+1) / p := by
  have h : ((q:ℝ)+1) * (q.choose k : ℝ) =
      ((q+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq q k
  have hc : 0 < ((q+1).choose (k+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hk)
  rw [h, pow_succ]
  field_simp

/-- Select a collection, then retain an incident mark with the reciprocal
of its total rate. This leaves the retirement rate exactly one. -/
theorem normalize_rate {A : Finset ι} (r : ι → ℝ) (h : 1 ≤ ∑ i ∈ A, r i) :
    (∑ i ∈ A, r i)⁻¹ ≤ 1 ∧ (∑ i ∈ A, r i * (∑ j ∈ A, r j)⁻¹) = 1 := by
  refine ⟨inv_le_one_of_one_le₀ h, ?_⟩
  rw [← sum_mul, mul_inv_cancel₀ (by linarith : ∑ i ∈ A, r i ≠ 0)]

end Erdos1159
