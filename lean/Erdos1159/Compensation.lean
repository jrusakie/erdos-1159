import Erdos1159.Weights
import Erdos1159.Incidence

/-!
# Multiplicative compensation

This file treats arbitrary finite sets of monitored lines. The derivative
is the continuous first-order term of the finite update in the paper.
A jump at the point itself kills its weight and is treated separately.
-/
open Finset
open scoped Classical
noncomputable section
namespace Erdos1159

theorem prod_deriv_scaled {ι : Type*} (A : Finset ι) (g : ι → ℝ → ℝ) (r : ι → ℝ)
    (s : ℝ) (hd : ∀ i ∈ A, HasDerivAt (g i) (g i s * r i) s) :
    HasDerivAt (fun t => ∏ i ∈ A, g i t)
      ((∏ i ∈ A, g i s) * ∑ i ∈ A, r i) s := by
  induction A using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1:ℝ)
  | @insert i A hi ih =>
    have h := (hd i (mem_insert_self i A)).mul
      (ih fun j hj => hd j (mem_insert_of_mem hj))
    simp only [prod_insert hi, sum_insert hi]
    convert h using 1
    ring

/-- The compensator of a product excluding any chosen set of lines.
Here `k K + 1` is the available capacity on K. -/
theorem product_clock {ι : Type*} (A : Finset ι) (k : ι → ℕ)
    (z : ι → ℝ → ℝ) (a : ι → ℝ) (s : ℝ)
    (ht : ∀ i ∈ A, HasDerivAt (z i) (-a i) s) (hz : ∀ i ∈ A, 0 ≤ z i s) :
    HasDerivAt (fun t => ∏ i ∈ A, ratio (k i + 1) (z i t))
      ((∏ i ∈ A, ratio (k i + 1) (z i s)) *
        ∑ i ∈ A, a i * ratio (k i + 1) (z i s) * loss (k i) (z i s)) s :=
  prod_deriv_scaled A (fun i t => ratio (k i + 1) (z i t))
    (fun i => a i * ratio (k i + 1) (z i s) * loss (k i) (z i s)) s
    (fun i hi => along_clock _ (ht i hi) (hz i hi))

variable {P L : Type*} [Membership P L] [Fintype P]

def intensity (rate : P → ℝ) (J : L) : ℝ :=
  ∑ y : P, if y ∈ J then rate y else 0

def lost (x y : P) (A : Finset L) (u : L → ℝ) : ℝ :=
  if y = x then 1 else ∑ J ∈ A, if y ∈ J then u J else 0

/-- The discrepancy between the incident sum and the actual jump rate
is exactly the correction at the pivot x. -/
theorem loss_sum (x : P) (A : Finset L) (u : L → ℝ) (rate : P → ℝ)
    (hx : ∀ J ∈ A, x ∈ J) :
    (∑ y : P, rate y * lost x y A u) =
      (∑ J ∈ A, intensity rate J * u J) + rate x * (1 - ∑ J ∈ A, u J) := by
  calc
    _ = ∑ y : P, ((∑ J ∈ A, (if y ∈ J then rate y else 0) * u J)
            + if x = y then rate x * (1 - ∑ J ∈ A, u J) else 0) := by
      apply sum_congr rfl
      intro y _
      by_cases hy : x = y
      · subst y
        have he : (∑ J ∈ A, (if x ∈ J then rate x else 0) * u J) =
            rate x * ∑ J ∈ A, u J := by
          rw [mul_sum]
          exact sum_congr rfl fun J hJ => by simp [hx J hJ]
        rw [he]
        simp [lost]
        ring
      · simp only [lost, Ne.symm hy, hy, ite_false, add_zero, mul_sum]
        apply sum_congr rfl
        intro J _
        split_ifs <;> simp
    _ = _ := by
      rw [sum_add_distrib, sum_comm]
      simp only [intensity, sum_mul, sum_ite_eq, mem_univ, ite_true]

theorem compensated_deriv (x : P) (A : Finset L) (k : L → ℕ)
    (z : L → ℝ → ℝ) (a : L → ℝ) (rate : P → ℝ) (s : ℝ)
    (hx : ∀ J ∈ A, x ∈ J)
    (ht : ∀ i ∈ A, HasDerivAt (z i) (-a i) s) (hz : ∀ i ∈ A, 0 ≤ z i s)
    (he : ∀ J ∈ A, intensity rate J = a J * ratio (k J+1) (z J s)) :
    let u := fun J => loss (k J) (z J s)
    let W := fun t => ∏ J ∈ A, ratio (k J+1) (z J t)
    HasDerivAt W (W s * ((∑ y : P, rate y * lost x y A u)
      + rate x * ((∑ J ∈ A, u J) - 1))) s := by
  intro u W
  rw [loss_sum x A u rate hx]
  have hid : (∑ J ∈ A, intensity rate J * u J) =
      ∑ J ∈ A, a J * ratio (k J+1) (z J s) * loss (k J) (z J s) := by
    exact sum_congr rfl fun J h => by rw [he J h]
  rw [hid]
  convert product_clock A k z a s ht hz using 1
  unfold W
  ring

end Erdos1159
