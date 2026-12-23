import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Weights for a line with a finite remaining capacity

The natural-number index in this file counts free places. In the paper a
line of load j and cap b therefore has factor `ratio (b - j) z`.
-/
namespace Erdos1159
noncomputable section

def atom (k : ℕ) (z : ℝ) : ℝ := z ^ k / (k.factorial : ℝ)

def series : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, z => series k z + atom (k + 1) z

def ratio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, z => series k z / series (k + 1) z

@[simp] theorem ratio_zero (z : ℝ) : ratio 0 z = 0 := rfl
@[simp] theorem series_zero (z : ℝ) : series 0 z = 1 := rfl

theorem series_succ (k : ℕ) (z : ℝ) :
    series (k + 1) z = series k z + atom (k + 1) z := rfl

theorem ratio_succ (k : ℕ) (z : ℝ) :
    ratio (k + 1) z = series k z / series (k + 1) z := rfl

theorem atom_nonneg (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ atom k z := by
  unfold atom
  positivity

theorem series_pos (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < series k z := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact add_pos_of_pos_of_nonneg ih (atom_nonneg (k + 1) hz)

theorem ratio_pos (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < ratio (k + 1) z :=
  div_pos (series_pos k hz) (series_pos (k + 1) hz)

theorem ratio_nonneg (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ratio k z := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (ratio_pos k hz).le

theorem ratio_le_one (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : ratio k z ≤ 1 := by
  cases k with
  | zero => exact zero_le_one
  | succ k =>
    rw [ratio_succ, div_le_one (series_pos _ hz), series_succ]
    exact le_add_of_nonneg_right (atom_nonneg _ hz)

theorem atom_shift (k : ℕ) (z : ℝ) :
    z * atom k z = ((k : ℝ) + 1) * atom (k + 1) z := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  unfold atom
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem capacity_bound (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z * series k z ≤ ((k : ℝ) + 1) * series (k + 1) z := by
  induction k with
  | zero =>
    simp [series_succ, atom]
  | succ k ih =>
    rw [series_succ (k+1), series_succ k, mul_add z, atom_shift (k+1) z,
      Nat.cast_succ]
    have h := series_pos (k+1) hz
    rw [series_succ] at h ih
    linarith

theorem ratio_mono (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ratio k z ≤ ratio (k + 1) z := by
  cases k with
  | zero => exact (ratio_pos 0 hz).le
  | succ k =>
    rw [ratio_succ (k+1), ratio_succ, div_le_div_iff₀ (series_pos _ hz) (series_pos _ hz)]
    have h := mul_le_mul_of_nonneg_right (capacity_bound k hz) (atom_nonneg (k+1) hz)
    have h2 := mul_nonneg (series_pos k hz).le (atom_nonneg (k+2) hz)
    have he := atom_shift (k+1) z
    have hh : series k z * atom (k+2) z ≤ series (k+1) z * atom (k+1) z := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k + 1 by positivity)
      rw [Nat.cast_succ] at he
      nlinarith only [h, h2, congrArg (fun a : ℝ => a * series k z) he]
    rw [series_succ (k+1), series_succ k]
    rw [series_succ] at hh
    linarith

theorem atom_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (atom (k + 1)) (atom k z) z := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hd := ((hasDerivAt_id' z).pow (k + 1)).div_const ((k+1).factorial : ℝ)
  convert hd using 1
  · rfl
  unfold atom
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  field_simp

theorem series_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (series (k+1)) (series k z) z := by
  induction k with
  | zero =>
    have h := (hasDerivAt_const z (1:ℝ)).add (atom_deriv 0 z)
    simpa [atom, Pi.add_def, series] using h
  | succ k ih => exact ih.add (atom_deriv (k + 1) z)

theorem series_deriv_ratio (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (series k) (ratio k z * series k z) z := by
  cases k with
  | zero => simpa [series] using (hasDerivAt_const z (1:ℝ))
  | succ k =>
    rw [ratio_succ, div_mul_cancel₀ _ (series_pos _ hz).ne']
    exact series_deriv k z

theorem ratio_deriv (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (ratio (k+1))
      (ratio (k+1) z * (ratio k z - ratio (k+1) z)) z := by
  have h := (series_deriv_ratio k hz).div (series_deriv k z) (series_pos _ hz).ne'
  convert h using 1
  · rfl
  rw [ratio_succ]
  have hp := series_pos (k + 1) hz
  field_simp

/-- The factor lost after a hit when one or more places remain. -/
def loss (k : ℕ) (z : ℝ) : ℝ := 1 - ratio k z / ratio (k + 1) z

theorem loss_nonneg (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ loss k z :=
  sub_nonneg.mpr ((div_le_one (ratio_pos k hz)).mpr (ratio_mono k hz))

theorem loss_bound (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    loss k z ≤ 1 - ratio k z := by
  apply sub_le_sub_left
  rw [le_div_iff₀ (ratio_pos k hz)]
  exact mul_le_of_le_one_right (ratio_nonneg _ hz) (ratio_le_one _ hz)

theorem loss_le_one (k : ℕ) {z : ℝ} (hz : 0 ≤ z) : loss k z ≤ 1 :=
  (loss_bound k hz).trans (sub_le_self _ (ratio_nonneg _ hz))

theorem loss_cancel (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ratio (k+1) z * loss k z = ratio (k+1) z - ratio k z := by
  rw [loss, mul_sub, mul_one, mul_div_cancel₀ _ (ratio_pos _ hz).ne']

/-- Rate of change of the factor along the line's remaining clock. -/
theorem along_clock (k : ℕ) {z : ℝ → ℝ} {a s : ℝ} (ht : HasDerivAt z (-a) s)
    (hz : 0 ≤ z s) :
    HasDerivAt (fun t => ratio (k+1) (z t))
      (ratio (k+1) (z s) * (a * ratio (k+1) (z s) * loss k (z s))) s := by
  have hd := (ratio_deriv k hz).comp s ht
  rw [mul_assoc a, loss_cancel k hz]
  convert hd using 1
  · rfl
  ring

end
end Erdos1159
