import PnpProofs.Basic

/-! # The three reaction terms `h` of the paper: `h(0) = 0`, `h'(0) = 1`, `h` increasing, and `h' ≥ 0.79` for 2:1 -/

noncomputable section
namespace PNP

/-- 2:1 salt. -/
def h21 (t : ℝ) : ℝ := 1 / 3 * (Real.exp t - Real.exp (-2 * t))
def h21' (t : ℝ) : ℝ := 1 / 3 * (Real.exp t + 2 * Real.exp (-2 * t))

lemma h21_deriv (t : ℝ) : HasDerivAt h21 (h21' t) t := by
  have a : HasDerivAt (fun t : ℝ => -2 * t) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2)
  refine HasDerivAt.congr_deriv (((Real.hasDerivAt_exp t).fun_sub a.exp).const_mul (1 / 3)) ?_
  unfold h21'; ring

/-- "For the 2:1 salt `h' ≥ 0.79` for every potential." -/
theorem h21_lower (t : ℝ) : 0.79 ≤ h21' t := by
  have p := Real.exp_pos t
  have e : Real.exp (-2 * t) = 1 / Real.exp t ^ 2 := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, show 2 * t = t + t by ring, Real.exp_add, sq, one_div]
  unfold h21'; rw [e]
  set x := Real.exp t
  have k : 0 ≤ x ^ 3 - 2.37 * x ^ 2 + 2 := by
    nlinarith [mul_nonneg p.le (sq_nonneg (x - 1.5874)), sq_nonneg (x - 1.5874), sq_nonneg (x - 1.58)]
  have : 1 / 3 * (x + 2 * (1 / x ^ 2)) - 0.79 = (x ^ 3 - 2.37 * x ^ 2 + 2) / (3 * x ^ 2) := by
    field_simp; ring
  have : 0 ≤ (x ^ 3 - 2.37 * x ^ 2 + 2) / (3 * x ^ 2) := by positivity
  linarith

lemma h21_zero : h21 0 = 0 ∧ h21' 0 = 1 := by constructor <;> simp [h21, h21'] <;> norm_num

/-- Steric model, eq. (steric). -/
def hst (ν t : ℝ) : ℝ := Real.sinh t / (1 + ν * (Real.cosh t - 1))
def hst' (ν t : ℝ) : ℝ := (Real.cosh t * (1 - ν) + ν) / (1 + ν * (Real.cosh t - 1)) ^ 2

lemma hst_den {ν : ℝ} (h0 : 0 ≤ ν) (t : ℝ) : 0 < 1 + ν * (Real.cosh t - 1) := by
  nlinarith [Real.one_le_cosh t, mul_nonneg h0 (sub_nonneg.mpr (Real.one_le_cosh t))]

lemma hst_deriv {ν : ℝ} (h0 : 0 ≤ ν) (t : ℝ) : HasDerivAt (hst ν) (hst' ν t) t := by
  have d := hst_den h0 t
  refine HasDerivAt.congr_deriv ((Real.hasDerivAt_sinh t).fun_div
    ((((Real.hasDerivAt_cosh t).sub_const 1).const_mul ν).const_add 1) d.ne') ?_
  unfold hst'
  congr 1
  linear_combination ν * Real.cosh_sq t

/-- The steric `h` is strictly increasing for every volume fraction `0 ≤ ν ≤ 1`. -/
theorem hst_pos {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (t : ℝ) : 0 < hst' ν t := by
  have d := hst_den h0 t
  have c := Real.one_le_cosh t
  have : 0 < Real.cosh t * (1 - ν) + ν := by nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr h1)]
  unfold hst'; positivity

lemma hst_zero (ν : ℝ) : hst ν 0 = 0 ∧ hst' ν 0 = 1 := by constructor <;> simp [hst, hst']

end PNP
