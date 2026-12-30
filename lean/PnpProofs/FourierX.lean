import PnpProofs.Channel
import PnpProofs.InfSup

/-! # Fourier coefficients in `x` of fields on the periodic channel -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Wavenumber `2πn/L`. -/
def kn (L : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L

/-- Cosine and sine coefficients (not normalised). -/
def Ac (L : ℝ) (n : ℤ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..L, Real.cos (kn L n * x) * f (x, y)
def As (L : ℝ) (n : ℤ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..L, Real.sin (kn L n * x) * f (x, y)

section
variable {L H : ℝ} {n : ℤ} {f g : ℝ × ℝ → ℝ}

lemma Ac_cont (hf : Continuous f) : Continuous (Ac L n f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 L
lemma As_cont (hf : Continuous f) : Continuous (As L n f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 L

/-- Differentiation in `y` under the integral. -/
lemma param_deriv {w : ℝ → ℝ} (hw : Continuous w) (hf : ContDiff ℝ 1 f) (y : ℝ) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..L, w x * f (x, y)) (∫ x in (0:ℝ)..L, w x * dy f (x, y)) y := by
  have c := hf.continuous
  have cy := cont_dy hf
  have cF : Continuous fun p : ℝ × ℝ => w p.1 * dy f p := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := (0:ℝ)) (b := L)).prod (isCompact_Icc (a := y - 1) (b := y + 1))).exists_bound_of_continuousOn
    cF.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => w x * f (x, y)) (F' := fun y x => w x * dy f (x, y)) (bound := fun _ => C)
    (s := Icc (y - 1) (y + 1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun z => (by fun_prop : Continuous fun x => w x * f (x, z)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun x => w x * f (x, y)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun x => w x * dy f (x, y)).aestronglyMeasurable
    (ae_of_all _ fun x hx z hz => hC (x, z) ⟨uIoc_subset_uIcc hx, hz⟩)
    intervalIntegrable_const (ae_of_all _ fun x _ z _ => (hasDy hf x z).const_mul (w x))).2

lemma Ac_deriv (hf : ContDiff ℝ 1 f) (y : ℝ) : HasDerivAt (Ac L n f) (Ac L n (dy f) y) y :=
  param_deriv (by fun_prop) hf y
lemma As_deriv (hf : ContDiff ℝ 1 f) (y : ℝ) : HasDerivAt (As L n f) (As L n (dy f) y) y :=
  param_deriv (by fun_prop) hf y

lemma kn_L (hL : L ≠ 0) : kn L n * L = n * (2 * Real.pi) := by unfold kn; field_simp

/-- `∂ₓ` acts as multiplication by the wavenumber. -/
lemma Ac_dx (hL : L ≠ 0) (hf : ContDiff ℝ 1 f) (pf : Per L f) (y : ℝ) :
    Ac L n (dx f) y = kn L n * As L n f y := by
  have c := hf.continuous
  have cx := cont_dx hf
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => ((lin_deriv (kn L n) x).cos).fun_mul (hasDx hf x y))
    ((by fun_prop : Continuous fun x => -Real.sin (kn L n * x) * kn L n * f (x, y)
      + Real.cos (kn L n * x) * dx f (x, y)).intervalIntegrable _ _)
  have p := pf 0 y
  rw [zero_add] at p
  rw [kn_L hL, Real.cos_int_mul_two_pi, mul_zero, Real.cos_zero, p, sub_self,
    int_add' (by fun_prop) (by fun_prop)] at i
  have e : ∫ x in (0:ℝ)..L, -Real.sin (kn L n * x) * kn L n * f (x, y) = -(kn L n * As L n f y) := by
    unfold As
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [e] at i
  unfold Ac; linarith

lemma As_dx (hL : L ≠ 0) (hf : ContDiff ℝ 1 f) (_pf : Per L f) (y : ℝ) :
    As L n (dx f) y = -(kn L n * Ac L n f y) := by
  have c := hf.continuous
  have cx := cont_dx hf
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => ((lin_deriv (kn L n) x).sin).fun_mul (hasDx hf x y))
    ((by fun_prop : Continuous fun x => Real.cos (kn L n * x) * kn L n * f (x, y)
      + Real.sin (kn L n * x) * dx f (x, y)).intervalIntegrable _ _)
  have s : Real.sin (n * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (n * 2)
    rw [← this]; congr 1; push_cast; ring
  rw [kn_L hL, s, mul_zero, Real.sin_zero, zero_mul, zero_mul, sub_self,
    int_add' (by fun_prop) (by fun_prop)] at i
  have e : ∫ x in (0:ℝ)..L, Real.cos (kn L n * x) * kn L n * f (x, y) = kn L n * Ac L n f y := by
    unfold Ac
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [e] at i
  unfold As; linarith

lemma Ac_add (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    Ac L n (fun p => f p + g p) y = Ac L n f y + Ac L n g y := by
  unfold Ac
  rw [← int_add' (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr (fun x _ => by ring)
lemma As_add (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    As L n (fun p => f p + g p) y = As L n f y + As L n g y := by
  unfold As
  rw [← int_add' (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr (fun x _ => by ring)
lemma Ac_sub (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    Ac L n (fun p => f p - g p) y = Ac L n f y - Ac L n g y := by
  unfold Ac
  rw [← int_sub' (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr (fun x _ => by ring)
lemma As_sub (hf : Continuous f) (hg : Continuous g) (y : ℝ) :
    As L n (fun p => f p - g p) y = As L n f y - As L n g y := by
  unfold As
  rw [← int_sub' (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr (fun x _ => by ring)

lemma Ac_wall (h : ∀ x, f (x, H) = 0) : Ac L n f H = 0 := by unfold Ac; simp [h]
lemma As_wall (h : ∀ x, f (x, H) = 0) : As L n f H = 0 := by unfold As; simp [h]

/-- Second `y`-derivative in terms of the Laplacian. -/
lemma Ac_lap (hL : L ≠ 0) (hf : ContDiff ℝ 2 f) (pf : Per L f) (y : ℝ) :
    Ac L n (lap f) y = Ac L n (dy (dy f)) y - kn L n ^ 2 * Ac L n f y := by
  have f1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have e : Ac L n (lap f) y = Ac L n (dx (dx f)) y + Ac L n (dy (dy f)) y :=
    Ac_add (cont_dx (cd1_dx hf)) (cont_dy (cd1_dy hf)) y
  rw [e, Ac_dx hL (cd1_dx hf) pf.dx, As_dx hL f1 pf]; ring
lemma As_lap (hL : L ≠ 0) (hf : ContDiff ℝ 2 f) (pf : Per L f) (y : ℝ) :
    As L n (lap f) y = As L n (dy (dy f)) y - kn L n ^ 2 * As L n f y := by
  have f1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have e : As L n (lap f) y = As L n (dx (dx f)) y + As L n (dy (dy f)) y :=
    As_add (cont_dx (cd1_dx hf)) (cont_dy (cd1_dy hf)) y
  rw [e, As_dx hL (cd1_dx hf) pf.dx, Ac_dx hL f1 pf]; ring

/-- Parseval on a line `y = const`. -/
lemma parseval_line (hL : 0 < L) (hf : Continuous f) (y : ℝ) :
    HasSum (fun n : ℤ => Ac L n f y ^ 2 + As L n f y ^ 2) (L * ∫ x in (0:ℝ)..L, f (x, y) ^ 2) := by
  have cfx : Continuous fun x => ((f (x, y) : ℝ) : ℂ) := by fun_prop
  have hm : MemLp (fun x => ((f (x, y) : ℝ) : ℂ)) 2 (volume.restrict (Ioc 0 L)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn cfx.continuousOn
    refine MemLp.of_bound cfx.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hC x (Ioc_subset_Icc_self hx)
  have h := (AddCircle.hasSum_sq_fourierCoeffOn hL hm).mul_left (L ^ 2)
  have co : ∀ n : ℤ, AddCircle.fourierCoeffOn hL (fun x => ((f (x, y) : ℝ) : ℂ)) n
      = ((1 / L * Ac L n f y : ℝ) : ℂ) - ((1 / L * As L n f y : ℝ) : ℂ) * Complex.I := by
    intro n
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have e : ∀ x : ℝ, (AddCircle.fourier (-n) (x : AddCircle (L - 0)) : ℂ) • ((f (x, y) : ℝ) : ℂ)
        = ((Real.cos (kn L n * x) * f (x, y) : ℝ) : ℂ) - ((Real.sin (kn L n * x) * f (x, y) : ℝ) : ℂ) * Complex.I := by
      intro x
      have a : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((L - 0 : ℝ) : ℂ)
          = ((-(kn L n * x) : ℝ) : ℂ) * Complex.I := by
        unfold kn; push_cast; rw [sub_zero]; ring
      rw [AddCircle.fourier_coe_apply, a, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, smul_eq_mul]
      push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => ((Real.cos (kn L n * x) * f (x, y) : ℝ) : ℂ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => ((Real.sin (kn L n * x) * f (x, y) : ℝ) : ℂ) * Complex.I).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    unfold Ac As
    rw [sub_zero, Complex.real_smul]; push_cast; ring
  have nr : ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hL' := hL.ne'
  convert h using 1
  · funext n
    rw [co, nr]; field_simp
  · rw [sub_zero, smul_eq_mul]
    have : ∫ x in (0:ℝ)..L, ‖((f (x, y) : ℝ) : ℂ)‖ ^ 2 = ∫ x in (0:ℝ)..L, f (x, y) ^ 2 :=
      intervalIntegral.integral_congr (fun x _ => by simp)
    rw [this]; field_simp

/-- **Parseval** on the channel. -/
lemma parseval (hL : 0 < L) (hH : 0 < H) (hf : Continuous f) :
    HasSum (fun n : ℤ => ∫ y in (0:ℝ)..H, (Ac L n f y ^ 2 + As L n f y ^ 2)) (L * nrmΩ L H f ^ 2) := by
  have ca : ∀ n : ℤ, Continuous fun y => Ac L n f y ^ 2 + As L n f y ^ 2 := fun n =>
    ((Ac_cont hf).pow 2).add ((As_cont hf).pow 2)
  have cI : Continuous fun y => L * ∫ x in (0:ℝ)..L, f (x, y) ^ 2 :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 L)
  have tot : L * nrmΩ L H f ^ 2 = ∫ y in (0:ℝ)..H, L * ∫ x in (0:ℝ)..L, f (x, y) ^ 2 := by
    rw [nrmΩ_sq, fubini' (f := fun p => f p ^ 2) hL.le hH.le (hf.pow 2), intervalIntegral.integral_const_mul]
  rw [tot]
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := H)).exists_bound_of_continuousOn cI.continuousOn
  unfold HasSum
  have sw : (fun s : Finset ℤ => ∑ n ∈ s, ∫ y in (0:ℝ)..H, (Ac L n f y ^ 2 + As L n f y ^ 2))
      = fun s : Finset ℤ => ∫ y in (0:ℝ)..H, ∑ n ∈ s, (Ac L n f y ^ 2 + As L n f y ^ 2) := by
    funext s
    rw [intervalIntegral.integral_finsetSum (fun n _ => (ca n).intervalIntegrable _ _)]
  rw [sw]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => (continuous_finsetSum s fun n _ => ca n).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun y hy => ?_) intervalIntegrable_const
    (ae_of_all _ fun y _ => parseval_line hL hf y)
  have a : ∑ n ∈ s, (Ac L n f y ^ 2 + As L n f y ^ 2) ≤ L * ∫ x in (0:ℝ)..L, f (x, y) ^ 2 :=
    sum_le_hasSum s (fun n _ => by positivity) (parseval_line hL hf y)
  have b := hC y (uIoc_subset_uIcc hy)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by positivity)]
  exact a.trans ((le_abs_self _).trans b)

end
end PNP
