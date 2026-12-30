import PnpProofs.OneField

/-! # Bound (Ubound) for the mean electroosmotic velocity in a slit -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Smooth `|t|` (minus `ε`) and its derivative, the smooth sign function. -/
def sabs (ε t : ℝ) : ℝ := √(t ^ 2 + ε ^ 2) - ε
def sgnε (ε t : ℝ) : ℝ := t / √(t ^ 2 + ε ^ 2)
def sgnε' (ε t : ℝ) : ℝ := ε ^ 2 / (√(t ^ 2 + ε ^ 2)) ^ 3

section
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma root_pos (t : ℝ) : 0 < √(t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
lemma root_sq (t : ℝ) : √(t ^ 2 + ε ^ 2) ^ 2 = t ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)

lemma root_deriv (t : ℝ) : HasDerivAt (fun t => √(t ^ 2 + ε ^ 2)) (sgnε ε t) t := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  convert h.sqrt (by positivity) using 1
  unfold sgnε
  have := (root_pos hε t).ne'
  field_simp

lemma sabs_deriv (t : ℝ) : HasDerivAt (sabs ε) (sgnε ε t) t := (root_deriv hε t).sub_const ε

lemma sgn_deriv (t : ℝ) : HasDerivAt (sgnε ε) (sgnε' ε t) t := by
  have h0 := (root_pos hε t).ne'
  refine HasDerivAt.congr_deriv (f := sgnε ε) ((hasDerivAt_id' t).fun_div (root_deriv hε t) h0) ?_
  have h2 := root_sq hε t
  unfold sgnε sgnε'
  field_simp
  linarith

lemma sgn'_cont : Continuous (sgnε' ε) := by
  have b : Continuous (fun t : ℝ => √(t ^ 2 + ε ^ 2) ^ 3) := by fun_prop
  exact (continuous_const (y := ε ^ 2)).div b (fun t => (pow_pos (root_pos hε t) 3).ne')

lemma sgn_cont : Continuous (sgnε ε) :=
  continuous_iff_continuousAt.mpr (fun x => (sgn_deriv hε x).continuousAt)
lemma sabs_cont : Continuous (sabs ε) :=
  continuous_iff_continuousAt.mpr (fun x => (sabs_deriv hε x).continuousAt)
lemma sgn'_nonneg (t : ℝ) : 0 ≤ sgnε' ε t := by
  have := root_pos hε t
  unfold sgnε'; positivity
omit hε in
lemma sgn_zero : sgnε ε 0 = 0 := by simp [sgnε]

lemma root_le (t : ℝ) : √(t ^ 2 + ε ^ 2) ≤ |t| + ε :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs t, abs_nonneg t]⟩
lemma le_root (t : ℝ) : |t| ≤ √(t ^ 2 + ε ^ 2) :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)

lemma sabs_le (t : ℝ) : sabs ε t ≤ |t| := by have := root_le hε t; unfold sabs; linarith
lemma le_sabs (t : ℝ) : |t| - ε ≤ sabs ε t := by have := le_root hε t; unfold sabs; linarith
lemma sgn_abs_le (t : ℝ) : |sgnε ε t| ≤ 1 := by
  unfold sgnε
  rw [abs_div, abs_of_pos (root_pos hε t), div_le_one (root_pos hε t)]
  exact le_root hε t
lemma mul_sgn (t : ℝ) : |t| - ε ≤ t * sgnε ε t := by
  have h0 := root_pos hε t
  have h1 := root_le hε t
  have h2 := le_root hε t
  have h3 := root_sq hε t
  unfold sgnε
  rw [← mul_div_assoc, le_div_iff₀ h0]
  rcases le_total |t| ε with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) h0.le, sq_nonneg t]
  · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h), sq_abs t, sq_nonneg ε]
lemma mul_sgn_nonneg (t : ℝ) : 0 ≤ t * sgnε ε t := by
  have := root_pos hε t
  unfold sgnε
  rw [← mul_div_assoc]
  exact div_nonneg (mul_self_nonneg t) this.le
end

namespace Setup
variable {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K : ℝ} {v v' v'' φ φ' φ'' : ℝ → ℝ}

/-- `|e(0)| + ∫|e| ≤ ∫ (e^{-√m x/λ}/(λ√m) + 1/m) |r|`. -/
theorem wall_l1 (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0) (h1 : v 1 = 0) :
    |v 0 - φ 0| + ∫ x in (0:ℝ)..1, |v x - φ x| ≤
      ∫ x in (0:ℝ)..1, (Real.exp (-√m * x / lam) / (lam * √m) + 1 / m) * |res h lam v v'' x| := by
  have hm := S.m_pos
  have hl := S.lam_pos
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hss : √m ^ 2 = m := Real.sq_sqrt hm.le
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = √m / lam := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  have hκl : lam ^ 2 * κ ^ 2 = m := by rw [hκd, div_pow, hss]; field_simp
  -- weight
  set G : ℝ → ℝ := fun x => κ * Real.exp (-κ * x) with hG
  set P : ℝ → ℝ := fun x => (1 + G x) / m with hP
  set P' : ℝ → ℝ := fun x => -(κ ^ 2 * Real.exp (-κ * x)) / m with hP'
  have dP : ∀ t, HasDerivAt P (P' t) t := by
    intro t
    convert ((((lin_deriv (-κ) t).exp).const_mul κ).const_add 1).div_const m using 1
    simp only [hP']; ring
  have dP' : ∀ t, HasDerivAt P' (κ ^ 2 * G t / m) t := by
    intro t
    convert ((((lin_deriv (-κ) t).exp).const_mul (κ ^ 2)).fun_neg).div_const m using 1
    simp only [hG]; ring
  have cG : Continuous G := by simp only [hG]; fun_prop
  have cP : Continuous P := by simp only [hP]; fun_prop
  have cP' : Continuous P' := by simp only [hP']; fun_prop
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [hG]; positivity
  have hP0 : ∀ x, 0 ≤ P x := fun x => by have := hG0 x; simp only [hP]; positivity
  have hmP : ∀ x, m * P x = 1 + G x := fun x => by simp only [hP]; field_simp
  have hwt : ∀ x, Real.exp (-√m * x / lam) / (lam * √m) + 1 / m = P x := by
    intro x
    have : -√m * x / lam = -κ * x := by rw [hκd]; ring
    rw [this]
    simp only [hP, hG]
    have : 1 / (lam * √m) = κ / m := by
      rw [hκd]; nth_rewrite 3 [← hss]; field_simp
    calc _ = 1 / (lam * √m) * Real.exp (-κ * x) + 1 / m := by ring
      _ = _ := by rw [this]; ring
  simp_rw [hwt]
  have E := SetupC.errH2 S
  set e : ℝ → ℝ := fun x => v x - φ x with he
  set e' : ℝ → ℝ := fun x => v' x - φ' x with he'
  have ce := E.cont
  have ce' := E.cont'
  have e1 : e 1 = 0 := by simp [he, h1, S.sol.right]
  have e0' : e' 0 = 0 := by simp only [he', S.sol.left]; linarith
  have Lr := SetupC.resL2 S
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x in (0:ℝ)..1, (1 + G x) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]; exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by linarith [hG0 x])
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set ε := η / (M + 2) with hεd
  have hε : 0 < ε := by positivity
  have en := E.energy (sgn_deriv hε) (sgn'_cont hε) dP cP'
  rw [e1, e0', sgn_zero] at en
  simp only [zero_mul, mul_zero, sub_self, zero_sub] at en
  have cj : ContinuousOn (fun x => sgnε ε (e x)) (Icc 0 1) := (sgn_cont hε).comp_continuousOn ce
  have cj' : ContinuousOn (fun x => sgnε' ε (e x)) (Icc 0 1) := (sgn'_cont hε).comp_continuousOn ce
  have cJ : ContinuousOn (fun x => sabs ε (e x)) (Icc 0 1) := (sabs_cont hε).comp_continuousOn ce
  -- primitive for `J(e) P'`
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun x => sabs ε (e x) * P' x)
    (f' := fun x => sgnε ε (e x) * e' x * P' x + sabs ε (e x) * (κ ^ 2 * G x / m)) (by norm_num)
    (cJ.mul cP'.continuousOn)
    (fun x hx => ((sabs_deriv hε (e x)).comp x (E.hasDeriv hx)).mul (dP' x))
    (cont_ii (((cj.mul ce').mul cP'.continuousOn).add (cJ.mul (by fun_prop))))
  have i1 : IntervalIntegrable (fun x => sgnε ε (e x) * e' x * P' x) volume 0 1 :=
    cont_ii (((cj.mul ce').mul cP'.continuousOn))
  have i2 : IntervalIntegrable (fun x => sabs ε (e x) * (κ ^ 2 * G x / m)) volume 0 1 :=
    cont_ii (cJ.mul (by fun_prop))
  rw [intervalIntegral.integral_add i1 i2] at J
  have sab0 : sabs ε 0 = 0 := by simp [sabs, Real.sqrt_sq hε.le]
  have P'0 : lam ^ 2 * P' 0 = -1 := by
    simp only [hP', mul_zero, Real.exp_zero, mul_one]
    rw [mul_div_assoc', mul_neg, hκl]; field_simp
  rw [e1, sab0, zero_mul, zero_sub] at J
  -- upper bound of `λ² ∫ e'' j(e) P`
  have ub : lam ^ 2 * ∫ x in (0:ℝ)..1, (v'' x - φ'' x) * (sgnε ε (e x) * P x)
      ≤ -sabs ε (e 0) + ∫ x in (0:ℝ)..1, sabs ε (e x) * G x := by
    have s1 : ∫ x in (0:ℝ)..1, e' x * (sgnε' ε (e x) * e' x * P x + sgnε ε (e x) * P' x)
        ≥ ∫ x in (0:ℝ)..1, sgnε ε (e x) * e' x * P' x := by
      refine intervalIntegral.integral_mono_on (by norm_num) i1
        (cont_ii (ce'.mul (((cj'.mul ce').mul cP.continuousOn).add (cj.mul cP'.continuousOn))))
        (fun x _ => ?_)
      have := mul_nonneg (mul_nonneg (sgn'_nonneg hε (e x)) (hP0 x)) (mul_self_nonneg (e' x))
      nlinarith
    have s2 : lam ^ 2 * ∫ x in (0:ℝ)..1, sabs ε (e x) * (κ ^ 2 * G x / m)
        = ∫ x in (0:ℝ)..1, sabs ε (e x) * G x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      show lam ^ 2 * (sabs ε (e x) * (κ ^ 2 * G x / m)) = sabs ε (e x) * G x
      calc _ = (lam ^ 2 * κ ^ 2) * (sabs ε (e x) * G x) / m := by ring
        _ = _ := by rw [hκl]; field_simp
    have s3 : lam ^ 2 * (sabs ε (e 0) * P' 0) = -sabs ε (e 0) := by
      calc _ = sabs ε (e 0) * (lam ^ 2 * P' 0) := by ring
        _ = _ := by rw [P'0]; ring
    rw [en, ← s2]
    have hl2 : 0 ≤ lam ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left s1 hl2]
  -- lower bound
  have Lj : L2 (fun x => sgnε ε (e x) * P x) := L2.of_cont (cj.mul cP.continuousOn)
  have cab : ContinuousOn (fun x => |e x|) (Icc 0 1) := ce.abs
  have irP : IntervalIntegrable (fun x => P x * |res h lam v v'' x|) volume 0 1 :=
    L2.ii_mul (L2.of_cont cP.continuousOn) Lr.abs
  have iaG : IntervalIntegrable (fun x => (1 + G x) * (|e x| - ε)) volume 0 1 :=
    cont_ii ((by fun_prop : Continuous fun x => 1 + G x).continuousOn.mul (cab.sub continuousOn_const))
  have lb : ∫ x in (0:ℝ)..1, ((1 + G x) * (|e x| - ε) - P x * |res h lam v v'' x|)
      ≤ ∫ x in (0:ℝ)..1, lam ^ 2 * ((v'' x - φ'' x) * (sgnε ε (e x) * P x)) := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) (iaG.sub irP) ((E.sq.ii_mul Lj).const_mul _) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [SetupC.pointwise S] with x hx
    show (1 + G x) * (|e x| - ε) - P x * |res h lam v v'' x| ≤
      lam ^ 2 * ((v'' x - φ'' x) * (sgnε ε (e x) * P x))
    have hr0 := root_pos hε (e x)
    have a1 : (res h lam v v'' x + m * e x) * sgnε ε (e x)
        ≤ lam ^ 2 * (v'' x - φ'' x) * sgnε ε (e x) := by
      rcases le_total 0 (e x) with hs | hs
      · exact mul_le_mul_of_nonneg_right (hx.1 hs) (div_nonneg hs hr0.le)
      · exact mul_le_mul_of_nonpos_right (hx.2 hs) (div_nonpos_of_nonpos_of_nonneg hs hr0.le)
    have a2 : -|res h lam v v'' x| ≤ res h lam v v'' x * sgnε ε (e x) := by
      have := neg_abs_le (res h lam v v'' x * sgnε ε (e x))
      rw [abs_mul] at this
      nlinarith [sgn_abs_le hε (e x), abs_nonneg (res h lam v v'' x)]
    have a3 := mul_le_mul_of_nonneg_left (mul_sgn hε (e x)) hm.le
    have a4 : m * (|e x| - ε) - |res h lam v v'' x| ≤ lam ^ 2 * (v'' x - φ'' x) * sgnε ε (e x) := by
      linarith
    have a5 := mul_le_mul_of_nonneg_right a4 (hP0 x)
    rw [← hmP]
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub iaG irP] at lb
  have iG : IntervalIntegrable (fun x => sabs ε (e x) * G x) volume 0 1 :=
    cont_ii (cJ.mul cG.continuousOn)
  have i1G : IntervalIntegrable (fun x => 1 + G x) volume 0 1 := (by fun_prop : Continuous fun x => 1 + G x).intervalIntegrable _ _
  have fin : ∫ x in (0:ℝ)..1, |e x| ≤ (∫ x in (0:ℝ)..1, (1 + G x) * (|e x| - ε))
      - (∫ x in (0:ℝ)..1, sabs ε (e x) * G x) + ε * M := by
    rw [hM, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iaG iG, ← intervalIntegral.integral_add (iaG.sub iG) (i1G.const_mul _)]
    refine intervalIntegral.integral_mono_on (by norm_num) (cont_ii cab) ((iaG.sub iG).add (i1G.const_mul _))
      (fun x _ => ?_)
    nlinarith [mul_le_mul_of_nonneg_right (sabs_le hε (e x)) (hG0 x)]
  have z := le_sabs hε (e 0)
  have hη2 : ε * (M + 2) = η := by rw [hεd]; field_simp
  show |e 0| + ∫ x in (0:ℝ)..1, |e x| ≤ _
  nlinarith

/-- **Eq. (Ubound)** of the paper: `U = ∫₀¹ (φ(0) - φ) dx`. -/
theorem mean_velocity (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0)
    (h1 : v 1 = 0) :
    |(∫ x in (0:ℝ)..1, (v 0 - v x)) - ∫ x in (0:ℝ)..1, (φ 0 - φ x)| ≤
      ∫ x in (0:ℝ)..1, (Real.exp (-√m * x / lam) / (lam * √m) + 1 / m) * |res h lam v v'' x| := by
  refine le_trans ?_ (S.wall_l1 h0 h1)
  have iv := cont_ii S.hv.cont
  have iφ := cont_ii S.sol.h2.cont
  have : (∫ x in (0:ℝ)..1, (v 0 - v x)) - ∫ x in (0:ℝ)..1, (φ 0 - φ x)
      = (v 0 - φ 0) - ∫ x in (0:ℝ)..1, (v x - φ x) := by
    rw [intervalIntegral.integral_sub (by simp) iv, intervalIntegral.integral_sub (by simp) iφ, intervalIntegral.integral_sub iv iφ]
    simp; ring
  rw [this]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)

end Setup
end PNP
