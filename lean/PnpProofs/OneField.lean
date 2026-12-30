import PnpProofs.TestFunctions

/-!
# Lemma (maximum principle) and Theorem 1 (one-field bound) of the paper
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Lebesgue measure on `(0,1)`. -/
abbrev μI : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

/-- `φ ∈ H²(0,1)` solves `λ² φ'' = h(φ)`, `φ'(0) = -K`, `φ(1) = c`. The paper has `c = 0`; the
general value is used only as a tool for the half line. -/
structure IsPBc (c : ℝ) (h : ℝ → ℝ) (lam K : ℝ) (φ φ' φ'' : ℝ → ℝ) : Prop where
  h2 : IsH2 φ φ' φ''
  eq : ∀ᵐ x ∂μI, lam ^ 2 * φ'' x = h (φ x)
  left : φ' 0 = -K
  right : φ 1 = c

/-- `λ² φ'' = h(φ)`, `φ'(0) = -K`, `φ(1) = 0`  (eq. (pb) of the paper). -/
abbrev IsPB := IsPBc 0

/-- One-sided maximum principle. -/
lemma onesided_sup {g g' g'' : ℝ → ℝ} (h : IsH2 g g' g'') {lam m : ℝ} (hm : 0 < m)
    (h1 : g 1 ≤ 0) (h0 : 0 ≤ g' 0)
    (hpos : ∀ᵐ x ∂μI, 0 < g x → m * g x ≤ lam ^ 2 * g'' x) :
    ∀ x ∈ Icc (0:ℝ) 1, g x ≤ 0 := by
  intro x hx
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have H := onesided h (ρ := fun _ => 0) (lam := lam) hε hm.le (L2.of_cont continuousOn_const) h1 h0
    (by simpa using hpos)
  simp only [zero_mul, intervalIntegral.integral_zero] at H
  have cψ : ContinuousOn (fun x => pp ε (g x) ^ 2) (Icc 0 1) :=
    ((pp_cont hε).comp_continuousOn h.cont).pow 2
  have hz : pp ε (g x) = 0 := by
    by_contra hne
    have : 0 < ∫ x in (0:ℝ)..1, pp ε (g x) ^ 2 :=
      intervalIntegral.integral_pos (by norm_num) cψ (fun _ _ => sq_nonneg _)
        ⟨x, hx, by positivity⟩
    nlinarith
  have := le_pp hε (g x)
  linarith

/-- **Lemma (maximum principle)** of the paper. No boundedness of `q` is needed. -/
theorem lemma_mp {q d d' d'' : ℝ → ℝ} {lam : ℝ} (hq : ∀ᵐ x ∂μI, 1 ≤ q x)
    (hd : IsH2 d d' d'') (hle : ∀ᵐ x ∂μI, lam ^ 2 * d'' x - q x * d x ≤ 0)
    (h0 : d' 0 ≤ 0) (h1 : 0 ≤ d 1) : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ d x := by
  intro x hx
  have := onesided_sup (lam := lam) hd.neg one_pos (by linarith) (by linarith) (by
    filter_upwards [hq, hle] with x a b hneg
    nlinarith) x hx
  linarith

/-- `h' ≥ m` on an interval gives strong monotonicity there. -/
lemma strong_mono {h h' : ℝ → ℝ} {I : Set ℝ} {m : ℝ} (hI : I.OrdConnected)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hmI : ∀ t ∈ I, m ≤ h' t) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) : m * (b - a) ≤ h b - h a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hh t).continuousAt.continuousWithinAt)
    (fun t _ => (hh t).differentiableAt.differentiableWithinAt) ?_ a (left_mem_Icc.mpr hab) b
    (right_mem_Icc.mpr hab) hab
  intro t ht
  rw [(hh t).deriv]
  exact hmI t (hI.out ha hb (interior_subset ht))

/-! ### The barrier -/

/-- Boundary-layer barrier for the boundary errors `b₀`, `b₁`. -/
def bar (κ A₀ A₁ x : ℝ) : ℝ := A₀ * Real.exp (-κ * x) + A₁ * (Real.cosh (κ * x) / Real.cosh κ)
def bar' (κ A₀ A₁ x : ℝ) : ℝ :=
  A₀ * (-κ * Real.exp (-κ * x)) + A₁ * (κ * Real.sinh (κ * x) / Real.cosh κ)

lemma lin_deriv (κ x : ℝ) : HasDerivAt (fun x => κ * x) κ x := by
  simpa using (hasDerivAt_id' x).const_mul κ

lemma bar_deriv (κ A₀ A₁ x : ℝ) : HasDerivAt (bar κ A₀ A₁) (bar' κ A₀ A₁ x) x := by
  have a := ((lin_deriv (-κ) x).exp).const_mul A₀
  have b := (((lin_deriv κ x).cosh).div_const (Real.cosh κ)).const_mul A₁
  refine HasDerivAt.congr_deriv (f := bar κ A₀ A₁) (a.fun_add b) ?_
  unfold bar'; ring

lemma bar'_deriv (κ A₀ A₁ x : ℝ) :
    HasDerivAt (bar' κ A₀ A₁) (κ ^ 2 * bar κ A₀ A₁ x) x := by
  have a := (((lin_deriv (-κ) x).exp).const_mul (-κ)).const_mul A₀
  have b := ((((lin_deriv κ x).sinh).const_mul κ).div_const (Real.cosh κ)).const_mul A₁
  refine HasDerivAt.congr_deriv (f := bar' κ A₀ A₁) (a.fun_add b) ?_
  unfold bar; ring

lemma bar_cont (κ A₀ A₁ : ℝ) : Continuous (bar κ A₀ A₁) :=
  continuous_iff_continuousAt.mpr (fun x => (bar_deriv κ A₀ A₁ x).continuousAt)

lemma bar_h2 (κ A₀ A₁ : ℝ) :
    IsH2 (bar κ A₀ A₁) (bar' κ A₀ A₁) (fun x => κ ^ 2 * bar κ A₀ A₁ x) :=
  IsH2.of_deriv (bar_deriv κ A₀ A₁) (bar'_deriv κ A₀ A₁) (continuous_const.mul (bar_cont _ _ _))

lemma bar_nonneg {κ A₀ A₁ : ℝ} (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (x : ℝ) : 0 ≤ bar κ A₀ A₁ x := by
  have := Real.cosh_pos (κ * x)
  have := Real.cosh_pos κ
  unfold bar; positivity

lemma bar_one {κ A₀ A₁ : ℝ} (h0 : 0 ≤ A₀) : A₁ ≤ bar κ A₀ A₁ 1 := by
  have := (Real.cosh_pos κ).ne'
  have h2 := Real.exp_pos (-κ * 1)
  unfold bar
  rw [mul_one κ, div_self this]
  nlinarith [mul_nonneg h0 h2.le]

lemma bar'_zero (κ A₀ A₁ : ℝ) : bar' κ A₀ A₁ 0 = -(κ * A₀) := by simp [bar']; ring

lemma bar_le {κ A₀ A₁ : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    bar κ A₀ A₁ x ≤ A₀ + A₁ := by
  have e1 : Real.exp (-κ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
  have e2 : Real.cosh (κ * x) / Real.cosh κ ≤ 1 := by
    rw [div_le_one (Real.cosh_pos κ), Real.cosh_le_cosh, abs_of_nonneg (by nlinarith [hx.1]),
      abs_of_pos hκ]
    nlinarith [hx.2]
  unfold bar
  nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_left e2 h1]

lemma nrm_exp_le {κ : ℝ} (hκ : 0 < κ) : ∫ x in (0:ℝ)..1, Real.exp (-κ * x) ^ 2 ≤ 1 / (2 * κ) := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => -(1 / (2 * κ)) * Real.exp (-κ * x) ^ 2)
      (Real.exp (-κ * x) ^ 2) x := by
    intro x _
    have := (((lin_deriv (-κ) x).exp).fun_pow 2).const_mul (-(1 / (2 * κ)))
    convert this using 1
    field_simp
    norm_num [mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 ≤ 1 / (2 * κ) * Real.exp (-κ * 1) ^ 2 := by positivity
  simp only [mul_zero, Real.exp_zero]
  linarith

lemma nrm_cosh_le {κ : ℝ} (hκ : 0 < κ) :
    ∫ x in (0:ℝ)..1, (Real.cosh (κ * x) / Real.cosh κ) ^ 2 ≤ 1 / κ := by
  have hc := Real.cosh_pos κ
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun x => (x / 2 + Real.sinh (κ * x) * Real.cosh (κ * x) / (2 * κ)) / Real.cosh κ ^ 2)
      ((Real.cosh (κ * x) / Real.cosh κ) ^ 2) x := by
    intro x _
    have := ((((hasDerivAt_id' x).div_const 2).fun_add
      ((((lin_deriv κ x).sinh).fun_mul ((lin_deriv κ x).cosh)).div_const (2 * κ))).div_const
        (Real.cosh κ ^ 2))
    convert this using 1
    have hs := Real.cosh_sq (κ * x)
    field_simp
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_zero, Real.sinh_zero, zero_mul, zero_div, add_zero, sub_zero]
  have h1 : κ ≤ Real.sinh κ := Real.self_le_sinh_iff.mpr hκ.le
  have h2 : Real.sinh κ < Real.cosh κ := Real.sinh_lt_cosh κ
  have h3 : 1 ≤ Real.cosh κ := Real.one_le_cosh κ
  have h4 : κ ≤ Real.sinh κ * Real.cosh κ := by nlinarith
  rw [div_le_div_iff₀ (by positivity) hκ]
  have : (1 / 2 + Real.sinh κ * Real.cosh κ / (2 * κ)) * κ
      = (κ + Real.sinh κ * Real.cosh κ) / 2 := by field_simp
  rw [this]
  nlinarith

/-- Hypotheses of Theorem 1: `h ∈ C¹`, `h' ≥ m > 0` on an interval `I` that contains the ranges of
`v` and `φ*`; `v ∈ H²(0,1)`; `φ*` is the exact solution. -/
structure SetupC (c : ℝ) (h h' : ℝ → ℝ) (I : Set ℝ) (m lam K : ℝ) (v v' v'' φ φ' φ'' : ℝ → ℝ) : Prop where
  lam_pos : 0 < lam
  m_pos : 0 < m
  ival : I.OrdConnected
  deriv : ∀ t, HasDerivAt h (h' t) t
  cont : Continuous h'
  lower : ∀ t ∈ I, m ≤ h' t
  hv : IsH2 v v' v''
  sol : IsPBc c h lam K φ φ' φ''
  vI : ∀ x ∈ Icc (0:ℝ) 1, v x ∈ I
  φI : ∀ x ∈ Icc (0:ℝ) 1, φ x ∈ I

/-- The setting of Theorem 1: `φ*(1) = 0`. -/
abbrev Setup := SetupC 0

/-- The residual `r = λ² v'' - h(v)`. -/
def res (h : ℝ → ℝ) (lam : ℝ) (v v'' : ℝ → ℝ) (x : ℝ) : ℝ := lam ^ 2 * v'' x - h (v x)

namespace SetupC
variable {c : ℝ} {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K : ℝ} {v v' v'' φ φ' φ'' : ℝ → ℝ}

lemma hcont (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') : Continuous h :=
  continuous_iff_continuousAt.mpr (fun x => (S.deriv x).continuousAt)

lemma resL2 (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') : L2 (res h lam v v'') :=
  (S.hv.sq.const_mul (lam ^ 2)).sub (L2.of_cont (S.hcont.comp_continuousOn S.hv.cont))

lemma errH2 (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') :
    IsH2 (fun x => v x - φ x) (fun x => v' x - φ' x) (fun x => v'' x - φ'' x) := S.hv.sub S.sol.h2

/-- Pointwise lower bounds for `λ² e''` where `e = v - φ*` has a sign. -/
lemma pointwise (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') :
    ∀ᵐ x ∂μI, (0 ≤ v x - φ x → res h lam v v'' x + m * (v x - φ x) ≤ lam ^ 2 * (v'' x - φ'' x)) ∧
      (v x - φ x ≤ 0 → lam ^ 2 * (v'' x - φ'' x) ≤ res h lam v v'' x + m * (v x - φ x)) := by
  filter_upwards [S.sol.eq, ae_restrict_mem measurableSet_Ioc] with x hx hm
  have hI := Ioc_subset_Icc_self hm
  unfold res
  constructor <;> intro hs
  · have := strong_mono S.ival S.deriv S.lower (S.φI x hI) (S.vI x hI) (by linarith)
    linarith
  · have := strong_mono S.ival S.deriv S.lower (S.vI x hI) (S.φI x hI) (by linarith)
    linarith

/-- **Theorem 1 (ii)**: the sup bound. `R` is any (essential) bound of `|r|`. -/
theorem sup_bound (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') {R : ℝ}
    (hR : ∀ᵐ x ∂μI, |res h lam v v'' x| ≤ R) :
    ∀ x ∈ Icc (0:ℝ) 1, |v x - φ x| ≤ R / m + lam * |v' 0 + K| / √m + |v 1 - c| := by
  have hm := S.m_pos
  have hl := S.lam_pos
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hss : √m ^ 2 = m := Real.sq_sqrt hm.le
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = √m / lam := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  have hκl : lam ^ 2 * κ ^ 2 = m := by rw [hκd, div_pow, hss]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = |v' 0 + K| / κ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hκA : κ * A = |v' 0 + K| := by rw [hA]; field_simp
  have hAe : A = lam * |v' 0 + K| / √m := by rw [hA, hκd]; field_simp
  have hB := bar_h2 κ A |v 1 - c|
  have hBn := bar_nonneg (κ := κ) hA0 (abs_nonneg (v 1 - c))
  have hB1 := bar_one (κ := κ) (A₁ := |v 1 - c|) hA0
  have hB0 := bar'_zero κ A |v 1 - c|
  have hR0 : 0 ≤ R := by
    have hne : (ae μI).NeBot := by
      rw [ae_neBot]; intro h0
      have := congrArg (fun μ => μ univ) h0
      simp at this
    obtain ⟨x, hx⟩ := hR.exists
    exact (abs_nonneg _).trans hx
  have hRm : m * (R / m) = R := by field_simp
  have hRm0 : 0 ≤ R / m := by positivity
  have hcst : IsH2 (fun _ => R / m) (fun _ => 0) (fun _ => 0) :=
    IsH2.of_deriv (fun x => hasDerivAt_const x _) (fun x => hasDerivAt_const x _) continuous_const
  have hl' := S.sol.left
  have hr' := S.sol.right
  intro x hx
  have hBx := bar_le hκ hA0 (abs_nonneg (v 1 - c)) hx
  have up := onesided_sup (lam := lam) ((S.errH2.sub hB).sub hcst) hm
    (by simp only [hr']; linarith [le_abs_self (v 1 - c)])
    (by simp only [hl', hB0]; linarith [neg_abs_le (v' 0 + K)]) (by
      filter_upwards [S.pointwise, hR] with y hy hRy hpos
      have h1 := hy.1 (by linarith [hBn y])
      have h2 := neg_abs_le (res h lam v v'' y)
      have h3 : lam ^ 2 * (κ ^ 2 * bar κ A |v 1 - c| y) = m * bar κ A |v 1 - c| y := by rw [← hκl]; ring
      nlinarith) x hx
  have dn := onesided_sup (lam := lam) ((S.errH2.neg.sub hB).sub hcst) hm
    (by simp only [hr']; linarith [neg_abs_le (v 1 - c)])
    (by simp only [hl', hB0]; linarith [le_abs_self (v' 0 + K)]) (by
      filter_upwards [S.pointwise, hR] with y hy hRy hpos
      have h1 := hy.2 (by linarith [hBn y])
      have h2 := le_abs_self (res h lam v v'' y)
      have h3 : lam ^ 2 * (κ ^ 2 * bar κ A |v 1 - c| y) = m * bar κ A |v 1 - c| y := by rw [← hκl]; ring
      nlinarith) x hx
  rw [← hAe]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `L²` bound with the norm of the barrier. -/
lemma l2_core (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') {κ A : ℝ} (hκl : lam ^ 2 * κ ^ 2 = m)
    (hA0 : 0 ≤ A) (hκA : κ * A = |v' 0 + K|) :
    nrm (fun x => v x - φ x) ≤ nrm (res h lam v v'') / m + nrm (bar κ A |v 1 - c|) := by
  have hm := S.m_pos
  have hB := bar_h2 κ A |v 1 - c|
  have hBn := bar_nonneg (κ := κ) hA0 (abs_nonneg (v 1 - c))
  have hB1 := bar_one (κ := κ) (A₁ := |v 1 - c|) hA0
  have hB0 := bar'_zero κ A |v 1 - c|
  have hl' := S.sol.left
  have hr' := S.sol.right
  have Lr := S.resL2
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have gp := S.errH2.sub hB
  have gn := S.errH2.neg.sub hB
  have h3 : ∀ y, lam ^ 2 * (κ ^ 2 * bar κ A |v 1 - c| y) = m * bar κ A |v 1 - c| y := by
    intro y; rw [← hκl]; ring
  have up := onesided (lam := lam) (m := m) (ρ := fun x => -res h lam v v'' x) gp hε hm.le Lr.neg
    (by simp only [hr']; linarith [le_abs_self (v 1 - c)])
    (by simp only [hl', hB0]; linarith [neg_abs_le (v' 0 + K)]) (by
      filter_upwards [S.pointwise] with y hy hpos
      have h1 := hy.1 (by linarith [hBn y])
      have := h3 y
      nlinarith)
  have dn := onesided (lam := lam) (m := m) (ρ := fun x => res h lam v v'' x) gn hε hm.le Lr
    (by simp only [hr']; linarith [neg_abs_le (v 1 - c)])
    (by simp only [hl', hB0]; linarith [le_abs_self (v' 0 + K)]) (by
      filter_upwards [S.pointwise] with y hy hpos
      have h1 := hy.2 (by linarith [hBn y])
      have := h3 y
      nlinarith)
  set p : ℝ → ℝ := fun x => pp ε (v x - φ x - bar κ A |v 1 - c| x) with hp
  set n : ℝ → ℝ := fun x => pp ε (-(v x - φ x) - bar κ A |v 1 - c| x) with hn
  have Lp : L2 p := L2.of_cont ((pp_cont hε).comp_continuousOn gp.cont)
  have Ln : L2 n := L2.of_cont ((pp_cont hε).comp_continuousOn gn.cont)
  have Lpn : L2 (fun x => p x + n x) := Lp.add Ln
  have hp0 : ∀ x, 0 ≤ p x := fun x => pp_nonneg hε _
  have hn0 : ∀ x, 0 ≤ n x := fun x => pp_nonneg hε _
  have hpn : ∀ x, p x * n x = 0 := by
    intro x
    rcases le_total (v x - φ x) 0 with hs | hs
    · have : p x = 0 := pp_of_nonpos (by linarith [hBn x])
      rw [this, zero_mul]
    · have : n x = 0 := pp_of_nonpos (by linarith [hBn x])
      rw [this, mul_zero]
  have hsq : ∫ x in (0:ℝ)..1, (p x + n x) ^ 2
      = (∫ x in (0:ℝ)..1, p x ^ 2) + ∫ x in (0:ℝ)..1, n x ^ 2 := by
    rw [← intervalIntegral.integral_add Lp.ii_sq Ln.ii_sq]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have := hpn x
    show (p x + n x) ^ 2 = p x ^ 2 + n x ^ 2
    nlinarith
  have Lar : L2 (fun x => |res h lam v v'' x|) := Lr.abs
  have hbd : m * nrm (fun x => p x + n x) ^ 2 ≤
      nrm (res h lam v v'') * nrm (fun x => p x + n x) := by
    calc m * nrm (fun x => p x + n x) ^ 2
        = m * (∫ x in (0:ℝ)..1, p x ^ 2) + m * ∫ x in (0:ℝ)..1, n x ^ 2 := by
          rw [nrm_sq, hsq, mul_add]
      _ ≤ (∫ x in (0:ℝ)..1, -res h lam v v'' x * p x)
            + ∫ x in (0:ℝ)..1, res h lam v v'' x * n x := add_le_add up dn
      _ = ∫ x in (0:ℝ)..1, (-res h lam v v'' x * p x + res h lam v v'' x * n x) :=
          (intervalIntegral.integral_add (L2.ii_mul Lr.neg Lp) (Lr.ii_mul Ln)).symm
      _ ≤ ∫ x in (0:ℝ)..1, |res h lam v v'' x| * (p x + n x) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ((L2.ii_mul Lr.neg Lp).add (Lr.ii_mul Ln))
            (Lar.ii_mul Lpn) (fun x _ => ?_)
          have a1 := neg_abs_le (res h lam v v'' x)
          have a2 := le_abs_self (res h lam v v'' x)
          nlinarith [mul_nonneg (by linarith : 0 ≤ |res h lam v v'' x| + res h lam v v'' x) (hp0 x),
            mul_nonneg (by linarith : 0 ≤ |res h lam v v'' x| - res h lam v v'' x) (hn0 x)]
      _ ≤ nrm (fun x => |res h lam v v'' x|) * nrm (fun x => p x + n x) := cs Lar Lpn
      _ = _ := by rw [nrm_abs]
  have hN : nrm (fun x => p x + n x) ≤ nrm (res h lam v v'') / m := by
    rw [le_div_iff₀ hm]
    rcases (nrm_nonneg (fun x => p x + n x)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact nrm_nonneg _
    · nlinarith
  have LB : L2 (bar κ A |v 1 - c|) := L2.of_cont (bar_cont _ _ _).continuousOn
  have Le : L2 (fun _ : ℝ => ε) := L2.of_cont continuousOn_const
  calc nrm (fun x => v x - φ x)
      ≤ nrm (fun x => (p x + n x) + (bar κ A |v 1 - c| x + ε)) := by
        refine nrm_mono (L2.of_cont S.errH2.cont) (Lpn.add (LB.add Le)) (ae_of_all _ (fun x => ?_))
        have e1 := le_pp hε (v x - φ x - bar κ A |v 1 - c| x)
        have e2 := le_pp hε (-(v x - φ x) - bar κ A |v 1 - c| x)
        have := hp0 x
        have := hn0 x
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ nrm (fun x => p x + n x) + nrm (fun x => bar κ A |v 1 - c| x + ε) := nrm_add_le Lpn (LB.add Le)
    _ ≤ nrm (fun x => p x + n x) + (nrm (bar κ A |v 1 - c|) + nrm (fun _ => ε)) := by
        gcongr; exact nrm_add_le LB Le
    _ ≤ nrm (res h lam v v'') / m + nrm (bar κ A |v 1 - c|) + ε := by
        rw [nrm_const, abs_of_pos hε]; linarith

/-- **Theorem 1 (i)** of the paper. -/
theorem l2_bound (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') :
    nrm (fun x => v x - φ x) ≤ nrm (res h lam v v'') / m
      + lam ^ (3 / 2 : ℝ) * |v' 0 + K| / (√2 * m ^ (3 / 4 : ℝ))
      + lam ^ (1 / 2 : ℝ) * |v 1 - c| / m ^ (1 / 4 : ℝ) := by
  have hm := S.m_pos
  have hl := S.lam_pos
  -- square roots
  obtain ⟨s, hs⟩ : ∃ s, s = √lam := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √(√m) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hs2 : s ^ 2 = lam := by rw [hs]; exact Real.sq_sqrt hl.le
  have hq2 : q ^ 2 = √m := by rw [hq]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = m := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this, hq2]; exact Real.sq_sqrt hm.le
  have e1 : lam ^ (1 / 2 : ℝ) = s := by rw [hs, Real.sqrt_eq_rpow]
  have e2 : lam ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 3]
    norm_num
  have e3 : m ^ (1 / 4 : ℝ) = q := by
    rw [← hq4, ← Real.rpow_natCast q 4, ← Real.rpow_mul hq0.le]; norm_num
  have e4 : m ^ (3 / 4 : ℝ) = q ^ 3 := by
    rw [← hq4, ← Real.rpow_natCast q 4, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q 3]; norm_num
  rw [e1, e2, e3, e4]
  set κ := q ^ 2 / s ^ 2 with hκd
  have hκ : 0 < κ := by positivity
  have hκl : lam ^ 2 * κ ^ 2 = m := by rw [hκd, ← hs2, ← hq4]; field_simp
  set A := |v' 0 + K| / κ with hA
  have hA0 : 0 ≤ A := by positivity
  have hκA : κ * A = |v' 0 + K| := by rw [hA]; field_simp
  have core := S.l2_core hκl hA0 hκA
  have c1 : Continuous (fun x => A * Real.exp (-κ * x)) := by fun_prop
  have c2 : Continuous (fun x => |v 1 - c| * (Real.cosh (κ * x) / Real.cosh κ)) := by fun_prop
  have hsplit : nrm (bar κ A |v 1 - c|) ≤ nrm (fun x => A * Real.exp (-κ * x))
      + nrm (fun x => |v 1 - c| * (Real.cosh (κ * x) / Real.cosh κ)) :=
    nrm_add_le (L2.of_cont c1.continuousOn) (L2.of_cont c2.continuousOn)
  rw [nrm_const_mul, nrm_const_mul, abs_of_nonneg hA0, abs_abs] at hsplit
  have b0 : nrm (fun x => Real.exp (-κ * x)) ≤ s / (√2 * q) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (nrm_exp_le hκ).trans (le_of_eq ?_)⟩
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hκd]; field_simp
  have b1 : nrm (fun x => Real.cosh (κ * x) / Real.cosh κ) ≤ s / q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (nrm_cosh_le hκ).trans (le_of_eq ?_)⟩
    rw [div_pow, hκd]; field_simp
  have f0 : A * (s / (√2 * q)) = s ^ 3 * |v' 0 + K| / (√2 * q ^ 3) := by
    rw [hA, hκd]; field_simp
  have f1 : |v 1 - c| * (s / q) = s * |v 1 - c| / q := by ring
  have g0 := mul_le_mul_of_nonneg_left b0 hA0
  have g1 := mul_le_mul_of_nonneg_left b1 (abs_nonneg (v 1 - c))
  rw [f0] at g0
  rw [f1] at g1
  linarith

/-- **Theorem 1 (iii)** of the paper. -/
theorem h1_bound (S : SetupC c h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0) (h1 : v 1 = c) :
    lam * nrm (fun x => v' x - φ' x) ≤ nrm (res h lam v v'') / (2 * √m) := by
  have hm := S.m_pos
  have hl := S.lam_pos
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hss : √m ^ 2 = m := Real.sq_sqrt hm.le
  have E := S.errH2
  have Le : L2 (fun x => v x - φ x) := L2.of_cont E.cont
  have Lr := S.resL2
  have en := E.energy (ψ := fun t => t) (ψ' := fun _ => 1) (P := fun _ => 1) (P' := fun _ => 0)
    (fun t => hasDerivAt_id' t) continuous_const (fun t => hasDerivAt_const t 1) continuous_const
  have z0 : v' 0 - φ' 0 = 0 := by rw [S.sol.left]; linarith
  simp only [z0, h1, S.sol.right, mul_one, one_mul, mul_zero, add_zero, sub_self, zero_mul,
    zero_sub] at en
  have hD : ∫ x in (0:ℝ)..1, (v' x - φ' x) * (v' x - φ' x) = nrm (fun x => v' x - φ' x) ^ 2 := by
    rw [nrm_sq]; exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [hD] at en
  have mono : ∫ x in (0:ℝ)..1, (res h lam v v'' x * (v x - φ x) + m * (v x - φ x) ^ 2) ≤
      ∫ x in (0:ℝ)..1, lam ^ 2 * ((v'' x - φ'' x) * (v x - φ x)) := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) ((Lr.ii_mul Le).add (Le.ii_sq.const_mul m))
      ((E.sq.ii_mul Le).const_mul _) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [S.pointwise] with x hx
    show res h lam v v'' x * (v x - φ x) + m * (v x - φ x) ^ 2 ≤
      lam ^ 2 * ((v'' x - φ'' x) * (v x - φ x))
    rcases le_total 0 (v x - φ x) with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_right (hx.1 hs) hs]
    · nlinarith [mul_le_mul_of_nonpos_right (hx.2 hs) hs]
  rw [intervalIntegral.integral_add (Lr.ii_mul Le) (Le.ii_sq.const_mul m), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    en, ← nrm_sq] at mono
  have c := cs Lr.neg Le
  have c' : -(∫ x in (0:ℝ)..1, res h lam v v'' x * (v x - φ x)) ≤
      nrm (res h lam v v'') * nrm (fun x => v x - φ x) := by
    have e : nrm (fun x => -res h lam v v'' x) = nrm (res h lam v v'') := by simp [nrm]
    have e' : ∫ x in (0:ℝ)..1, -res h lam v v'' x * (v x - φ x)
        = -(∫ x in (0:ℝ)..1, res h lam v v'' x * (v x - φ x)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr (fun x _ => by ring)
    calc _ = ∫ x in (0:ℝ)..1, -res h lam v v'' x * (v x - φ x) := e'.symm
      _ ≤ nrm (fun x => -res h lam v v'' x) * nrm (fun x => v x - φ x) := c
      _ = _ := by rw [e]
  rw [le_div_iff₀ (by positivity)]
  have hD0 := nrm_nonneg (fun x => v' x - φ' x)
  have hr0 := nrm_nonneg (res h lam v v'')
  set D := nrm (fun x => v' x - φ' x)
  set r := nrm (res h lam v v'')
  set e := nrm (fun x => v x - φ x)
  -- λ² D² + m e² ≤ r e
  have k : lam ^ 2 * D ^ 2 + m * e ^ 2 ≤ r * e := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ hr0 |>.2
  have : (lam * D * (2 * √m)) ^ 2 = 4 * m * (lam ^ 2 * D ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, hss]; ring
  rw [this]
  nlinarith [sq_nonneg (r - 2 * m * e)]

end SetupC

namespace Setup
variable {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K : ℝ} {v v' v'' φ φ' φ'' : ℝ → ℝ}

/-- **Theorem 1 (i)** of the paper. -/
theorem thm1_i (S : Setup h h' I m lam K v v' v'' φ φ' φ'') :
    nrm (fun x => v x - φ x) ≤ nrm (res h lam v v'') / m
      + lam ^ (3 / 2 : ℝ) * |v' 0 + K| / (√2 * m ^ (3 / 4 : ℝ))
      + lam ^ (1 / 2 : ℝ) * |v 1| / m ^ (1 / 4 : ℝ) := by
  simpa only [sub_zero] using SetupC.l2_bound S

/-- **Theorem 1 (ii)** of the paper; `R` is any essential bound of `|r|`. -/
theorem thm1_ii (S : Setup h h' I m lam K v v' v'' φ φ' φ'') {R : ℝ}
    (hR : ∀ᵐ x ∂μI, |res h lam v v'' x| ≤ R) :
    ∀ x ∈ Icc (0:ℝ) 1, |v x - φ x| ≤ R / m + lam * |v' 0 + K| / √m + |v 1| := by
  simpa only [sub_zero] using SetupC.sup_bound S hR

/-- **Theorem 1 (iii)** of the paper. -/
theorem thm1_iii (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0) (h1 : v 1 = 0) :
    lam * nrm (fun x => v' x - φ' x) ≤ nrm (res h lam v v'') / (2 * √m) :=
  SetupC.h1_bound S h0 h1

/-- **Certificate**, eq. (cert) of the paper. -/
theorem certificate (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0) (h1 : v 1 = 0)
    (hη : nrm (res h lam v v'') / m < nrm v) :
    nrm (fun x => v x - φ x) / nrm φ ≤
      (nrm (res h lam v v'') / m) / (nrm v - nrm (res h lam v v'') / m) := by
  have b := S.thm1_i
  rw [h0, h1] at b
  simp only [abs_zero, mul_zero, zero_div, add_zero] at b
  have Le : L2 (fun x => v x - φ x) := L2.of_cont (SetupC.errH2 S).cont
  have Lφ : L2 φ := L2.of_cont S.sol.h2.cont
  have t : nrm v ≤ nrm (fun x => v x - φ x) + nrm φ := by
    simpa using nrm_add_le Le Lφ
  exact div_le_div₀ (div_nonneg (nrm_nonneg _) S.m_pos.le) b (by linarith) (by linarith)

end Setup
end PNP
