import PnpProofs.Channel

/-! # Theorem (2d), part 1: bounds (b2dphi) for the potential and its `x`-derivative -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Supremum norm on the closed cell. -/
def supΩ (L H : ℝ) (f : ℝ × ℝ → ℝ) : ℝ := sSup ((fun p => |f p|) '' cell L H)

lemma le_supΩ {L H : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) {p : ℝ × ℝ} (hp : p ∈ cell L H) :
    |f p| ≤ supΩ L H f :=
  le_csSup ((isCompact_Icc.prod isCompact_Icc).image hf.abs).bddAbove (mem_image_of_mem _ hp)

lemma supΩ_nonneg {L H : ℝ} (f : ℝ × ℝ → ℝ) : 0 ≤ supΩ L H f :=
  Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _)

lemma pp_eq_zero {ε t : ℝ} (hε : 0 < ε) (h : pp ε t = 0) : t ≤ 0 := by
  unfold pp at h
  rcases div_eq_zero_iff.mp h with h | h
  · have : max t 0 = 0 := by simpa using h
    exact (le_max_left t 0).trans this.le
  · have := pp_den hε t; linarith

/-- `|cosh a - cosh b| ≤ |sinh a - sinh b|`. -/
lemma cosh_sub_le (a b : ℝ) : |Real.cosh a - Real.cosh b| ≤ |Real.sinh a - Real.sinh b| := by
  have e1 : Real.cosh a - Real.cosh b = 2 * Real.sinh ((a + b) / 2) * Real.sinh ((a - b) / 2) := by
    have h1 : a = (a + b) / 2 + (a - b) / 2 := by ring
    have h2 : b = (a + b) / 2 - (a - b) / 2 := by ring
    conv_lhs => rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    ring_nf
  have e2 : Real.sinh a - Real.sinh b = 2 * Real.cosh ((a + b) / 2) * Real.sinh ((a - b) / 2) := by
    have h1 : a = (a + b) / 2 + (a - b) / 2 := by ring
    have h2 : b = (a + b) / 2 - (a - b) / 2 := by ring
    conv_lhs => rw [h1, h2, Real.sinh_add, Real.sinh_sub]
    ring_nf
  rw [e1, e2, abs_mul, abs_mul, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
  rw [abs_of_pos (Real.cosh_pos _), abs_le]
  constructor
  · have := Real.sinh_lt_cosh (-((a + b) / 2))
    rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
  · exact (Real.sinh_lt_cosh _).le

lemma cosh_le_exp (t b : ℝ) : Real.cosh t ≤ Real.exp |t - b| * Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp t ≤ Real.exp |t - b| * Real.exp b := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (t - b)])
  have h2 : Real.exp (-t) ≤ Real.exp |t - b| * Real.exp (-b) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (t - b)])
  linarith

/-- `|sinh a - sinh b| ≤ e^{|a-b|} cosh b |a-b|`. -/
lemma sinh_sub_le (a b : ℝ) :
    |Real.sinh a - Real.sinh b| ≤ Real.exp |a - b| * Real.cosh b * |a - b| := by
  have := (convex_uIcc b a).norm_image_sub_le_of_norm_deriv_le (f := Real.sinh)
    (C := Real.exp |a - b| * Real.cosh b) (fun t _ => Real.differentiable_sinh t) (fun t ht => by
      rw [Real.deriv_sinh, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      refine (cosh_le_exp t b).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_sub_left_of_mem_uIcc ht))
        (Real.cosh_pos _).le) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- `(sinh a - sinh b)(a - b) ≥ (a-b)²`. -/
lemma sinh_mul_ge (a b : ℝ) : (a - b) ^ 2 ≤ (Real.sinh a - Real.sinh b) * (a - b) := by
  rw [← qq_mul]
  nlinarith [one_le_qq a b, sq_nonneg (a - b)]

section
variable {L H lam : ℝ} {ζ : ℝ → ℝ} {φθ φ : ℝ × ℝ → ℝ}

lemma rPB_cd (T : PotTrial L H ζ φθ) : ContDiff ℝ 1 (rPB lam φθ) := by
  have a := cd1_lap T.smooth
  have b : ContDiff ℝ 1 φθ := T.smooth.of_le (by norm_num)
  exact (contDiff_const.mul a).sub (Real.contDiff_sinh.comp b)

/-- Basic energy inequality. `W² = (sinh φ_θ - sinh φ)(φ_θ - φ)`. -/
lemma pot_energy (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    lam ^ 2 * ∫ p, (dx (fun p => φθ p - φ p) p ^ 2 + dy (fun p => φθ p - φ p) p ^ 2) ∂(μΩ L H)
      + ∫ p, (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p) ∂(μΩ L H)
      ≤ nrmΩ L H (rPB lam φθ) * nrmΩ L H (fun p => φθ p - φ p) := by
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have e2 := t2.sub s2
  have e1 : ContDiff ℝ 1 (fun p => φθ p - φ p) := e2.of_le (by norm_num)
  have G := green (H := H) hL.le hH.le e2 e1 (T.per.sub S.per) (T.per.sub S.per)
    (fun x => ⟨by simp [T.bot, S.bot], by simp [T.top, S.top]⟩)
  have c1 := cont_dx e1
  have c2 := cont_dy e1
  have c3 := cont_lap e2
  have c4 := t2.continuous
  have c5 := s2.continuous
  have cr := (rPB_cd (lam := lam) T).continuous
  have eq : ∫ p, lam ^ 2 * (lap (fun p => φθ p - φ p) p * (φθ p - φ p)) ∂(μΩ L H)
      = ∫ p, (rPB lam φθ p * (φθ p - φ p)
        + (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p)) ∂(μΩ L H) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_mem] with p hp
    have := pot_err_eq T S p.1 p.2 (Ioc_subset_Icc_self hp.2)
    show lam ^ 2 * (lap (fun p => φθ p - φ p) p * (φθ p - φ p)) = _
    rw [← mul_assoc, this]; ring
  have cs := csΩ (L := L) (H := H) (f := fun p => -rPB lam φθ p) (g := fun p => φθ p - φ p)
    (by fun_prop) (by fun_prop)
  rw [nrmΩ_neg] at cs
  have n : ∫ p, -rPB lam φθ p * (φθ p - φ p) ∂(μΩ L H) = -∫ p, rPB lam φθ p * (φθ p - φ p) ∂(μΩ L H) := by
    rw [← MeasureTheory.integral_neg]; congr 1; funext p; ring
  have sq : ∫ p, (dx (fun p => φθ p - φ p) p * dx (fun p => φθ p - φ p) p
      + dy (fun p => φθ p - φ p) p * dy (fun p => φθ p - φ p) p) ∂(μΩ L H)
      = ∫ p, (dx (fun p => φθ p - φ p) p ^ 2 + dy (fun p => φθ p - φ p) p ^ 2) ∂(μΩ L H) :=
    congrArg (fun F => ∫ p, F p ∂(μΩ L H)) (funext fun p => by ring)
  have sp : ∫ p, (rPB lam φθ p * (φθ p - φ p)
        + (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p)) ∂(μΩ L H)
      = ∫ p, rPB lam φθ p * (φθ p - φ p) ∂(μΩ L H)
        + ∫ p, (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p) ∂(μΩ L H) :=
    MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop))
  rw [MeasureTheory.integral_const_mul, G, sq, sp] at eq
  rw [n] at cs
  linarith

/-- `W = √((sinh φ_θ - sinh φ)(φ_θ - φ))`, i.e. `√q |e|`. -/
def WW (φθ φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := √((Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p))

lemma WW_sq (p : ℝ × ℝ) : WW φθ φ p ^ 2 = (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p) :=
  Real.sq_sqrt ((sq_nonneg _).trans (sinh_mul_ge _ _))

/-- `‖e‖ ≤ ‖√q e‖ ≤ ‖r_PB‖`. -/
lemma pot_W (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    nrmΩ L H (fun p => φθ p - φ p) ≤ nrmΩ L H (WW φθ φ) ∧
      nrmΩ L H (WW φθ φ) ≤ nrmΩ L H (rPB lam φθ) := by
  have c4 := T.smooth.continuous
  have c5 := S.smooth.continuous
  have cW : Continuous (WW φθ φ) := by unfold WW; fun_prop
  have a : nrmΩ L H (fun p => φθ p - φ p) ≤ nrmΩ L H (WW φθ φ) :=
    nrmΩ_mono (by fun_prop) cW (fun p _ => Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact sinh_mul_ge _ _))
  refine ⟨a, ?_⟩
  have E := pot_energy hL hH T S
  simp_rw [← WW_sq (φθ := φθ) (φ := φ)] at E
  rw [← nrmΩ_sq] at E
  have g0 : 0 ≤ lam ^ 2 * ∫ p, (dx (fun p => φθ p - φ p) p ^ 2 + dy (fun p => φθ p - φ p) p ^ 2) ∂(μΩ L H) :=
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg (fun p => by positivity))
  have r0 := nrmΩ_nonneg (L := L) (H := H) (rPB lam φθ)
  rcases (nrmΩ_nonneg (L := L) (H := H) (WW φθ φ)).eq_or_lt with h | h
  · rw [← h]; exact r0
  · nlinarith [mul_le_mul_of_nonneg_left a r0]

/-- **Eq. (b2dphi), first part**: `‖φ_θ - φ‖ ≤ ‖r_PB‖`. -/
theorem b2dphi_1 (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    nrmΩ L H (fun p => φθ p - φ p) ≤ nrmΩ L H (rPB lam φθ) :=
  (pot_W hL hH T S).1.trans (pot_W hL hH T S).2

/-- `λ ‖∇(φ_θ - φ)‖ ≤ ½ ‖r_PB‖`. -/
lemma pot_grad (hL : 0 < L) (hH : 0 < H) (_hl : 0 < lam) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    lam * √(nrmΩ L H (dx (fun p => φθ p - φ p)) ^ 2 + nrmΩ L H (dy (fun p => φθ p - φ p)) ^ 2)
      ≤ 1 / 2 * nrmΩ L H (rPB lam φθ) := by
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have e1 : ContDiff ℝ 1 (fun p => φθ p - φ p) := (t2.sub s2).of_le (by norm_num)
  have c1 := cont_dx e1
  have c2 := cont_dy e1
  have E := pot_energy hL hH T S
  simp_rw [← WW_sq (φθ := φθ) (φ := φ)] at E
  rw [← nrmΩ_sq, MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    ← nrmΩ_sq, ← nrmΩ_sq] at E
  have a := (pot_W hL hH T S).1
  have a0 := nrmΩ_nonneg (L := L) (H := H) (fun p => φθ p - φ p)
  have r0 := nrmΩ_nonneg (L := L) (H := H) (rPB lam φθ)
  have a2 := pow_le_pow_left₀ a0 a 2
  set X := nrmΩ L H (dx (fun p => φθ p - φ p)) ^ 2 + nrmΩ L H (dy (fun p => φθ p - φ p)) ^ 2
  have hX : 0 ≤ X := by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt hX]
  nlinarith [sq_nonneg (nrmΩ L H (rPB lam φθ) - 2 * nrmΩ L H (fun p => φθ p - φ p))]

/-- `|φ_θ - φ| ≤ ‖r_PB‖_∞` almost everywhere in the cell. -/
lemma pot_sup (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    ∀ᵐ p ∂(μΩ L H), |φθ p - φ p| ≤ supΩ L H (rPB lam φθ) := by
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have e2 := t2.sub s2
  have e1 : ContDiff ℝ 1 (fun p => φθ p - φ p) := e2.of_le (by norm_num)
  have cr := (rPB_cd (lam := lam) T).continuous
  set R := supΩ L H (rPB lam φθ) with hR
  have R0 : 0 ≤ R := supΩ_nonneg _
  have c1 := cont_dx e1
  have c2 := cont_dy e1
  have c3 := cont_lap e2
  have c4 := t2.continuous
  have c5 := s2.continuous
  -- one-sided statement for `σ = ±1`
  have one : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ᵐ p ∂(μΩ L H), σ * (φθ p - φ p) - R ≤ 0 := by
    intro σ hσ
    have h1 := one_pos (α := ℝ)
    have dF : ∀ t, HasDerivAt (fun t => pp 1 (σ * t - R)) (pp' 1 (σ * t - R) * σ) t := fun t =>
      HasDerivAt.comp (h₂ := pp 1) t (pp_deriv h1 _) ((lin_deriv σ t).sub_const R)
    have cF' : Continuous (fun t => pp' 1 (σ * t - R) * σ) :=
      ((pp'_cont h1).comp (by fun_prop)).mul continuous_const
    have cdF : ContDiff ℝ 1 (fun t => pp 1 (σ * t - R)) := by
      rw [contDiff_one_iff_deriv]
      have : deriv (fun t => pp 1 (σ * t - R)) = fun t => pp' 1 (σ * t - R) * σ :=
        funext (fun t => (dF t).deriv)
      exact ⟨fun t => (dF t).differentiableAt, this ▸ cF'⟩
    have ct : ContDiff ℝ 1 (fun p => pp 1 (σ * (φθ p - φ p) - R)) := cdF.comp e1
    have w0 : pp 1 (σ * 0 - R) = 0 := pp_of_nonpos (by linarith)
    have G := green (H := H) hL.le hH.le e2 ct (T.per.sub S.per)
      ((T.per.sub S.per).comp (fun t => pp 1 (σ * t - R)))
      (fun x => ⟨by simp only [T.bot, S.bot, sub_self, w0], by simp only [T.top, S.top, sub_self, w0]⟩)
    have cc := ct.continuous
    have neg : σ * ∫ p, lap (fun p => φθ p - φ p) p * pp 1 (σ * (φθ p - φ p) - R) ∂(μΩ L H) ≤ 0 := by
      rw [G, mul_neg, ← MeasureTheory.integral_const_mul]
      refine neg_nonpos.mpr (MeasureTheory.integral_nonneg (fun p => ?_))
      show 0 ≤ σ * (dx (fun p => φθ p - φ p) p * dx (fun p => pp 1 (σ * (φθ p - φ p) - R)) p
        + dy (fun p => φθ p - φ p) p * dy (fun p => pp 1 (σ * (φθ p - φ p) - R)) p)
      rw [dx_comp dF e1, dy_comp dF e1]
      have : 0 ≤ pp' 1 (σ * (φθ p - φ p) - R) := pp'_nonneg h1 _
      have e : σ * (dx (fun p => φθ p - φ p) p * (pp' 1 (σ * (φθ p - φ p) - R) * σ * dx (fun p => φθ p - φ p) p)
        + dy (fun p => φθ p - φ p) p * (pp' 1 (σ * (φθ p - φ p) - R) * σ * dy (fun p => φθ p - φ p) p))
        = pp' 1 (σ * (φθ p - φ p) - R) * ((σ * dx (fun p => φθ p - φ p) p) ^ 2
          + (σ * dy (fun p => φθ p - φ p) p) ^ 2) := by ring
      rw [e]; positivity
    have low : ∫ p, pp 1 (σ * (φθ p - φ p) - R) ^ 2 ∂(μΩ L H)
        ≤ ∫ p, (lam ^ 2 * σ) * (lap (fun p => φθ p - φ p) p * pp 1 (σ * (φθ p - φ p) - R)) ∂(μΩ L H) := by
      refine MeasureTheory.integral_mono_ae (intΩ (cc.pow 2)) (intΩ (by fun_prop)) ?_
      filter_upwards [ae_mem] with p hp
      have hp' : p ∈ cell L H := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
      have q0 := pot_err_eq T S p.1 p.2 hp'.2
      have r1 := abs_le.mp (le_supΩ cr hp')
      show pp 1 (σ * (φθ p - φ p) - R) ^ 2
        ≤ (lam ^ 2 * σ) * (lap (fun p => φθ p - φ p) p * pp 1 (σ * (φθ p - φ p) - R))
      rcases le_or_gt (σ * (φθ p - φ p) - R) 0 with h | h
      · simp [pp_of_nonpos h]
      · have a1 := pp_sq_le h1 (σ * (φθ p - φ p) - R)
        have a2 := pp_nonneg h1 (σ * (φθ p - φ p) - R)
        have a3 := qq_mul (φθ p) (φ p)
        have a4 := one_le_qq (φθ p) (φ p)
        have a5 : σ * (φθ p - φ p) ≤ qq (φθ p) (φ p) * (σ * (φθ p - φ p)) := by nlinarith
        have a6 : σ * (φθ p - φ p) - R ≤ lam ^ 2 * σ * lap (fun p => φθ p - φ p) p := by
          have : lam ^ 2 * σ * lap (fun p => φθ p - φ p) p
              = σ * rPB lam φθ p + qq (φθ p) (φ p) * (σ * (φθ p - φ p)) := by
            have q1 : lam ^ 2 * lap (fun p => φθ p - φ p) p
              = rPB lam φθ p + (Real.sinh (φθ p) - Real.sinh (φ p)) := q0
            rw [← a3] at q1
            linear_combination σ * q1
          rw [this]
          rcases hσ with rfl | rfl <;> linarith [r1.1, r1.2]
        nlinarith [mul_le_mul_of_nonneg_right a6 a2]
    rw [MeasureTheory.integral_const_mul] at low
    have z : ∫ p, pp 1 (σ * (φθ p - φ p) - R) ^ 2 ∂(μΩ L H) = 0 := by
      refine le_antisymm (low.trans ?_) (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))
      nlinarith [mul_nonneg (sq_nonneg lam) (neg_nonneg.mpr neg)]
    rw [MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (intΩ (cc.pow 2))] at z
    filter_upwards [z] with p hp
    exact pp_eq_zero h1 (by simpa using hp)
  filter_upwards [one 1 (Or.inl rfl), one (-1) (Or.inr rfl)] with p h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `M = ‖∂ₓφ_θ‖_∞ e^{‖r_PB‖_∞/2}`. -/
def MM (L H lam : ℝ) (φθ : ℝ × ℝ → ℝ) : ℝ :=
  supΩ L H (dx φθ) * Real.exp (supΩ L H (rPB lam φθ) / 2)

/-- **Eq. (b2dphi), second part**: `‖∂ₓ(φ_θ - φ)‖ ≤ ‖∂ₓ r_PB‖ + M ‖r_PB‖`. -/
theorem b2dphi_2 (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    nrmΩ L H (dx (fun p => φθ p - φ p)) ≤
      nrmΩ L H (dx (rPB lam φθ)) + MM L H lam φθ * nrmΩ L H (rPB lam φθ) := by
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have t1 : ContDiff ℝ 1 φθ := T.smooth.of_le (by norm_num)
  have s1 : ContDiff ℝ 1 φ := S.smooth.of_le (by norm_num)
  have e3 := T.smooth.sub S.smooth
  have e1 : ContDiff ℝ 1 (fun p => φθ p - φ p) := t1.sub s1
  have rcd := rPB_cd (lam := lam) T
  have cr := rcd.continuous
  set g := dx (fun p => φθ p - φ p) with hg
  have g2 : ContDiff ℝ 2 g := cd2_dx e3
  have g1 : ContDiff ℝ 1 g := g2.of_le (by norm_num)
  have pg : Per L g := (T.per.sub S.per).dx
  have wg : Wall H g := fun x => by
    constructor
    · show deriv (fun s => φθ (s, 0) - φ (s, 0)) x = 0
      simp [T.bot, S.bot]
    · show deriv (fun s => φθ (s, H) - φ (s, H)) x = 0
      simp [T.top, S.top]
  -- differentiated equation
  have geq : ∀ p ∈ cell L H, lam ^ 2 * lap g p = dx (rPB lam φθ) p + Real.cosh (φ p) * g p
      + (Real.cosh (φθ p) - Real.cosh (φ p)) * dx φθ p := by
    intro p hp
    have h1 : lap g p = dx (lap (fun p => φθ p - φ p)) p := (dx_lap e3 p).symm
    have h2 : dx (fun p => lam ^ 2 * lap (fun p => φθ p - φ p) p) p
        = lam ^ 2 * dx (lap (fun p => φθ p - φ p)) p :=
      ((hasDx (cd1_lap e3) p.1 p.2).const_mul (lam ^ 2)).deriv
    have h3 : dx (fun p => lam ^ 2 * lap (fun p => φθ p - φ p) p) p
        = dx (fun p => rPB lam φθ p + (Real.sinh (φθ p) - Real.sinh (φ p))) p := by
      show deriv (fun s => lam ^ 2 * lap (fun p => φθ p - φ p) (s, p.2)) p.1 = deriv _ p.1
      congr 1; funext s; exact pot_err_eq T S s p.2 hp.2
    have sθ : ContDiff ℝ 1 (fun p => Real.sinh (φθ p)) := Real.contDiff_sinh.comp t1
    have sφ : ContDiff ℝ 1 (fun p => Real.sinh (φ p)) := Real.contDiff_sinh.comp s1
    rw [h1, ← h2, h3, dx_add rcd (sθ.sub sφ), dx_sub sθ sφ,
      dx_comp Real.hasDerivAt_sinh t1, dx_comp Real.hasDerivAt_sinh s1, hg, dx_sub t1 s1]
    ring
  have G := green (H := H) hL.le hH.le g2 g1 pg pg wg
  have c0 := g1.continuous
  have c1 := cont_dx g1
  have c2 := cont_dy g1
  have c3 := cont_lap g2
  have c4 := t2.continuous
  have c5 := s2.continuous
  have c6 := cont_dx t1
  have c7 := cont_dx rcd
  have cW : Continuous (WW φθ φ) := by unfold WW; fun_prop
  -- `X = √(cosh φ) |g|`
  set X : ℝ × ℝ → ℝ := fun p => √(Real.cosh (φ p)) * |g p| with hX
  have cX : Continuous X := by simp only [hX]; fun_prop
  have Xsq : ∀ p, X p ^ 2 = Real.cosh (φ p) * g p ^ 2 := fun p => by
    simp only [hX]; rw [mul_pow, Real.sq_sqrt (Real.cosh_pos _).le, sq_abs]
  set M := MM L H lam φθ with hM
  have M0 : 0 ≤ M := mul_nonneg (supΩ_nonneg _) (Real.exp_pos _).le
  have main : ∫ p, X p ^ 2 ∂(μΩ L H) ≤ ∫ p, (|dx (rPB lam φθ) p| * |g p| + M * (WW φθ φ p * X p)
      + lam ^ 2 * (lap g p * g p)) ∂(μΩ L H) := by
    refine MeasureTheory.integral_mono_ae (intΩ (by fun_prop)) (intΩ (by fun_prop)) ?_
    filter_upwards [ae_mem, pot_sup hL hH T S] with p hp hs
    have hp' : p ∈ cell L H := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    show X p ^ 2 ≤ |dx (rPB lam φθ) p| * |g p| + M * (WW φθ φ p * X p) + lam ^ 2 * (lap g p * g p)
    have e := geq p hp'
    have k1 : -(dx (rPB lam φθ) p * g p) ≤ |dx (rPB lam φθ) p| * |g p| := by
      rw [← abs_mul]; exact neg_le_abs _
    have k2 : |Real.cosh (φθ p) - Real.cosh (φ p)| ≤
        WW φθ φ p * (Real.exp (supΩ L H (rPB lam φθ) / 2) * √(Real.cosh (φ p))) := by
      have W0 : 0 ≤ WW φθ φ p := Real.sqrt_nonneg _
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [sq_abs, mul_pow, WW_sq, mul_pow, Real.sq_sqrt (Real.cosh_pos _).le, ← Real.exp_natCast_mul]
      have a1 := cosh_sub_le (φθ p) (φ p)
      have a2 := sinh_sub_le (φθ p) (φ p)
      have a3 : Real.exp |φθ p - φ p| ≤ Real.exp (((2:ℕ):ℝ) * (supΩ L H (rPB lam φθ) / 2)) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      have a4 : |Real.sinh (φθ p) - Real.sinh (φ p)| * |φθ p - φ p|
          = (Real.sinh (φθ p) - Real.sinh (φ p)) * (φθ p - φ p) := by
        rw [← abs_mul, abs_of_nonneg ((sq_nonneg _).trans (sinh_mul_ge _ _))]
      rw [← a4]
      calc (Real.cosh (φθ p) - Real.cosh (φ p)) ^ 2 = |Real.cosh (φθ p) - Real.cosh (φ p)| ^ 2 := (sq_abs _).symm
        _ ≤ |Real.sinh (φθ p) - Real.sinh (φ p)| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
        _ = |Real.sinh (φθ p) - Real.sinh (φ p)| * |Real.sinh (φθ p) - Real.sinh (φ p)| := sq _
        _ ≤ |Real.sinh (φθ p) - Real.sinh (φ p)| * (Real.exp |φθ p - φ p| * Real.cosh (φ p) * |φθ p - φ p|) :=
            mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
        _ = |Real.sinh (φθ p) - Real.sinh (φ p)| * |φθ p - φ p| * (Real.exp |φθ p - φ p| * Real.cosh (φ p)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3 (Real.cosh_pos _).le)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have k3 : -((Real.cosh (φθ p) - Real.cosh (φ p)) * dx φθ p * g p) ≤ M * (WW φθ φ p * X p) := by
      calc _ ≤ |(Real.cosh (φθ p) - Real.cosh (φ p)) * dx φθ p * g p| := neg_le_abs _
        _ = |Real.cosh (φθ p) - Real.cosh (φ p)| * |dx φθ p| * |g p| := by rw [abs_mul, abs_mul]
        _ ≤ (WW φθ φ p * (Real.exp (supΩ L H (rPB lam φθ) / 2) * √(Real.cosh (φ p))))
              * supΩ L H (dx φθ) * |g p| := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul k2 (le_supΩ c6 hp') (abs_nonneg _) ?_) (abs_nonneg _)
            have W0 : 0 ≤ WW φθ φ p := Real.sqrt_nonneg _
            positivity
        _ = _ := by rw [hM]; unfold MM; simp only [hX]; ring
    rw [Xsq]
    have : lam ^ 2 * (lap g p * g p) = (lam ^ 2 * lap g p) * g p := by ring
    rw [this, e]
    nlinarith
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, G, ← nrmΩ_sq] at main
  have gn : 0 ≤ ∫ p, (dx g p * dx g p + dy g p * dy g p) ∂(μΩ L H) :=
    MeasureTheory.integral_nonneg (fun p => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have cs1 := csΩ (L := L) (H := H) (f := fun p => |dx (rPB lam φθ) p|) (g := fun p => |g p|)
    (by fun_prop) (by fun_prop)
  rw [nrmΩ_abs, nrmΩ_abs] at cs1
  have cs2 := csΩ (L := L) (H := H) cW cX
  have gX : nrmΩ L H g ≤ nrmΩ L H X := nrmΩ_mono c0 cX (fun p _ => by
    simp only [hX]
    have : 1 ≤ √(Real.cosh (φ p)) := Real.one_le_sqrt.mpr (Real.one_le_cosh _)
    nlinarith [abs_nonneg (g p)])
  have W1 := (pot_W hL hH T S).2
  have r0 := nrmΩ_nonneg (L := L) (H := H) (rPB lam φθ)
  have d0 := nrmΩ_nonneg (L := L) (H := H) (dx (rPB lam φθ))
  have X0 := nrmΩ_nonneg (L := L) (H := H) X
  refine gX.trans ?_
  rcases X0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have k1 := mul_le_mul_of_nonneg_left gX d0
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right W1 X0) M0
    have k3 := mul_le_mul_of_nonneg_left cs2 M0
    have k4 : nrmΩ L H X * nrmΩ L H X ≤ (nrmΩ L H (dx (rPB lam φθ)) + M * nrmΩ L H (rPB lam φθ)) * nrmΩ L H X := by
      have := mul_nonneg (sq_nonneg lam) gn
      nlinarith
    exact le_of_mul_le_mul_right k4 h

end
end PNP
