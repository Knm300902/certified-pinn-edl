import PnpProofs.OneField

/-! # Proposition (mode): two scalars on the half line -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- One integration step for elementary inequalities. -/
lemma step {f f' : ℝ → ℝ} {T : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ f' t) : ∀ t ∈ Icc 0 T, 0 ≤ f t := by
  intro t ht
  have m : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hd x).deriv]
    exact hp x (interior_subset hx)
  have := m (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rwa [h0] at this

/-- `0 ≤ sinh t - t - t³/6 ≤ C t⁵/120` on `[0,T]` when `cosh ≤ C` there. -/
lemma sinh_taylor {T C : ℝ} (hC : ∀ t ∈ Icc 0 T, Real.cosh t ≤ C) :
    ∀ t ∈ Icc 0 T, 0 ≤ Real.sinh t - t - t ^ 3 / 6 ∧ Real.sinh t - t - t ^ 3 / 6 ≤ C * t ^ 5 / 120 := by
  have l2 : ∀ t ∈ Icc 0 T, 0 ≤ Real.sinh t - t := step (f' := fun t => Real.cosh t - 1)
    (fun t => (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)) (by simp)
    (fun t _ => by linarith [Real.one_le_cosh t])
  have l3 : ∀ t ∈ Icc 0 T, 0 ≤ Real.cosh t - 1 - t ^ 2 / 2 := step (f' := fun t => Real.sinh t - t)
    (fun t => (((Real.hasDerivAt_cosh t).sub_const 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
      (by push_cast; ring)) (by simp) l2
  have l4 : ∀ t ∈ Icc 0 T, 0 ≤ Real.sinh t - t - t ^ 3 / 6 :=
    step (f' := fun t => Real.cosh t - 1 - t ^ 2 / 2)
    (fun t => (((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).fun_sub
      ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by push_cast; ring)) (by simp) l3
  have u1 : ∀ t ∈ Icc 0 T, 0 ≤ C * t - Real.sinh t := step (f' := fun t => C - Real.cosh t)
    (fun t => (((hasDerivAt_id' t).const_mul C).fun_sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [hC t ht])
  have u2 : ∀ t ∈ Icc 0 T, 0 ≤ C * t ^ 2 / 2 - (Real.cosh t - 1) :=
    step (f' := fun t => C * t - Real.sinh t)
    (fun t => ((((hasDerivAt_pow 2 t).const_mul C).div_const 2).fun_sub
      ((Real.hasDerivAt_cosh t).sub_const 1)).congr_deriv (by push_cast; ring)) (by simp) u1
  have u3 : ∀ t ∈ Icc 0 T, 0 ≤ C * t ^ 3 / 6 - (Real.sinh t - t) :=
    step (f' := fun t => C * t ^ 2 / 2 - (Real.cosh t - 1))
    (fun t => ((((hasDerivAt_pow 3 t).const_mul C).div_const 6).fun_sub
      ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t))).congr_deriv (by push_cast; ring)) (by simp) u2
  have u4 : ∀ t ∈ Icc 0 T, 0 ≤ C * t ^ 4 / 24 - (Real.cosh t - 1 - t ^ 2 / 2) :=
    step (f' := fun t => C * t ^ 3 / 6 - (Real.sinh t - t))
    (fun t => ((((hasDerivAt_pow 4 t).const_mul C).div_const 24).fun_sub
      (((Real.hasDerivAt_cosh t).sub_const 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by push_cast; ring)) (by simp) u3
  have u5 : ∀ t ∈ Icc 0 T, 0 ≤ C * t ^ 5 / 120 - (Real.sinh t - t - t ^ 3 / 6) :=
    step (f' := fun t => C * t ^ 4 / 24 - (Real.cosh t - 1 - t ^ 2 / 2))
    (fun t => ((((hasDerivAt_pow 5 t).const_mul C).div_const 120).fun_sub
      (((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by push_cast; ring)) (by simp) u4
  exact fun t ht => ⟨l4 t ht, by linarith [u5 t ht]⟩

/-- The two-mode approximation `v = S E - (S³/24) f₃`, `f₃ = (3E - E³)/2`, `E = e^{-x/λ}`. -/
def vMode (S lam x : ℝ) : ℝ :=
  S * Real.exp (-x / lam)
    - S ^ 3 / 24 * (1 / 2 * (3 * Real.exp (-x / lam) - Real.exp (-x / lam) ^ 3))
def vMode' (S lam x : ℝ) : ℝ :=
  -(S * Real.exp (-x / lam)
    - S ^ 3 / 24 * (1 / 2 * (3 * Real.exp (-x / lam) - 3 * Real.exp (-x / lam) ^ 3))) / lam
def vMode'' (S lam x : ℝ) : ℝ :=
  (S * Real.exp (-x / lam)
    - S ^ 3 / 24 * (1 / 2 * (3 * Real.exp (-x / lam) - 9 * Real.exp (-x / lam) ^ 3))) / lam ^ 2

lemma E_deriv (lam x : ℝ) : HasDerivAt (fun x => Real.exp (-x / lam)) (-Real.exp (-x / lam) / lam) x := by
  refine (((hasDerivAt_id' x).fun_neg.div_const lam).exp).congr_deriv ?_
  ring

lemma vMode_deriv (S lam x : ℝ) : HasDerivAt (vMode S lam) (vMode' S lam x) x := by
  have e := E_deriv lam x
  refine HasDerivAt.congr_deriv (f := vMode S lam) ((e.const_mul S).fun_sub
    ((((e.const_mul 3).fun_sub (e.fun_pow 3)).const_mul (1/2)).const_mul (S ^ 3 / 24))) ?_
  unfold vMode'; push_cast; ring

lemma vMode'_deriv (S lam x : ℝ) : HasDerivAt (vMode' S lam) (vMode'' S lam x) x := by
  have e := E_deriv lam x
  refine HasDerivAt.congr_deriv (f := vMode' S lam) ((((e.const_mul S).fun_sub
    ((((e.const_mul 3).fun_sub ((e.fun_pow 3).const_mul 3)).const_mul (1/2)).const_mul
      (S ^ 3 / 24))).fun_neg).div_const lam) ?_
  unfold vMode''; push_cast; ring

/-- Residual bound `|λ²v'' - sinh v| ≤ S⁵ E³ (1/32 + cosh S/120)`. -/
lemma mode_res {S lam x : ℝ} (hS : 0 < S) (hS4 : S ≤ 4) (hl : 0 < lam) (hx : 0 ≤ x) :
    |lam ^ 2 * vMode'' S lam x - Real.sinh (vMode S lam x)|
      ≤ S ^ 5 * (1 / 32 + Real.cosh S / 120) * Real.exp (-x / lam) ^ 3 := by
  set E := Real.exp (-x / lam) with hE
  have E0 : 0 < E := Real.exp_pos _
  have E1 : E ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
  have E2 : E ^ 2 ≤ 1 := pow_le_one₀ E0.le E1
  have hv : vMode S lam x = S * E - S ^ 3 / 24 * (1 / 2 * (3 * E - E ^ 3)) := rfl
  have hv'' : lam ^ 2 * vMode'' S lam x = S * E - S ^ 3 / 24 * (1 / 2 * (3 * E - 9 * E ^ 3)) := by
    unfold vMode''; rw [← hE]; field_simp
  rw [hv'']
  set v := vMode S lam x
  -- `0 ≤ w := SE - v ≤ S³E/16`
  set w := S ^ 3 / 24 * (1 / 2 * (3 * E - E ^ 3)) with hw
  have a3 : 0 ≤ 3 * E - E ^ 3 := by nlinarith
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have w1 : w ≤ S ^ 3 * E / 16 := by
    have : 0 ≤ S ^ 3 * E ^ 3 := by positivity
    rw [hw]; nlinarith
  have v0 : 0 ≤ v := by
    have : S ^ 3 * E / 16 ≤ S * E := by
      have : S ^ 2 ≤ 16 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hS E0).le]
    linarith
  have vle : v ≤ S * E := by linarith
  have SE : S * E ≤ S := by nlinarith
  obtain ⟨t0, t1⟩ := sinh_taylor (T := S) (C := Real.cosh S) (fun t ht => by
    rw [Real.cosh_le_cosh, abs_of_nonneg ht.1, abs_of_pos hS]; exact ht.2) v ⟨v0, vle.trans SE⟩
  -- cubic difference
  have c0 : 0 ≤ (S * E) ^ 3 - v ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ v0 vle 3)
  have c1 : (S * E) ^ 3 - v ^ 3 ≤ 3 / 16 * S ^ 5 * E ^ 3 := by
    have e : (S * E) ^ 3 - v ^ 3 = w * ((S * E) ^ 2 + (S * E) * v + v ^ 2) := by
      have : v = S * E - w := hv
      rw [this]; ring
    have b : (S * E) ^ 2 + (S * E) * v + v ^ 2 ≤ 3 * (S * E) ^ 2 := by
      have := mul_pos hS E0
      nlinarith
    rw [e]
    calc _ ≤ (S ^ 3 * E / 16) * (3 * (S * E) ^ 2) := by gcongr
      _ = _ := by ring
  have c2 : v ^ 5 ≤ S ^ 5 * E ^ 3 := by
    calc v ^ 5 ≤ (S * E) ^ 5 := pow_le_pow_left₀ v0 vle 5
      _ = S ^ 5 * E ^ 3 * E ^ 2 := by ring
      _ ≤ S ^ 5 * E ^ 3 * 1 := by gcongr
      _ = _ := by ring
  have ch := Real.cosh_pos S
  have c3 := mul_le_mul_of_nonneg_left c2 ch.le
  have id1 : S * E - S ^ 3 / 24 * (1 / 2 * (3 * E - 9 * E ^ 3)) - Real.sinh v
      = ((S * E) ^ 3 - v ^ 3) / 6 - (Real.sinh v - v - v ^ 3 / 6) := by
    have : v = S * E - w := hv
    rw [hw] at this
    linear_combination -this
  rw [id1, abs_le]
  constructor <;> nlinarith [mul_nonneg ch.le (pow_nonneg E0.le 3), pow_pos hS 5, pow_pos E0 3,
    mul_pos (pow_pos hS 5) (pow_pos E0 3)]

/-- `H²` from classical derivatives in the open interval. -/
lemma IsH2.of_derivOn {u u' u'' : ℝ → ℝ} (c : ContinuousOn u (Icc 0 1)) (c' : ContinuousOn u' (Icc 0 1))
    (c'' : ContinuousOn u'' (Icc 0 1)) (h1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (u' x) x)
    (h2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u' (u'' x) x) : IsH2 u u' u'' where
  sq := L2.of_cont c''
  d1 x hx := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (c.mono (Icc_subset_Icc_right hx.2))
      (fun y hy => h1 y ⟨hy.1, hy.2.trans_le hx.2⟩) (IsH2.ii_sub (cont_ii c') hx)]; ring
  d2 x hx := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (c'.mono (Icc_subset_Icc_right hx.2))
      (fun y hy => h2 y ⟨hy.1, hy.2.trans_le hx.2⟩) (IsH2.ii_sub (cont_ii c'') hx)]; ring

/-- Exact solution on the half line: `λ²φ'' = sinh φ` for `x > 0`, `φ'(0) = -S/λ`, `φ → 0`. -/
structure HalfLine (S lam : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Ici 0)
  cont' : ContinuousOn φ' (Ici 0)
  d1 : ∀ x, 0 < x → HasDerivAt φ (φ' x) x
  d2 : ∀ x, 0 < x → HasDerivAt φ' (Real.sinh (φ x) / lam ^ 2) x
  left : φ' 0 = -(S / lam)
  decay : Tendsto φ atTop (𝓝 0)

lemma scale_int (f : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ t in (0:ℝ)..1, f (R * t) = R⁻¹ * ∫ x in (0:ℝ)..R, f x := by
  rw [intervalIntegral.integral_comp_mul_left f hR.ne']; simp

/-- Bound on `[0,R]`. -/
lemma mode_trunc {S lam : ℝ} (hS : 0 < S) (hS4 : S ≤ 4) (hl : 0 < lam) {φ φ' : ℝ → ℝ}
    (sol : HalfLine S lam φ φ') {R : ℝ} (hR : 0 < R) :
    √(∫ x in (0:ℝ)..R, (vMode S lam x - φ x) ^ 2) ≤
      √lam * (S ^ 5 / √6 * (1 / 32 + Real.cosh S / 120)) + √lam * |vMode S lam R - φ R| := by
  have dl : ∀ t, HasDerivAt (fun t => R * t) R t := fun t => lin_deriv R t
  have mp : MapsTo (fun t => R * t) (Icc 0 1) (Ici 0) := fun t ht => mul_nonneg hR.le ht.1
  have cl : ContinuousOn (fun t : ℝ => R * t) (Icc 0 1) := by fun_prop
  have cφ := sol.cont.comp cl mp
  have cφ' := sol.cont'.comp cl mp
  have cv : Continuous (vMode S lam) := continuous_iff_continuousAt.mpr (fun x => (vMode_deriv S lam x).continuousAt)
  have cv'' : Continuous (vMode'' S lam) := by unfold vMode''; fun_prop
  have V : IsH2 (fun t => vMode S lam (R * t)) (fun t => R * vMode' S lam (R * t))
      (fun t => R ^ 2 * vMode'' S lam (R * t)) := by
    refine IsH2.of_deriv (fun t => ?_) (fun t => ?_) (by fun_prop)
    · exact (HasDerivAt.comp (h₂ := vMode S lam) t (vMode_deriv S lam (R * t)) (dl t)).congr_deriv (by ring)
    · exact ((HasDerivAt.comp (h₂ := vMode' S lam) t (vMode'_deriv S lam (R * t)) (dl t)).const_mul R).congr_deriv
        (by ring)
  have Φ : IsH2 (fun t => φ (R * t)) (fun t => R * φ' (R * t))
      (fun t => R ^ 2 * (Real.sinh (φ (R * t)) / lam ^ 2)) := by
    refine IsH2.of_derivOn cφ (continuousOn_const.mul cφ')
      (continuousOn_const.mul ((Real.continuous_sinh.comp_continuousOn cφ).div_const _))
      (fun t ht => ?_) (fun t ht => ?_)
    · exact (HasDerivAt.comp (h₂ := φ) t (sol.d1 (R * t) (mul_pos hR ht.1)) (dl t)).congr_deriv (by ring)
    · exact ((HasDerivAt.comp (h₂ := φ') t (sol.d2 (R * t) (mul_pos hR ht.1)) (dl t)).const_mul R).congr_deriv
        (by ring)
  have SU : SetupC (φ R) Real.sinh Real.cosh univ 1 (lam / R) (R * (S / lam)) _ _ _ _ _ _ :=
    { lam_pos := by positivity, m_pos := one_pos, ival := ordConnected_univ
      deriv := Real.hasDerivAt_sinh, cont := Real.continuous_cosh
      lower := fun t _ => Real.one_le_cosh t, hv := V
      sol := ⟨Φ, ae_of_all _ (fun t => by field_simp), by simp only [mul_zero, sol.left]; ring,
        by simp only [mul_one]⟩
      vI := fun _ _ => mem_univ _, φI := fun _ _ => mem_univ _ }
  have B := SU.l2_bound
  have b0 : R * vMode' S lam (R * 0) + R * (S / lam) = 0 := by
    simp only [vMode', mul_zero, neg_zero, zero_div, Real.exp_zero]; ring
  rw [b0] at B
  simp only [abs_zero, mul_zero, zero_div, add_zero, div_one, Real.one_rpow, mul_one] at B
  -- residual
  have Lr := SU.resL2
  set C := S ^ 5 * (1 / 32 + Real.cosh S / 120) with hC
  have C0 : 0 ≤ C := by have := Real.cosh_pos S; positivity
  have rb : nrm (res Real.sinh (lam / R) (fun t => vMode S lam (R * t))
      (fun t => R ^ 2 * vMode'' S lam (R * t))) ≤ C * √(lam / (6 * R)) := by
    have cE : Continuous (fun t => Real.exp (-(R * t) / lam) ^ 3) := by fun_prop
    calc _ ≤ nrm (fun t => C * Real.exp (-(R * t) / lam) ^ 3) := by
          refine nrm_mono Lr (L2.of_cont (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have := mode_res hS hS4 hl (mul_nonneg hR.le ht.1.le)
          have e : res Real.sinh (lam / R) (fun t => vMode S lam (R * t))
              (fun t => R ^ 2 * vMode'' S lam (R * t)) t
              = lam ^ 2 * vMode'' S lam (R * t) - Real.sinh (vMode S lam (R * t)) := by
            unfold res; field_simp
          rw [e]; exact this
      _ = C * nrm (fun t => Real.exp (-(R * t) / lam) ^ 3) := by rw [nrm_const_mul, abs_of_nonneg C0]
      _ ≤ C * √(lam / (6 * R)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) C0
          have hκ : 0 < 3 * R / lam := by positivity
          have := nrm_exp_le hκ
          have e : ∀ t, (Real.exp (-(R * t) / lam) ^ 3) ^ 2 = Real.exp (-(3 * R / lam) * t) ^ 2 := by
            intro t
            rw [← Real.exp_natCast_mul 3 (-(R * t) / lam)]; congr 2; push_cast; ring
          simp_rw [e]
          refine this.trans (le_of_eq ?_)
          field_simp; norm_num
  -- undo the scaling
  have sR : 0 < √R := Real.sqrt_pos.mpr hR
  have n1 : √(∫ x in (0:ℝ)..R, (vMode S lam x - φ x) ^ 2)
      = √R * nrm (fun t => vMode S lam (R * t) - φ (R * t)) := by
    unfold nrm
    rw [scale_int (fun x => (vMode S lam x - φ x) ^ 2) hR, ← Real.sqrt_mul hR.le]
    congr 1; field_simp
  rw [n1]
  calc _ ≤ √R * (C * √(lam / (6 * R)) + (lam / R) ^ (1 / 2 : ℝ) * |vMode S lam R - φ R|) :=
        mul_le_mul_of_nonneg_left (B.trans (add_le_add rb le_rfl)) sR.le
    _ = _ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hl.le, Real.sqrt_div hl.le,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6), hC]
      have : 0 < √6 := by positivity
      field_simp

/-- **Proposition (mode)** of the paper, on the half line `(0,∞)`. The error is square integrable
and `‖v - φ*‖ ≤ λ^{1/2} (S⁵/√6) (1/32 + cosh S/120)`. -/
theorem mode {S lam : ℝ} (hS : 0 < S) (hS4 : S ≤ 4) (hl : 0 < lam) {φ φ' : ℝ → ℝ}
    (sol : HalfLine S lam φ φ') :
    IntegrableOn (fun x => (vMode S lam x - φ x) ^ 2) (Ioi 0) ∧
    √(∫ x in Ioi (0:ℝ), (vMode S lam x - φ x) ^ 2) ≤
      lam ^ (1 / 2 : ℝ) * (S ^ 5 / √6) * (1 / 32 + Real.cosh S / 120) := by
  rw [← Real.sqrt_eq_rpow]
  set T := √lam * (S ^ 5 / √6 * (1 / 32 + Real.cosh S / 120)) with hT
  have T0 : 0 ≤ T := by have := Real.cosh_pos S; positivity
  have cv : Continuous (vMode S lam) := continuous_iff_continuousAt.mpr (fun x => (vMode_deriv S lam x).continuousAt)
  have cf : ContinuousOn (fun x => (vMode S lam x - φ x) ^ 2) (Ici 0) :=
    (cv.continuousOn.sub sol.cont).pow 2
  have E0 : Tendsto (fun R => Real.exp (-R / lam)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun R : ℝ => R / lam) atTop atTop := tendsto_id.atTop_div_const hl
    refine (tendsto_neg_atTop_atBot.comp this).congr (fun R => ?_)
    simp only [Function.comp]; ring
  have v0 : Tendsto (vMode S lam) atTop (𝓝 0) := by
    have := (E0.const_mul S).sub ((((E0.const_mul 3).sub (E0.pow 3)).const_mul (1/2)).const_mul (S ^ 3 / 24))
    show Tendsto (fun x => vMode S lam x) atTop (𝓝 0)
    simpa [vMode] using this
  have lim : Tendsto (fun R => (T + √lam * |vMode S lam R - φ R|) ^ 2) atTop (𝓝 (T ^ 2)) := by
    have := (((v0.sub sol.decay).abs.const_mul √lam).const_add T).pow 2
    simpa using this
  have bd : ∀ R, 0 < R → ∫ x in (0:ℝ)..R, (vMode S lam x - φ x) ^ 2
      ≤ (T + √lam * |vMode S lam R - φ R|) ^ 2 := by
    intro R hR
    have := mode_trunc hS hS4 hl sol hR
    exact (Real.sqrt_le_left (by positivity)).mp this
  have int : IntegrableOn (fun x => (vMode S lam x - φ x) ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (T ^ 2 + 1) 0
      (l := atTop) (b := fun R : ℝ => R) (fun R => ?_) tendsto_id ?_
    · exact ((cf.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [lim.eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop 0] with R h1 h2
      have na : ∀ x, ‖(vMode S lam x - φ x) ^ 2‖ = (vMode S lam x - φ x) ^ 2 := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [na]
      exact (bd R h2).trans h1.le
  refine ⟨int, ?_⟩
  have l1 := intervalIntegral_tendsto_integral_Ioi 0 int (tendsto_id (α := ℝ) (x := atTop))
  have l2 : ∫ x in Ioi (0:ℝ), (vMode S lam x - φ x) ^ 2 ≤ T ^ 2 :=
    le_of_tendsto_of_tendsto l1 lim (by filter_upwards [eventually_gt_atTop 0] with R hR using bd R hR)
  calc _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt l2
    _ = T := Real.sqrt_sq T0
    _ = _ := by rw [hT]; ring

end PNP
