import PnpProofs.Plane

/-! # Poincaré (constant `H/π`) and Hardy (constant `2`) inequalities between two walls -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

section
variable {f f' : ℝ → ℝ} {H : ℝ}

/-- **Poincaré inequality** with the sharp constant: `‖f‖ ≤ (H/π)‖f'‖` if `f(0) = f(H) = 0`. -/
lemma poincare (hH : 0 < H) (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') (h0 : f 0 = 0)
    (h1 : f H = 0) : ∫ y in (0:ℝ)..H, f y ^ 2 ≤ (H / Real.pi) ^ 2 * ∫ y in (0:ℝ)..H, f' y ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hπ := Real.pi_pos
  have key : ∀ δ ∈ Ioo 0 (Real.pi / 2),
      ((Real.pi - 2 * δ) / H) ^ 2 * ∫ y in (0:ℝ)..H, f y ^ 2 ≤ ∫ y in (0:ℝ)..H, f' y ^ 2 := by
    intro δ hδ
    set μ := (Real.pi - 2 * δ) / H with hμ
    have μ0 : 0 < μ := div_pos (by linarith [hδ.2]) hH
    have μH : μ * H = Real.pi - 2 * δ := by rw [hμ]; field_simp
    have sp : ∀ y ∈ Icc 0 H, 0 < Real.sin (μ * y + δ) := by
      intro y hy
      have a := mul_nonneg μ0.le hy.1
      have b := mul_le_mul_of_nonneg_left hy.2 μ0.le
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hδ.1]) (by linarith [hδ.1])
    have dθ : ∀ y, HasDerivAt (fun y => μ * y + δ) μ y := fun y => (lin_deriv μ y).add_const δ
    set F : ℝ → ℝ := fun y => f y ^ 2 * (Real.cos (μ * y + δ) / Real.sin (μ * y + δ)) with hF
    set F' : ℝ → ℝ := fun y => 2 * f y * f' y * (Real.cos (μ * y + δ) / Real.sin (μ * y + δ))
      - μ * f y ^ 2 * (1 + (Real.cos (μ * y + δ) / Real.sin (μ * y + δ)) ^ 2) with hF'
    have cot : ContinuousOn (fun y => Real.cos (μ * y + δ) / Real.sin (μ * y + δ)) (Icc 0 H) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => (sp y hy).ne')
    have cF' : ContinuousOn F' (Icc 0 H) :=
      ((by fun_prop : Continuous fun y => 2 * f y * f' y).continuousOn.mul cot).sub
        ((by fun_prop : Continuous fun y => μ * f y ^ 2).continuousOn.mul (continuousOn_const.add (cot.pow 2)))
    have ftc : ∫ y in (0:ℝ)..H, F' y = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun y hy => ?_)
        (cF'.intervalIntegrable_of_Icc hH.le)]
      · simp [hF, h0, h1]
      · rw [uIcc_of_le hH.le] at hy
        have s0 := (sp y hy).ne'
        refine HasDerivAt.congr_deriv (((hd y).fun_pow 2).fun_mul (((dθ y).cos).fun_div ((dθ y).sin) s0)) ?_
        simp only [hF']
        push_cast
        field_simp
        ring
    have sq : 0 ≤ ∫ y in (0:ℝ)..H, (f' y - μ * f y * (Real.cos (μ * y + δ) / Real.sin (μ * y + δ))) ^ 2 :=
      intervalIntegral.integral_nonneg hH.le (fun _ _ => sq_nonneg _)
    have e : ∫ y in (0:ℝ)..H, (f' y - μ * f y * (Real.cos (μ * y + δ) / Real.sin (μ * y + δ))) ^ 2
        = (∫ y in (0:ℝ)..H, f' y ^ 2) - μ ^ 2 * (∫ y in (0:ℝ)..H, f y ^ 2) - μ * ∫ y in (0:ℝ)..H, F' y := by
      have i1 : IntervalIntegrable (fun y => f' y ^ 2) volume 0 H := (hc.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun y => μ ^ 2 * f y ^ 2) volume 0 H :=
        (by fun_prop : Continuous fun y => μ ^ 2 * f y ^ 2).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun y => μ * F' y) volume 0 H :=
        (cF'.intervalIntegrable_of_Icc hH.le).const_mul μ
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      simp only [hF']; ring
    rw [e, ftc] at sq
    linarith
  have lim : Tendsto (fun δ : ℝ => ((Real.pi - 2 * δ) / H) ^ 2 * ∫ y in (0:ℝ)..H, f y ^ 2) (𝓝[>] 0)
      (𝓝 (((Real.pi - 2 * 0) / H) ^ 2 * ∫ y in (0:ℝ)..H, f y ^ 2)) :=
    ((by fun_prop : Continuous fun δ : ℝ => ((Real.pi - 2 * δ) / H) ^ 2 * ∫ y in (0:ℝ)..H, f y ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have fin := le_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < Real.pi / 2 by positivity)] with δ hδ using key δ hδ)
  rw [mul_zero, sub_zero] at fin
  have := mul_le_mul_of_nonneg_left fin (sq_nonneg (H / Real.pi))
  rw [← mul_assoc, ← mul_pow] at this
  have o : H / Real.pi * (Real.pi / H) = 1 := by field_simp
  rwa [o, one_pow, one_mul] at this

/-- Hardy's inequality on `[0,T]` for functions vanishing at `0`, with a shift `ε > 0`. -/
lemma hardy_half {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hd : ∀ y, HasDerivAt f (f' y) y)
    (hc : Continuous f') (h0 : f 0 = 0) :
    ∫ y in (0:ℝ)..T, (f y / (y + ε)) ^ 2 ≤ 4 * ∫ y in (0:ℝ)..T, f' y ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have p : ∀ y ∈ Icc 0 T, 0 < y + ε := fun y hy => by linarith [hy.1]
  have cr : ContinuousOn (fun y => f y / (y + ε)) (Icc 0 T) :=
    cf.continuousOn.div (by fun_prop) (fun y hy => (p y hy).ne')
  set F' : ℝ → ℝ := fun y => 2 * f' y * (f y / (y + ε)) - (f y / (y + ε)) ^ 2 with hF'
  have cF' : ContinuousOn F' (Icc 0 T) :=
    ((by fun_prop : Continuous fun y => 2 * f' y).continuousOn.mul cr).sub (cr.pow 2)
  have ftc : 0 ≤ ∫ y in (0:ℝ)..T, F' y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f y ^ 2 / (y + ε)) (fun y hy => ?_)
      (cF'.intervalIntegrable_of_Icc hT)]
    · have := p T (right_mem_Icc.mpr hT)
      rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
      positivity
    · rw [uIcc_of_le hT] at hy
      have := (p y hy).ne'
      refine HasDerivAt.congr_deriv (((hd y).fun_pow 2).fun_div ((hasDerivAt_id' y).add_const ε) this) ?_
      simp only [hF']; push_cast; field_simp
  have i1 : IntervalIntegrable (fun y => 4 * f' y ^ 2) volume 0 T :=
    (by fun_prop : Continuous fun y => 4 * f' y ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => (f y / (y + ε)) ^ 2) volume 0 T :=
    (cr.pow 2).intervalIntegrable_of_Icc hT
  have i3 : IntervalIntegrable (fun y => 2 * F' y) volume 0 T :=
    (cF'.intervalIntegrable_of_Icc hT).const_mul 2
  have sq : 0 ≤ ∫ y in (0:ℝ)..T, (2 * f' y - f y / (y + ε)) ^ 2 :=
    intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  have e : ∫ y in (0:ℝ)..T, (2 * f' y - f y / (y + ε)) ^ 2
      = (∫ y in (0:ℝ)..T, 4 * f' y ^ 2) - (∫ y in (0:ℝ)..T, (f y / (y + ε)) ^ 2)
        - ∫ y in (0:ℝ)..T, 2 * F' y := by
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    simp only [hF']; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at sq
  linarith

/-- Distance to the nearer wall. -/
def dist2 (H y : ℝ) : ℝ := min y (H - y)

/-- **Hardy's inequality** between two walls, `‖f/(d+ε)‖ ≤ 2‖f'‖`. -/
lemma hardy {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f')
    (h0 : f 0 = 0) (h1 : f H = 0) :
    ∫ y in (0:ℝ)..H, (f y / (dist2 H y + ε)) ^ 2 ≤ 4 * ∫ y in (0:ℝ)..H, f' y ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hh : 0 ≤ H / 2 := by positivity
  have A := hardy_half (T := H / 2) hh hε hd hc h0
  have B := hardy_half (f := fun y => f (H - y)) (f' := fun y => -f' (H - y)) (T := H / 2) hh hε
    (fun y => by
      have := HasDerivAt.comp (h₂ := f) y (hd (H - y)) ((hasDerivAt_id' y).const_sub H)
      exact this.congr_deriv (by ring)) (by fun_prop) (by simpa using h1)
  have s1 : ∫ y in (0:ℝ)..H/2, (f (H - y) / (y + ε)) ^ 2 = ∫ y in (H/2)..H, (f y / (H - y + ε)) ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := H / 2) (fun y => (f y / (H - y + ε)) ^ 2) H
    simp only [sub_sub_cancel, sub_zero] at this
    rw [this]; congr 1; ring
  have s2 : ∫ y in (0:ℝ)..H/2, (-f' (H - y)) ^ 2 = ∫ y in (H/2)..H, f' y ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := H / 2) (fun y => (f' y) ^ 2) H
    simp only [sub_zero] at this
    simp only [neg_sq]
    rw [this]; congr 1; ring
  rw [s1, s2] at B
  have cc : ContinuousOn (fun y => (f y / (dist2 H y + ε)) ^ 2) (Icc 0 H) := by
    refine (cf.continuousOn.div (by unfold dist2; fun_prop) (fun y hy => ?_)).pow 2
    have : 0 ≤ dist2 H y := le_min hy.1 (by linarith [hy.2])
    linarith
  have j1 : IntervalIntegrable (fun y => (f y / (dist2 H y + ε)) ^ 2) volume 0 (H/2) :=
    (cc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hh
  have j2 : IntervalIntegrable (fun y => (f y / (dist2 H y + ε)) ^ 2) volume (H/2) H :=
    (cc.mono (Icc_subset_Icc_left hh)).intervalIntegrable_of_Icc (by linarith)
  have k : ∀ a b : ℝ, IntervalIntegrable (fun y => f' y ^ 2) volume a b := fun a b => (hc.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2,
    ← intervalIntegral.integral_add_adjacent_intervals (k 0 (H/2)) (k (H/2) H), mul_add]
  refine add_le_add (le_of_eq_of_le ?_ A) (le_of_eq_of_le ?_ B)
  · refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hh] at hy
    have : dist2 H y = y := min_eq_left (by linarith [hy.2])
    simp only [this]
  · refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le (by linarith)] at hy
    have : dist2 H y = H - y := min_eq_right (by linarith [hy.1])
    simp only [this]

end
end PNP
