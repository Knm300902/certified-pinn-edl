import PnpProofs.ThreeField

/-! # Bounds of the exact solution, Proposition (signal), Proposition (Ubound) -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- `0 ≤ φ*` for `K ≥ 0` when `h` is increasing with `h 0 = 0` (strictly: `h' ≥ m > 0` on the range). -/
lemma pb_nonneg {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K : ℝ} {φ φ' φ'' : ℝ → ℝ} (hm : 0 < m)
    (hI : I.OrdConnected) (hh : ∀ t, HasDerivAt h (h' t) t) (hmI : ∀ t ∈ I, m ≤ h' t)
    (h0 : h 0 = 0) (h0I : (0:ℝ) ∈ I) (sol : IsPB h lam K φ φ' φ'') (hφI : ∀ x ∈ Icc (0:ℝ) 1, φ x ∈ I)
    (hK : 0 ≤ K) : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x := by
  intro x hx
  have := onesided_sup (lam := lam) sol.h2.neg hm (by linarith [sol.right]) (by linarith [sol.left]) (by
    filter_upwards [sol.eq, ae_restrict_mem measurableSet_Ioc] with y hy hym hpos
    have := strong_mono hI hh hmI (hφI y (Ioc_subset_Icc_self hym)) h0I (by linarith)
    rw [h0] at this
    linarith) x hx
  linarith

/-- `φ*` is non-increasing. -/
lemma pb_slope {h : ℝ → ℝ} {lam K : ℝ} {φ φ' φ'' : ℝ → ℝ} (hl : 0 < lam)
    (sol : IsPB h lam K φ φ' φ'') (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x) (hh : ∀ t, 0 ≤ t → 0 ≤ h t) :
    ∀ x ∈ Icc (0:ℝ) 1, φ' x ≤ 0 := by
  have cd := sol.h2.cont'
  -- `φ'` is monotone
  have mono : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → φ' x ≤ φ' y := by
    intro x hx y hy hxy
    have ix := IsH2.ii_sub sol.h2.sq.ii hx
    have iy := IsH2.ii_sub sol.h2.sq.ii hy
    rw [sol.h2.d2 x hx, sol.h2.d2 y hy,
      ← intervalIntegral.integral_add_adjacent_intervals ix (ix.symm.trans iy)]
    have : 0 ≤ ∫ t in x..y, φ'' t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
      have := ae_restrict_of_ae_restrict_of_subset
        (show Ioc x y ⊆ Ioc (0:ℝ) 1 from Ioc_subset_Ioc hx.1 hy.2)
        (sol.eq.and (ae_restrict_mem measurableSet_Ioc))
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [this] with t ht
      have h1 := hh _ (hpos t (Ioc_subset_Icc_self ht.2))
      rw [← ht.1] at h1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h1
    linarith
  -- if `φ'(x) > 0` then `φ(1) > φ(x) ≥ 0`
  intro x hx
  by_contra hne
  push Not at hne
  rcases hx.2.eq_or_lt with rfl | hx1
  · -- `φ'(1) > 0`: by continuity `φ' > 0` slightly to the left
    have hc := cd 1 hx
    have ev : ∀ᶠ y in 𝓝[Icc 0 1] (1:ℝ), 0 < φ' y := hc.eventually (lt_mem_nhds hne)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
    obtain ⟨δ, hδ, H⟩ := ev
    set y := max 0 (1 - δ / 2) with hy
    have hy0 : 0 ≤ y := le_max_left _ _
    have hy1 : y < 1 := max_lt (by norm_num) (by linarith)
    have hyp : 0 < φ' y := H (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (1 - δ / 2)]) ⟨hy0, hy1.le⟩
    have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hy0, hy1.le⟩
    have e1 := sol.h2.d1 1 hx
    have e2 := sol.h2.d1 y hyI
    have ii := cont_ii cd
    have iy := IsH2.ii_sub ii hyI
    rw [← intervalIntegral.integral_add_adjacent_intervals iy (iy.symm.trans ii)] at e1
    have : 0 < ∫ t in y..1, φ' t := by
      refine intervalIntegral.integral_pos hy1 (cd.mono (Icc_subset_Icc_left hy0)) (fun t ht => ?_)
        ⟨y, left_mem_Icc.mpr hy1.le, hyp⟩
      exact hyp.le.trans (mono y hyI t ⟨hy0.trans ht.1.le, ht.2⟩ ht.1.le)
    have := hpos y hyI
    linarith [sol.right]
  · have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    have e1 := sol.h2.d1 1 one
    have e2 := sol.h2.d1 x hx
    have ii := cont_ii cd
    have iy := IsH2.ii_sub ii hx
    rw [← intervalIntegral.integral_add_adjacent_intervals iy (iy.symm.trans ii)] at e1
    have : 0 < ∫ t in x..1, φ' t := by
      refine intervalIntegral.integral_pos hx1 (cd.mono (Icc_subset_Icc_left hx.1)) (fun t ht => ?_)
        ⟨x, left_mem_Icc.mpr hx1.le, hne⟩
      exact hne.le.trans (mono x hx t ⟨hx.1.trans ht.1.le, ht.2⟩ ht.1.le)
    have := hpos x hx
    linarith [sol.right]

/-- `φ*(x) ≤ φ*(0)`. -/
lemma pb_le_zero {h : ℝ → ℝ} {lam K : ℝ} {φ φ' φ'' : ℝ → ℝ} (hl : 0 < lam)
    (sol : IsPB h lam K φ φ' φ'') (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x) (hh : ∀ t, 0 ≤ t → 0 ≤ h t) :
    ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ φ 0 := by
  intro x hx
  rw [sol.h2.d1 x hx]
  have := pb_slope hl sol hpos hh
  have : ∫ t in (0:ℝ)..x, φ' t ≤ ∫ t in (0:ℝ)..x, (0:ℝ) :=
    intervalIntegral.integral_mono_on hx.1 (IsH2.ii_sub (cont_ii sol.h2.cont') hx) (by simp)
      (fun t ht => this t ⟨ht.1, ht.2.trans hx.2⟩)
  simp at this
  linarith

/-- First integral: `∫₀^{φ*(0)} h ≤ S²/2`, `S = λK`. -/
lemma pb_first_integral {h : ℝ → ℝ} {lam K : ℝ} {φ φ' φ'' : ℝ → ℝ} (hc : Continuous h)
    (sol : IsPB h lam K φ φ' φ'') : ∫ t in (0:ℝ)..φ 0, h t ≤ (lam * K) ^ 2 / 2 := by
  -- d/dx of `H(φ)` against `λ² φ'' φ'`
  have H : ∀ t, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, h u) (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have a := primitive_mul sol.h2.sq.ii sol.h2.sq.ii sol.h2.d2 sol.h2.d2 1 (by constructor <;> norm_num)
  have cH : Continuous (fun s => ∫ u in (0:ℝ)..s, h u) :=
    continuous_iff_continuousAt.mpr (fun x => (H x).continuousAt)
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun x => ∫ u in (0:ℝ)..φ x, h u) (f' := fun x => h (φ x) * φ' x) (by norm_num)
    (cH.comp_continuousOn sol.h2.cont) (fun x hx => (H (φ x)).comp x (sol.h2.hasDeriv hx))
    (cont_ii ((hc.comp_continuousOn sol.h2.cont).mul sol.h2.cont'))
  have e : lam ^ 2 * ∫ t in (0:ℝ)..1, (φ'' t * φ' t + φ' t * φ'' t)
      = 2 * ∫ t in (0:ℝ)..1, h (φ t) * φ' t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have := (ae_restrict_iff' measurableSet_Ioc).mp sol.eq
    filter_upwards [this] with x hx hm
    rw [uIoc_of_le (by norm_num)] at hm
    rw [← hx hm]; ring
  rw [b, sol.right] at e
  simp only [intervalIntegral.integral_same] at e
  rw [sol.left] at a
  nlinarith [sq_nonneg (lam * φ' 1)]

/-- **Grahame bound** (after Theorem 1): if `∫₀^{φ₀} h = S²/2` with `φ₀ ≥ 0` then `0 ≤ φ* ≤ φ₀`. -/
theorem grahame {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K φ₀ : ℝ} {φ φ' φ'' : ℝ → ℝ} (hl : 0 < lam)
    (hm : 0 < m) (hI : I.OrdConnected) (hh : ∀ t, HasDerivAt h (h' t) t) (hmI : ∀ t ∈ I, m ≤ h' t)
    (h0 : h 0 = 0) (h0I : (0:ℝ) ∈ I) (hinc : ∀ t, 0 < t → 0 < h t)
    (sol : IsPB h lam K φ φ' φ'') (hφI : ∀ x ∈ Icc (0:ℝ) 1, φ x ∈ I) (hK : 0 ≤ K)
    (hφ₀ : 0 ≤ φ₀) (hG : ∫ t in (0:ℝ)..φ₀, h t = (lam * K) ^ 2 / 2) :
    ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x ∧ φ x ≤ φ₀ := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hh x).continuousAt)
  have pos := pb_nonneg hm hI hh hmI h0 h0I sol hφI hK
  have hn : ∀ t, 0 ≤ t → 0 ≤ h t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · rw [h0]
    · exact (hinc t h).le
  intro x hx
  refine ⟨pos x hx, (pb_le_zero hl sol pos hn x hx).trans ?_⟩
  by_contra hne
  push Not at hne
  have a := pb_first_integral hc sol
  have b : 0 < ∫ t in φ₀..φ 0, h t :=
    intervalIntegral.integral_pos hne hc.continuousOn (fun t ht => hn t (hφ₀.trans ht.1.le))
      ⟨φ 0, right_mem_Icc.mpr hne.le, hinc _ (hφ₀.trans_lt hne)⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 φ₀)
    (hc.intervalIntegrable φ₀ (φ 0)), hG] at a
  linarith

/-- **Proposition (signal), (i)**: `‖φ*‖² ≤ ½ K² λ³`. -/
theorem signal_i {lam K : ℝ} (hl : 0 < lam) (hK : 0 < K) {φ φ' φ'' : ℝ → ℝ}
    (sol : IsPB Real.sinh lam K φ φ' φ'') : nrm φ ^ 2 ≤ 1 / 2 * K ^ 2 * lam ^ 3 := by
  have pos := pb_nonneg (I := univ) one_pos ordConnected_univ Real.hasDerivAt_sinh
    (fun t _ => Real.one_le_cosh t) Real.sinh_zero (mem_univ _) sol (fun _ _ => mem_univ _) hK.le
  set κ := 1 / lam with hκ
  have hκ0 : 0 < κ := by positivity
  have hκl : lam ^ 2 * κ ^ 2 = 1 := by rw [hκ]; field_simp
  have hB := bar_h2 κ (K * lam) 0
  have A0 : 0 ≤ K * lam := by positivity
  have hBn := bar_nonneg (κ := κ) A0 le_rfl
  have up := onesided_sup (lam := lam) (sol.h2.sub hB) one_pos
    (by simp only [sol.right]; linarith [hBn 1])
    (by simp only [sol.left, bar'_zero]; rw [hκ]; field_simp; linarith) (by
      filter_upwards [sol.eq] with y hy hpos
      have h1 : φ y ≤ Real.sinh (φ y) := Real.self_le_sinh_iff.mpr (by linarith [hBn y])
      have h2 : lam ^ 2 * (κ ^ 2 * bar κ (K * lam) 0 y) = bar κ (K * lam) 0 y := by
        rw [← mul_assoc, hκl, one_mul]
      have h3 : lam ^ 2 * (φ'' y - κ ^ 2 * bar κ (K * lam) 0 y)
          = Real.sinh (φ y) - bar κ (K * lam) 0 y := by rw [mul_sub, hy, h2]
      rw [h3]
      linarith)
  have hb : ∀ x, bar κ (K * lam) 0 x = K * lam * Real.exp (-κ * x) := by intro x; simp [bar]
  have cE : Continuous (fun x => K * lam * Real.exp (-κ * x)) := by fun_prop
  have h1 : nrm φ ≤ nrm (fun x => K * lam * Real.exp (-κ * x)) := by
    refine nrm_mono (L2.of_cont sol.h2.cont) (L2.of_cont cE.continuousOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := Ioc_subset_Icc_self hx
    rw [abs_of_nonneg (pos x hx'), ← hb]
    linarith [up x hx']
  rw [nrm_const_mul, abs_of_nonneg A0] at h1
  have h2 := nrm_exp_le hκ0
  rw [← nrm_sq] at h2
  calc nrm φ ^ 2 ≤ (K * lam * nrm (fun x => Real.exp (-κ * x))) ^ 2 :=
        pow_le_pow_left₀ (nrm_nonneg _) h1 2
    _ = (K * lam) ^ 2 * nrm (fun x => Real.exp (-κ * x)) ^ 2 := by ring
    _ ≤ (K * lam) ^ 2 * (1 / (2 * κ)) := by gcongr
    _ = _ := by rw [hκ]; field_simp

/-- The perturbation `a cos(πx/2)`. -/
def pc (a x : ℝ) : ℝ := a * Real.cos (Real.pi / 2 * x)
def pc' (a x : ℝ) : ℝ := -(a * (Real.pi / 2) * Real.sin (Real.pi / 2 * x))
def pc'' (a x : ℝ) : ℝ := -(a * (Real.pi / 2) ^ 2 * Real.cos (Real.pi / 2 * x))

lemma pc_h2 (a : ℝ) : IsH2 (pc a) (pc' a) (pc'' a) := by
  refine IsH2.of_deriv (fun x => ?_) (fun x => ?_) (by unfold pc''; fun_prop)
  · refine HasDerivAt.congr_deriv (f := pc a) (((lin_deriv (Real.pi / 2) x).cos).const_mul a) ?_
    unfold pc'; ring
  · refine HasDerivAt.congr_deriv (f := pc' a)
      (((lin_deriv (Real.pi / 2) x).sin).const_mul (a * (Real.pi / 2))).fun_neg ?_
    unfold pc''; ring

lemma integral_cos_sq : ∫ x in (0:ℝ)..1, Real.cos (Real.pi / 2 * x) ^ 2 = 1 / 2 := by
  have hπ := Real.pi_pos
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun x => x / 2 + Real.sin (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x) / Real.pi)
      (Real.cos (Real.pi / 2 * x) ^ 2) x := by
    intro x _
    have := ((hasDerivAt_id' x).div_const 2).fun_add
      ((((lin_deriv (Real.pi / 2) x).sin).fun_mul ((lin_deriv (Real.pi / 2) x).cos)).div_const Real.pi)
    convert this using 1
    have hs := Real.sin_sq (Real.pi / 2 * x)
    have e : (Real.cos (Real.pi / 2 * x) * (Real.pi / 2) * Real.cos (Real.pi / 2 * x) +
          Real.sin (Real.pi / 2 * x) * (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2))) / Real.pi
        = (Real.cos (Real.pi / 2 * x) ^ 2 - Real.sin (Real.pi / 2 * x) ^ 2) / 2 := by
      field_simp
      ring
    rw [e, hs]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- `e^{c u}` belongs to `H²` when `u` does. -/
lemma IsH2.exp {u u' u'' : ℝ → ℝ} (h : IsH2 u u' u'') (c : ℝ) :
    IsH2 (fun x => Real.exp (c * u x)) (fun x => c * u' x * Real.exp (c * u x))
      (fun x => c * u'' x * Real.exp (c * u x) + c * u' x * (c * u' x * Real.exp (c * u x))) := by
  have ce : ContinuousOn (fun x => Real.exp (c * u x)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h.cont)
  have ce' : ContinuousOn (fun x => c * u' x * Real.exp (c * u x)) (Icc 0 1) :=
    (continuousOn_const.mul h.cont').mul ce
  have D1 : ∀ x ∈ Icc (0:ℝ) 1, Real.exp (c * u x) = Real.exp (c * u 0)
      + ∫ t in (0:ℝ)..x, c * u' t * Real.exp (c * u t) := by
    intro x hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => Real.exp (c * u x)) hx.1
      (ce.mono (Icc_subset_Icc_right hx.2)) (fun y hy => ?_) (IsH2.ii_sub (cont_ii ce') hx)]
    · ring
    · have := ((h.hasDeriv ⟨hy.1, hy.2.trans_le hx.2⟩).const_mul c).exp
      convert this using 1; ring
  refine ⟨?_, D1, ?_⟩
  · exact (L2.mul_cont (h.sq.const_mul c) ce).add
      (L2.of_cont ((continuousOn_const.mul h.cont').mul ce'))
  · have E2 : ∀ x ∈ Icc (0:ℝ) 1, c * u' x = c * u' 0 + ∫ t in (0:ℝ)..x, c * u'' t := by
      intro x hx
      rw [intervalIntegral.integral_const_mul, h.d2 x hx]; ring
    exact primitive_mul (h.sq.ii.const_mul c) (cont_ii ce') E2 D1

/-- `cosh φ* ≤ 1 + S²/2`. -/
lemma cosh_le {lam K : ℝ} (hl : 0 < lam) (hK : 0 < K) {φ φ' φ'' : ℝ → ℝ}
    (sol : IsPB Real.sinh lam K φ φ' φ'') : ∀ x ∈ Icc (0:ℝ) 1,
      0 ≤ φ x ∧ Real.cosh (φ x) ≤ 1 + (lam * K) ^ 2 / 2 := by
  have pos := pb_nonneg (I := univ) one_pos ordConnected_univ Real.hasDerivAt_sinh
    (fun t _ => Real.one_le_cosh t) Real.sinh_zero (mem_univ _) sol (fun _ _ => mem_univ _) hK.le
  have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := fun t ht => Real.sinh_nonneg_iff.mpr ht
  intro x hx
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have a := pb_first_integral Real.continuous_sinh sol
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cosh t)
    (Real.continuous_sinh.intervalIntegrable _ _), Real.cosh_zero] at a
  have b : Real.cosh (φ x) ≤ Real.cosh (φ 0) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (pos x hx), abs_of_nonneg (pos 0 zero)]
    exact pb_le_zero hl sol pos hn x hx
  exact ⟨pos x hx, by linarith⟩

/-- **Proposition (signal), (ii)**. The state `φ_a = φ* + a cos(πx/2)`, `C_i = e^{-Z_i φ_a}`
(`Z₁ = 1`, `Z₂ = -1`) satisfies all boundary conditions, has zero flux and positive concentrations,
has error `a/√2`, and its loss is bounded as claimed, with `S = λK`. -/
theorem signal_ii {lam K a : ℝ} (hl : 0 < lam) (hK : 0 < K) (ha : 0 < a)
    {φ φ' φ'' : ℝ → ℝ} (sol : IsPB Real.sinh lam K φ φ' φ'') :
    ∃ u u' u'' C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ → ℝ,
      IsH2 u u' u'' ∧ IsH2 C₁ C₁' C₁'' ∧ IsH2 C₂ C₂' C₂'' ∧
      (∀ x, u x = φ x + a * Real.cos (Real.pi * x / 2)) ∧
      (∀ x, C₁ x = Real.exp (-u x)) ∧ (∀ x, C₂ x = Real.exp (u x)) ∧
      u' 0 = -K ∧ u 1 = 0 ∧ C₁ 1 = 1 ∧ C₂ 1 = 1 ∧
      (∀ x, flux 1 C₁ C₁' u' x = 0) ∧ (∀ x, flux (-1) C₂ C₂' u' x = 0) ∧
      (∀ x, 0 < C₁ x) ∧ (∀ x, 0 < C₂ x) ∧
      nrm (fun x => u x - φ x) = a / √2 ∧
      loss3 lam K u u' u'' C₁ C₁' C₁'' C₂ C₂' C₂'' ≤
        2 * a ^ 2 * (Real.pi ^ 2 * lam ^ 2 / 4 + Real.exp a * (1 + (lam * K) ^ 2 / 2)) ^ 2 := by
  have U := sol.h2.add (pc_h2 a)
  set u : ℝ → ℝ := fun x => φ x + pc a x with hu
  set u' : ℝ → ℝ := fun x => φ' x + pc' a x with hu'
  set u'' : ℝ → ℝ := fun x => φ'' x + pc'' a x with hu''
  have E1 := U.exp (-1)
  have E2 := U.exp 1
  have u1 : u 1 = 0 := by simp [hu, sol.right, pc]
  have u0 : u' 0 = -K := by simp [hu', sol.left, pc']
  have ncos : nrm (fun x => Real.cos (Real.pi / 2 * x)) = 1 / √2 := by
    unfold nrm; rw [integral_cos_sq, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have f1 : ∀ x, flux 1 (fun x => Real.exp (-1 * u x)) (fun x => -1 * u' x * Real.exp (-1 * u x)) u' x = 0 := by
    intro x; unfold flux; ring
  have f2 : ∀ x, flux (-1) (fun x => Real.exp (1 * u x)) (fun x => 1 * u' x * Real.exp (1 * u x)) u' x = 0 := by
    intro x; unfold flux; ring
  refine ⟨u, u', u'', _, _, _, _, _, _, U, E1, E2, fun x => ?_, fun x => ?_, fun x => ?_, u0, u1,
    by simp [u1], by simp [u1], f1, f2, fun x => Real.exp_pos _, fun x => Real.exp_pos _, ?_, ?_⟩
  · simp only [hu, pc]; ring_nf
  · rw [neg_one_mul]
  · rw [one_mul]
  · have : (fun x => u x - φ x) = fun x => a * Real.cos (Real.pi / 2 * x) := by
      funext x; simp only [hu, pc]; ring
    rw [this, nrm_const_mul, ncos, abs_of_pos ha]; ring
  · set B := Real.pi ^ 2 * lam ^ 2 / 4 + Real.exp a * (1 + (lam * K) ^ 2 / 2) with hB
    have hB0 : 0 ≤ B := by positivity
    have d1 : ∀ x, fluxD 1 (fun x => Real.exp (-1 * u x)) (fun x => -1 * u' x * Real.exp (-1 * u x))
        (fun x => -1 * u'' x * Real.exp (-1 * u x) + -1 * u' x * (-1 * u' x * Real.exp (-1 * u x)))
        u' u'' x = 0 := by intro x; unfold fluxD; ring
    have d2 : ∀ x, fluxD (-1) (fun x => Real.exp (1 * u x)) (fun x => 1 * u' x * Real.exp (1 * u x))
        (fun x => 1 * u'' x * Real.exp (1 * u x) + 1 * u' x * (1 * u' x * Real.exp (1 * u x)))
        u' u'' x = 0 := by intro x; unfold fluxD; ring
    have z1 := funext d1
    have z2 := funext d2
    unfold loss3
    rw [z1, z2, f1, f2, u0, u1]
    have nz : nrm (fun _ => (0:ℝ)) = 0 := by rw [nrm_const, abs_zero]
    rw [nz]
    simp only [u1, mul_zero, Real.exp_zero, sub_self, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have key : nrm (rPoisson lam u'' (fun x => Real.exp (-1 * u x)) (fun x => Real.exp (1 * u x)))
        ≤ nrm (fun x => (2 * a * B) * Real.cos (Real.pi / 2 * x)) := by
      refine nrm_mono ((U.sq.const_mul (-2 * lam ^ 2)).sub (L2.of_cont (E1.cont.sub E2.cont)))
        (L2.of_cont (by fun_prop)) ?_
      filter_upwards [sol.eq, ae_restrict_mem measurableSet_Ioc] with x hx hm
      have hx' := Ioc_subset_Icc_self hm
      obtain ⟨p0, pc1⟩ := cosh_le hl hK sol x hx'
      set c := Real.cos (Real.pi / 2 * x) with hc
      have c0 : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [Real.pi_pos, hx'.1]) (by nlinarith [Real.pi_pos, hx'.2])
      have c1 : c ≤ 1 := Real.cos_le_one _
      have ux : u x = φ x + a * c := rfl
      have dle : 0 ≤ a * c := by positivity
      have dle' : a * c ≤ a := by nlinarith
      have low : 0 ≤ Real.sinh (φ x + a * c) - Real.sinh (φ x) :=
        sub_nonneg.mpr (Real.sinh_le_sinh.mpr (by linarith))
      have ch : Real.cosh (φ x + a) ≤ Real.exp a * (1 + (lam * K) ^ 2 / 2) := by
        rw [Real.cosh_add, ← Real.cosh_add_sinh a]
        have s1 : Real.sinh (φ x) ≤ Real.cosh (φ x) := (Real.sinh_lt_cosh _).le
        have s2 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha.le
        have s3 := Real.cosh_pos a
        nlinarith [mul_le_mul_of_nonneg_right s1 s2, mul_le_mul_of_nonneg_left pc1 (by linarith : 0 ≤ Real.cosh a + Real.sinh a)]
      have up : Real.sinh (φ x + a * c) - Real.sinh (φ x)
          ≤ (Real.exp a * (1 + (lam * K) ^ 2 / 2)) * (a * c) := by
        have := (convex_Icc (φ x) (φ x + a * c)).image_sub_le_mul_sub_of_deriv_le
          (f := Real.sinh) (C := Real.exp a * (1 + (lam * K) ^ 2 / 2))
          Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn (fun t ht => by
            have ht' := interior_subset ht
            rw [Real.deriv_sinh]
            refine le_trans ?_ ch
            rw [Real.cosh_le_cosh, abs_of_nonneg (p0.trans ht'.1), abs_of_nonneg (by linarith)]
            linarith [ht'.2]) (φ x) (left_mem_Icc.mpr (by linarith)) (φ x + a * c)
          (right_mem_Icc.mpr (by linarith)) (by linarith)
        simpa using this
      have val : rPoisson lam u'' (fun x => Real.exp (-1 * u x)) (fun x => Real.exp (1 * u x)) x
          = 2 * (Real.pi ^ 2 * lam ^ 2 / 4 * (a * c) + (Real.sinh (φ x + a * c) - Real.sinh (φ x))) := by
        unfold rPoisson
        rw [← hx, ← ux, Real.sinh_eq (u x)]
        simp only [hu'', pc'', neg_mul, one_mul]
        rw [← hc]; ring
      rw [val, abs_of_nonneg (by positivity), hB]
      nlinarith
    rw [nrm_const_mul, ncos, abs_of_nonneg (by positivity)] at key
    calc _ ≤ (2 * a * B * (1 / √2)) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) key 2
      _ = 2 * a ^ 2 * B ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- **The practical law** (eq. (law)): for every `τ > 0` there is an admissible state with relative
error at least `τ` whose loss is at most `2τ²K²λ³ (1 + o(1))`; the `1 + o(1)` factor is explicit. -/
theorem signal_law {lam K τ : ℝ} (hl : 0 < lam) (hK : 0 < K) (hτ : 0 < τ)
    {φ φ' φ'' : ℝ → ℝ} (sol : IsPB Real.sinh lam K φ φ' φ'') :
    ∃ u u' u'' C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ → ℝ,
      IsH2 u u' u'' ∧ IsH2 C₁ C₁' C₁'' ∧ IsH2 C₂ C₂' C₂'' ∧
      u' 0 = -K ∧ u 1 = 0 ∧ C₁ 1 = 1 ∧ C₂ 1 = 1 ∧ (∀ x, 0 < C₁ x) ∧ (∀ x, 0 < C₂ x) ∧
      (∀ x, flux 1 C₁ C₁' u' x = 0) ∧ (∀ x, flux (-1) C₂ C₂' u' x = 0) ∧
      τ * nrm φ ≤ nrm (fun x => u x - φ x) ∧
      loss3 lam K u u' u'' C₁ C₁' C₁'' C₂ C₂' C₂'' ≤ 2 * τ ^ 2 * K ^ 2 * lam ^ 3 *
        (Real.pi ^ 2 * lam ^ 2 / 4
          + Real.exp (τ * K * (lam * √lam)) * (1 + (lam * K) ^ 2 / 2)) ^ 2 := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr hl
  have hs2 : √lam ^ 2 = lam := Real.sq_sqrt hl.le
  have ha : 0 < τ * K * (lam * √lam) := by positivity
  obtain ⟨u, u', u'', C₁, C₁', C₁'', C₂, C₂', C₂'', h1, h2, h3, -, -, -, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16⟩ := signal_ii hl hK ha sol
  refine ⟨u, u', u'', C₁, C₁', C₁'', C₂, C₂', C₂'', h1, h2, h3, h7, h8, h9, h10, h13, h14, h11, h12, ?_, ?_⟩
  · rw [h15]
    have b := signal_i hl hK sol
    have : nrm φ ≤ K * (lam * √lam) / √2 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      refine b.trans (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, mul_pow, hs2]; ring
    calc τ * nrm φ ≤ τ * (K * (lam * √lam) / √2) := by gcongr
      _ = _ := by ring
  · refine h16.trans (le_of_eq ?_)
    have : 2 * (τ * K * (lam * √lam)) ^ 2 = 2 * τ ^ 2 * K ^ 2 * lam ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, hs2]; ring
    rw [this]

/-- Lower barrier for `φ*`. -/
def lbar (B κ x : ℝ) : ℝ := B * (Real.sinh (κ * (1 - x)) / Real.cosh κ)

lemma rev_deriv (κ x : ℝ) : HasDerivAt (fun x => κ * (1 - x)) (-κ) x := by
  simpa using ((hasDerivAt_id' x).const_sub 1).const_mul κ

/-- **Sharpness in Proposition (signal), (i)**: `‖φ*‖² ≥ ½K²λ³ (1 - 2λ)/(1 + S²/2)^{3/2}`, so equality
holds to leading order for small `S` and `λ`. Here `√(1+S²/2)³ = (1+S²/2)^{3/2}`. -/
theorem signal_sharp {lam K : ℝ} (hl : 0 < lam) (hK : 0 < K) {φ φ' φ'' : ℝ → ℝ}
    (sol : IsPB Real.sinh lam K φ φ' φ'') :
    1 / 2 * K ^ 2 * lam ^ 3 * ((1 - 2 * lam) / √(1 + (lam * K) ^ 2 / 2) ^ 3) ≤ nrm φ ^ 2 := by
  set c := 1 + (lam * K) ^ 2 / 2 with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [sq_nonneg (lam * K)]
  set q := √c with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr hc1
  have hq2 : q ^ 2 = c := Real.sq_sqrt (by linarith)
  set κ := q / lam with hκ
  have hκ0 : 0 < κ := by positivity
  have hκl : lam ^ 2 * κ ^ 2 = c := by rw [hκ, ← hq2]; field_simp
  set B := K / κ with hB
  have hB0 : 0 < B := by positivity
  have cp := Real.cosh_pos κ
  have H : IsH2 (lbar B κ) (fun x => -(B * κ) * (Real.cosh (κ * (1 - x)) / Real.cosh κ))
      (fun x => κ ^ 2 * lbar B κ x) := by
    refine IsH2.of_deriv (fun x => ?_) (fun x => ?_) (by unfold lbar; fun_prop)
    · refine HasDerivAt.congr_deriv (f := lbar B κ)
        ((((rev_deriv κ x).sinh).div_const (Real.cosh κ)).const_mul B) ?_
      ring
    · refine HasDerivAt.congr_deriv
        ((((rev_deriv κ x).cosh).div_const (Real.cosh κ)).const_mul (-(B * κ))) ?_
      unfold lbar; ring
  have up := onesided_sup (lam := lam) (m := c) (H.sub sol.h2) (by linarith)
    (by simp [lbar, sol.right]) (by
      simp only [sol.left, sub_zero, mul_one]
      rw [div_self cp.ne', hB]; field_simp; simp) (by
      filter_upwards [sol.eq, ae_restrict_mem measurableSet_Ioc] with x hx hm _
      obtain ⟨p0, pc1⟩ := cosh_le hl hK sol x (Ioc_subset_Icc_self hm)
      have s : Real.sinh (φ x) ≤ c * φ x := by
        have := (convex_Icc 0 (φ x)).image_sub_le_mul_sub_of_deriv_le
          (f := Real.sinh) (C := c) Real.continuous_sinh.continuousOn
          Real.differentiable_sinh.differentiableOn (fun t ht => by
            have ht' := interior_subset ht
            rw [Real.deriv_sinh]
            refine le_trans ?_ pc1
            rw [Real.cosh_le_cosh, abs_of_nonneg ht'.1, abs_of_nonneg p0]
            exact ht'.2) 0 (left_mem_Icc.mpr p0) (φ x) (right_mem_Icc.mpr p0) p0
        simpa using this
      have h3 : lam ^ 2 * (κ ^ 2 * lbar B κ x - φ'' x) = c * lbar B κ x - Real.sinh (φ x) := by
        rw [mul_sub, hx, ← mul_assoc, hκl]
      rw [h3]
      linarith)
  have nle : nrm (lbar B κ) ≤ nrm φ := by
    refine nrm_mono (L2.of_cont H.cont) (L2.of_cont sol.h2.cont) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := Ioc_subset_Icc_self hx
    have : 0 ≤ lbar B κ x := by
      have : 0 ≤ Real.sinh (κ * (1 - x)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hκ0.le (by linarith [hx'.2]))
      unfold lbar; positivity
    rw [abs_of_nonneg this]
    linarith [up x hx']
  have I : ∫ x in (0:ℝ)..1, (Real.sinh (κ * (1 - x)) / Real.cosh κ) ^ 2
      = (Real.sinh κ * Real.cosh κ / (2 * κ) - 1 / 2) / Real.cosh κ ^ 2 := by
    have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
        (fun x => (-(Real.sinh (κ * (1 - x)) * Real.cosh (κ * (1 - x)) / (2 * κ)) - x / 2)
          / Real.cosh κ ^ 2)
        ((Real.sinh (κ * (1 - x)) / Real.cosh κ) ^ 2) x := by
      intro x _
      refine HasDerivAt.congr_deriv (((((((rev_deriv κ x).sinh).fun_mul
        ((rev_deriv κ x).cosh)).div_const (2 * κ)).fun_neg).fun_sub
        ((hasDerivAt_id' x).div_const 2)).div_const (Real.cosh κ ^ 2)) ?_
      have hs := Real.cosh_sq (κ * (1 - x))
      field_simp
      nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; ring
  have n2 : nrm (lbar B κ) ^ 2 = B ^ 2 * ((Real.sinh κ * Real.cosh κ / (2 * κ) - 1 / 2) / Real.cosh κ ^ 2) := by
    rw [← I, nrm_sq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x _ => by simp only [lbar]; ring)
  -- `(sinh κ cosh κ - κ)/cosh² κ ≥ 1 - 2/κ`
  have e1 : κ ≤ Real.cosh κ := (Real.self_le_sinh_iff.mpr hκ0.le).trans (Real.sinh_lt_cosh κ).le
  have e2 : Real.cosh κ - Real.sinh κ = Real.exp (-κ) := Real.cosh_sub_sinh κ
  have e3 : κ * Real.exp (-κ) ≤ 1 := by
    have := Real.add_one_le_exp κ
    have h1 : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-κ)]
  have c1 := Real.one_le_cosh κ
  have frac : (1 - 2 * lam) / (2 * κ) ≤ (Real.sinh κ * Real.cosh κ / (2 * κ) - 1 / 2) / Real.cosh κ ^ 2 := by
    have hlk : 1 ≤ lam * κ := by rw [hκ]; field_simp; exact hq1
    have r : (Real.sinh κ * Real.cosh κ / (2 * κ) - 1 / 2) / Real.cosh κ ^ 2
        = ((Real.sinh κ * Real.cosh κ - κ) / Real.cosh κ ^ 2) / (2 * κ) := by field_simp
    rw [r]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have s1 : Real.sinh κ = Real.cosh κ - Real.exp (-κ) := by linarith
    rw [s1]
    -- cosh² (1 - 2λ) ≤ cosh² - e^{-κ} cosh - κ
    have t1 : Real.exp (-κ) * Real.cosh κ ≤ lam * Real.cosh κ ^ 2 := by
      have : Real.exp (-κ) ≤ lam := by
        have := mul_le_mul_of_nonneg_right hlk (Real.exp_pos (-κ)).le
        nlinarith
      nlinarith
    have t2 : κ ≤ lam * Real.cosh κ ^ 2 := by
      have a1 : κ ^ 2 ≤ Real.cosh κ ^ 2 := pow_le_pow_left₀ hκ0.le e1 2
      nlinarith [mul_le_mul_of_nonneg_left a1 hl.le, mul_le_mul_of_nonneg_right hlk hκ0.le]
    nlinarith
  calc _ = B ^ 2 * ((1 - 2 * lam) / (2 * κ)) := by rw [hB, hκ]; field_simp
    _ ≤ nrm (lbar B κ) ^ 2 := by rw [n2]; gcongr
    _ ≤ nrm φ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) nle 2

end PNP
