import PnpProofs.OneField

/-! # Theorem (three-field loss) -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- The flux `J = C' + Z C φ'`. -/
def flux (Z : ℝ) (C C' φ' : ℝ → ℝ) (x : ℝ) : ℝ := C' x + Z * C x * φ' x

/-- Its derivative `s = (C' + Z C φ')'`, expanded by the product rule. -/
def fluxD (Z : ℝ) (C C' C'' φ' φ'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  C'' x + Z * (C' x * φ' x + C x * φ'' x)

lemma L2.mul_cont {f g : ℝ → ℝ} (hf : L2 f) (hg : ContinuousOn g (Icc 0 1)) :
    L2 (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_le_mul (c := C) hf (hf.aestronglyMeasurable.mul
    ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x (Ioc_subset_Icc_self hx)) (norm_nonneg _)

section flux
variable {Z : ℝ} {C C' C'' φ φ' φ'' : ℝ → ℝ}

lemma flux_cont (hC : IsH2 C C' C'') (hφ : IsH2 φ φ' φ'') :
    ContinuousOn (flux Z C C' φ') (Icc 0 1) :=
  hC.cont'.add ((continuousOn_const.mul hC.cont).mul hφ.cont')

lemma fluxD_L2 (hC : IsH2 C C' C'') (hφ : IsH2 φ φ' φ'') : L2 (fluxD Z C C' C'' φ' φ'') := by
  have a : L2 (fun x => C' x * φ' x) := L2.of_cont (hC.cont'.mul hφ.cont')
  have b : L2 (fun x => φ'' x * C x) := hφ.sq.mul_cont hC.cont
  have := hC.sq.add ((a.add b).const_mul Z)
  refine this.ae_eq (ae_of_all _ (fun x => ?_))
  simp only [fluxD, Pi.add_apply]; ring

/-- `s` is the (weak) derivative of the flux. -/
lemma flux_primitive (hC : IsH2 C C' C'') (hφ : IsH2 φ φ' φ'') : ∀ x ∈ Icc (0:ℝ) 1,
    flux Z C C' φ' x = flux Z C C' φ' 0 + ∫ t in (0:ℝ)..x, fluxD Z C C' C'' φ' φ'' t := by
  intro x hx
  have h1 := primitive_mul (cont_ii hC.cont') hφ.sq.ii hC.d1 hφ.d2 x hx
  have h2 := hC.d2 x hx
  have i1 : IntervalIntegrable (fun t => C' t * φ' t + C t * φ'' t) volume 0 1 := by
    have a : L2 (fun x => C' x * φ' x) := L2.of_cont (hC.cont'.mul hφ.cont')
    have b : L2 (fun x => φ'' x * C x) := hφ.sq.mul_cont hC.cont
    exact a.ii.add (by simpa only [mul_comm] using b.ii)
  unfold flux fluxD
  rw [intervalIntegral.integral_add (IsH2.ii_sub hC.sq.ii hx) ((IsH2.ii_sub i1 hx).const_mul Z),
    intervalIntegral.integral_const_mul]
  linear_combination h2 + Z * h1

/-- `|J(y)| ≤ |J(0)| + √y ‖s‖`. -/
lemma flux_le (hC : IsH2 C C' C'') (hφ : IsH2 φ φ' φ'') {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |flux Z C C' φ' y| ≤ |flux Z C C' φ' 0| + √y * nrm (fluxD Z C C' C'' φ' φ'') := by
  have L := fluxD_L2 (Z := Z) hC hφ
  set s := fluxD Z C C' C'' φ' φ''
  rw [flux_primitive hC hφ y hy]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  -- restrict to `(0,y)` with an indicator
  set g : ℝ → ℝ := (Iic y).indicator (fun _ => 1) with hg
  have Lg : L2 g := (memLp_const (1:ℝ)).indicator measurableSet_Iic.nullMeasurableSet
  have La : L2 (fun t => |s t|) := MemLp.abs L
  have e1 : ∫ t in (0:ℝ)..y, |s t| = ∫ t in (0:ℝ)..1, |s t| * g t := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (IsH2.ii_sub (L2.ii_mul La Lg) hy)
      ((L2.ii_mul La Lg).mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hy.1))
    rw [← ha]
    have z : ∫ t in y..1, |s t| * g t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
      · simp
      · refine ae_of_all _ (fun t ht => ?_)
        rw [uIoc_of_le hy.2] at ht
        simp [hg, not_le.mpr ht.1]
    rw [z, add_zero]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hy.1] at ht
    simp [hg, ht.2]
  have e2 : nrm g = √y := by
    unfold nrm
    congr 1
    have i : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := Lg.ii_sq
    rw [← intervalIntegral.integral_add_adjacent_intervals (IsH2.ii_sub i hy)
      (i.mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hy.1))]
    have z : ∫ t in y..1, g t ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
      · simp
      · refine ae_of_all _ (fun t ht => ?_)
        rw [uIoc_of_le hy.2] at ht
        simp [hg, not_le.mpr ht.1]
    have o : ∫ t in (0:ℝ)..y, g t ^ 2 = ∫ t in (0:ℝ)..y, (1:ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le hy.1] at ht
      simp [hg, ht.2]
    rw [z, o]; simp
  calc |∫ t in (0:ℝ)..y, s t| ≤ ∫ t in (0:ℝ)..y, |s t| :=
        intervalIntegral.abs_integral_le_integral_abs hy.1
    _ = ∫ t in (0:ℝ)..1, |s t| * g t := e1
    _ ≤ nrm (fun t => |s t|) * nrm g := cs La Lg
    _ = √y * nrm s := by rw [nrm_abs, e2, mul_comm]

end flux

lemma abs_one_sub_exp (u : ℝ) : |1 - Real.exp u| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with h | h
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp h
    have h2 := Real.add_one_le_exp (-u)
    have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_nonneg h, abs_of_nonpos (by linarith)]
    nlinarith [Real.exp_pos u]
  · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr h
    have h2 := Real.add_one_le_exp u
    have h3 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos h, abs_of_nonneg (by linarith)]
    nlinarith

lemma integral_sqrt_unit : ∫ y in (0:ℝ)..1, √y = 2 / 3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- `Λ = exp(max φ - min φ)` over `[0,1]`. -/
def Lam (φ : ℝ → ℝ) : ℝ := Real.exp (sSup (φ '' Icc 0 1) - sInf (φ '' Icc 0 1))

lemma exp_diff_le {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) {Z x y : ℝ} (hZ : Z = 1 ∨ Z = -1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : Real.exp (Z * (φ y - φ x)) ≤ Lam φ := by
  have hK := isCompact_Icc.image_of_continuousOn hc
  have a1 := le_csSup hK.bddAbove (mem_image_of_mem φ hx)
  have a2 := le_csSup hK.bddAbove (mem_image_of_mem φ hy)
  have b1 := csInf_le hK.bddBelow (mem_image_of_mem φ hx)
  have b2 := csInf_le hK.bddBelow (mem_image_of_mem φ hy)
  refine Real.exp_le_exp.mpr ?_
  rcases hZ with rfl | rfl <;> linarith

/-- Bound of `E = C - e^{-Zφ}`. -/
lemma conc_err {Z : ℝ} {C C' C'' φ φ' φ'' : ℝ → ℝ} (hZ : Z = 1 ∨ Z = -1)
    (hC : IsH2 C C' C'') (hφ : IsH2 φ φ' φ'') {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |C x - Real.exp (-Z * φ x)| ≤ Lam φ * (|C 1 - 1| + |φ 1| * Real.exp |φ 1|
      + |flux Z C C' φ' 0| + 2 / 3 * nrm (fluxD Z C C' C'' φ' φ'')) := by
  have cexp : ContinuousOn (fun y => Real.exp (Z * φ y)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ.cont)
  have cJ := flux_cont (Z := Z) hC hφ
  have ftc : ∫ y in x..1, flux Z C C' φ' y * Real.exp (Z * φ y)
      = C 1 * Real.exp (Z * φ 1) - C x * Real.exp (Z * φ x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      ((hC.cont.mul cexp).mono (Icc_subset_Icc_left hx.1)) (fun y hy => ?_)
      (((cJ.mul cexp).mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)).intervalIntegrable)
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hy.1, hy.2⟩
    convert (hC.hasDeriv hy').mul (((hφ.hasDeriv hy').const_mul Z).exp) using 1
    unfold flux; ring
  have ex : Real.exp (Z * φ x) * Real.exp (-Z * φ x) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e1 : Real.exp (Z * φ 1) * Real.exp (-Z * φ 1) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have split : ∀ y, Real.exp (Z * (φ y - φ x)) = Real.exp (Z * φ y) * Real.exp (-Z * φ x) := by
    intro y; rw [← Real.exp_add]; ring_nf
  have rep : C x - Real.exp (-Z * φ x) =
      Real.exp (Z * (φ 1 - φ x)) * ((C 1 - 1) + (1 - Real.exp (-Z * φ 1)))
        - ∫ y in x..1, flux Z C C' φ' y * Real.exp (Z * (φ y - φ x)) := by
    have : ∫ y in x..1, flux Z C C' φ' y * Real.exp (Z * (φ y - φ x))
        = (∫ y in x..1, flux Z C C' φ' y * Real.exp (Z * φ y)) * Real.exp (-Z * φ x) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr (fun y _ => by simp only [split]; ring)
    rw [this, ftc, split]
    linear_combination (-(C x)) * ex + Real.exp (-Z * φ x) * e1
  have hΛ : 0 ≤ Lam φ := (Real.exp_pos _).le
  set N := nrm (fluxD Z C C' C'' φ' φ'') with hN
  have hN0 : 0 ≤ N := nrm_nonneg _
  set j := |flux Z C C' φ' 0| with hj
  have hj0 : 0 ≤ j := abs_nonneg _
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hZa : |(-Z * φ 1)| = |φ 1| := by rcases hZ with rfl | rfl <;> simp
  have t1 : |Real.exp (Z * (φ 1 - φ x)) * ((C 1 - 1) + (1 - Real.exp (-Z * φ 1)))|
      ≤ Lam φ * (|C 1 - 1| + |φ 1| * Real.exp |φ 1|) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (exp_diff_le hφ.cont hZ hx one) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hΛ
    have := abs_one_sub_exp (-Z * φ 1)
    rw [hZa] at this
    linarith
  have isq : ∀ a b : ℝ, IntervalIntegrable (fun y => Lam φ * (j + √y * N)) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have t2 : |∫ y in x..1, flux Z C C' φ' y * Real.exp (Z * (φ y - φ x))|
      ≤ Lam φ * (j + 2 / 3 * N) := by
    calc _ ≤ ∫ y in x..1, Lam φ * (j + √y * N) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ)
            (f := fun y => flux Z C C' φ' y * Real.exp (Z * (φ y - φ x)))
            (g := fun y => Lam φ * (j + √y * N)) hx.2 (ae_of_all _ (fun y hy => ?_)) (isq _ _)
          have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul (exp_diff_le hφ.cont hZ hx hy') (flux_le hC hφ hy') (abs_nonneg _) hΛ
      _ ≤ ∫ y in (0:ℝ)..1, Lam φ * (j + √y * N) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (isq 0 x) (isq x 1)]
          have : 0 ≤ ∫ y in (0:ℝ)..x, Lam φ * (j + √y * N) :=
            intervalIntegral.integral_nonneg hx.1 (fun y _ => by positivity)
          linarith
      _ = Lam φ * (j + 2 / 3 * N) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_mul_const, integral_sqrt_unit]
          simp
  rw [rep]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

/-- Residual of the Poisson equation, `r_φ = -2λ²φ'' - (C₁ - C₂)`. -/
def rPoisson (lam : ℝ) (φ'' C₁ C₂ : ℝ → ℝ) (x : ℝ) : ℝ := -2 * lam ^ 2 * φ'' x - (C₁ x - C₂ x)

/-- The three-field loss `𝓛` (valences `Z₁ = 1`, `Z₂ = -1`). -/
def loss3 (lam K : ℝ) (φ φ' φ'' C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ → ℝ) : ℝ :=
  nrm (rPoisson lam φ'' C₁ C₂) ^ 2 + nrm (fluxD 1 C₁ C₁' C₁'' φ' φ'') ^ 2
    + nrm (fluxD (-1) C₂ C₂' C₂'' φ' φ'') ^ 2 + (φ' 0 + K) ^ 2 + φ 1 ^ 2
    + ((flux 1 C₁ C₁' φ' 0 ^ 2 + (C₁ 1 - 1) ^ 2) + (flux (-1) C₂ C₂' φ' 0 ^ 2 + (C₂ 1 - 1) ^ 2))

/-- `C_Λ²`. -/
def CLamSq (lam Λ p₁ : ℝ) : ℝ :=
  1 / 4 + 11 / 9 * Λ ^ 2 + (Λ * Real.exp |p₁| + lam ^ (1 / 2 : ℝ)) ^ 2 + 1 / 2 * lam ^ 3

/-- **Theorem (three fields)**: `‖φ - φ*‖ ≤ C_Λ √𝓛` for arbitrary `φ, C₁, C₂ ∈ H²(0,1)`. -/
theorem three_field {lam K : ℝ} (hl : 0 < lam)
    {φ φ' φ'' C₁ C₁' C₁'' C₂ C₂' C₂'' ψ ψ' ψ'' : ℝ → ℝ}
    (hφ : IsH2 φ φ' φ'') (h1 : IsH2 C₁ C₁' C₁'') (h2 : IsH2 C₂ C₂' C₂'')
    (sol : IsPB Real.sinh lam K ψ ψ' ψ'') :
    nrm (fun x => φ x - ψ x) ≤ √(CLamSq lam (Lam φ) (φ 1))
      * √(loss3 lam K φ φ' φ'' C₁ C₁' C₁'' C₂ C₂' C₂'') := by
  have S : Setup Real.sinh Real.cosh univ 1 lam K φ φ' φ'' ψ ψ' ψ'' :=
    { lam_pos := hl, m_pos := one_pos, ival := ordConnected_univ, deriv := Real.hasDerivAt_sinh,
      cont := Real.continuous_cosh, lower := fun t _ => Real.one_le_cosh t, hv := hφ, sol := sol,
      vI := fun _ _ => mem_univ _, φI := fun _ _ => mem_univ _ }
  have B := S.thm1_i
  simp only [div_one, Real.one_rpow, mul_one] at B
  set Λ := Lam φ
  have hΛ : 0 ≤ Λ := (Real.exp_pos _).le
  set p := |φ 1| with hp
  set P := Real.exp p
  set N1 := nrm (fluxD 1 C₁ C₁' C₁'' φ' φ'') with hN1
  set N2 := nrm (fluxD (-1) C₂ C₂' C₂'' φ' φ'') with hN2
  set Nr := nrm (rPoisson lam φ'' C₁ C₂) with hNr
  set j1 := |flux 1 C₁ C₁' φ' 0| with hj1
  set j2 := |flux (-1) C₂ C₂' φ' 0| with hj2
  set c1 := |C₁ 1 - 1| with hc1
  set c2 := |C₂ 1 - 1| with hc2
  set b0 := |φ' 0 + K| with hb0
  set T := Λ / 2 * ((c1 + p * P + j1 + 2 / 3 * N1) + (c2 + p * P + j2 + 2 / 3 * N2)) with hT
  have Lr : L2 (rPoisson lam φ'' C₁ C₂) :=
    (hφ.sq.const_mul (-2 * lam ^ 2)).sub (L2.of_cont (h1.cont.sub h2.cont))
  have hT0 : 0 ≤ T := by
    have := nrm_nonneg (fluxD 1 C₁ C₁' C₁'' φ' φ'')
    have := nrm_nonneg (fluxD (-1) C₂ C₂' C₂'' φ' φ'')
    have : 0 ≤ P := (Real.exp_pos _).le
    rw [hT]; positivity
  have R : nrm (res Real.sinh lam φ φ'') ≤ 1 / 2 * Nr + T := by
    calc nrm (res Real.sinh lam φ φ'')
        ≤ nrm (fun x => 1 / 2 * |rPoisson lam φ'' C₁ C₂ x| + T) := by
          refine nrm_mono (SetupC.resL2 S) ((Lr.abs.const_mul (1/2)).add (L2.of_cont continuousOn_const)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx' := Ioc_subset_Icc_self hx
          have a1 := conc_err (Or.inl rfl) h1 hφ hx'
          have a2 := conc_err (Or.inr rfl) h2 hφ hx'
          have id1 : res Real.sinh lam φ φ'' x = -(1 / 2) * rPoisson lam φ'' C₁ C₂ x
              - 1 / 2 * (C₁ x - Real.exp (-1 * φ x)) + 1 / 2 * (C₂ x - Real.exp (- -1 * φ x)) := by
            unfold res rPoisson
            rw [Real.sinh_eq]
            simp only [neg_neg, one_mul, neg_mul]
            ring
          rw [id1, hT]
          have k0 := abs_le.mp (le_refl |rPoisson lam φ'' C₁ C₂ x|)
          have k1 := abs_le.mp a1
          have k2 := abs_le.mp a2
          rw [abs_le]
          constructor <;> nlinarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
      _ ≤ nrm (fun x => 1 / 2 * |rPoisson lam φ'' C₁ C₂ x|) + nrm (fun _ => T) :=
          nrm_add_le (Lr.abs.const_mul (1/2)) (L2.of_cont continuousOn_const)
      _ = 1 / 2 * Nr + T := by
          rw [nrm_const_mul, nrm_abs, nrm_const, abs_of_nonneg hT0, abs_of_pos (by norm_num)]
  -- Cauchy–Schwarz over the nine terms
  set q := lam ^ (1 / 2 : ℝ) with hq
  set t := lam ^ (3 / 2 : ℝ) / √2 with ht
  have ht2 : t ^ 2 = 1 / 2 * lam ^ 3 := by
    rw [ht, div_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
    ring
  let a : Fin 9 → ℝ := ![1/2, t, Λ * P + q, Λ/2, Λ/2, Λ/2, Λ/2, Λ/3, Λ/3]
  let b : Fin 9 → ℝ := ![Nr, b0, p, j1, j2, c1, c2, N1, N2]
  have CS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have sab : ∑ i, a i * b i = 1 / 2 * Nr + T + t * b0 + q * p := by
    simp only [a, b, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [hT]; ring
  have saa : ∑ i, a i ^ 2 = CLamSq lam Λ (φ 1) := by
    simp only [a, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    unfold CLamSq
    rw [ht2]; ring
  have sbb : ∑ i, b i ^ 2 = loss3 lam K φ φ' φ'' C₁ C₁' C₁'' C₂ C₂' C₂'' := by
    simp only [b, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    unfold loss3
    simp only [hj1, hj2, hc1, hc2, hb0, hp, sq_abs]
    ring
  rw [sab, saa, sbb] at CS
  have tot : nrm (fun x => φ x - ψ x) ≤ 1 / 2 * Nr + T + t * b0 + q * p := by
    refine B.trans ?_
    have : lam ^ (3 / 2 : ℝ) * b0 / √2 = t * b0 := by rw [ht]; ring
    rw [this]; linarith
  have hsaa : 0 ≤ CLamSq lam Λ (φ 1) := by rw [← saa]; positivity
  rw [← Real.sqrt_mul hsaa]
  exact tot.trans (Real.le_sqrt_of_sq_le CS)

end PNP
