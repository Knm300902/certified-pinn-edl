import Mathlib

/-!
# Basic objects on the unit interval

* `nrm f` is the `L²(0,1)` norm.
* `IsH2 u u' u''` says that `u ∈ H²(0,1)` with first derivative `u'` (continuous representative)
  and second (weak) derivative `u'' ∈ L²(0,1)`: `u` and `u'` are the primitives of `u'` and `u''`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- The `L²(0,1)` norm. -/
def nrm (f : ℝ → ℝ) : ℝ := √(∫ x in (0:ℝ)..1, f x ^ 2)

/-- `f` is square integrable on `(0,1)`. -/
abbrev L2 (f : ℝ → ℝ) : Prop := MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1))

/-- `u ∈ H²(0,1)`, with derivatives `u'` and `u''`. -/
structure IsH2 (u u' u'' : ℝ → ℝ) : Prop where
  sq : L2 u''
  d1 : ∀ x ∈ Icc (0:ℝ) 1, u x = u 0 + ∫ t in (0:ℝ)..x, u' t
  d2 : ∀ x ∈ Icc (0:ℝ) 1, u' x = u' 0 + ∫ t in (0:ℝ)..x, u'' t

lemma nrm_nonneg (f : ℝ → ℝ) : 0 ≤ nrm f := Real.sqrt_nonneg _

lemma nrm_sq (f : ℝ → ℝ) : nrm f ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))

lemma L2.ii {f : ℝ → ℝ} (h : L2 f) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact h.integrable (by norm_num)

lemma L2.ii_mul {f g : ℝ → ℝ} (h : L2 f) (k : L2 g) :
    IntervalIntegrable (fun x => f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact h.integrable_mul k

lemma L2.ii_sq {f : ℝ → ℝ} (h : L2 f) : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := by
  simpa [pow_two] using h.ii_mul h

lemma L2.of_cont {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) : L2 f := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

lemma cont_ii {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (by norm_num)])

/-- Cauchy–Schwarz on `(0,1)`. -/
lemma cs {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    ∫ x in (0:ℝ)..1, f x * g x ≤ nrm f * nrm g := by
  set a := ∫ x in (0:ℝ)..1, f x ^ 2
  set b := ∫ x in (0:ℝ)..1, g x ^ 2
  set c := ∫ x in (0:ℝ)..1, f x * g x
  have key : ∀ t : ℝ, 0 ≤ a * (t * t) + (2 * c) * t + b := by
    intro t
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    have : ∫ x in (0:ℝ)..1, (t * f x + g x) ^ 2 = a * (t * t) + (2 * c) * t + b := by
      have e : ∀ x, (t * f x + g x) ^ 2 = (t * t) * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := by
        intro x; ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (((hf.ii_sq).const_mul _).add ((hf.ii_mul hg).const_mul _)) hg.ii_sq,
        intervalIntegral.integral_add ((hf.ii_sq).const_mul _) ((hf.ii_mul hg).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have : c ^ 2 ≤ a * b := by nlinarith
  calc c ≤ |c| := le_abs_self _
    _ = √(c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
    _ ≤ √(a * b) := Real.sqrt_le_sqrt this
    _ = nrm f * nrm g := Real.sqrt_mul (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)) _

lemma nrm_mono {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g)
    (h : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), |f x| ≤ g x) : nrm f ≤ nrm g := by
  refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_ae_restrict (by norm_num) hf.ii_sq hg.ii_sq ?_)
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [h] with x hx
  exact sq_le_sq' (by linarith [neg_abs_le (f x)]) ((le_abs_self _).trans hx)

lemma nrm_add_le {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    nrm (fun x => f x + g x) ≤ nrm f + nrm g := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (nrm_nonneg _) (nrm_nonneg _), ?_⟩
  have e : ∀ x, (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by intro x; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hf.ii_sq).add ((hf.ii_mul hg).const_mul _)) hg.ii_sq,
    intervalIntegral.integral_add hf.ii_sq ((hf.ii_mul hg).const_mul _), intervalIntegral.integral_const_mul,
    ← nrm_sq, ← nrm_sq]
  nlinarith [cs hf hg]

lemma nrm_const_mul (c : ℝ) (f : ℝ → ℝ) : nrm (fun x => c * f x) = |c| * nrm f := by
  unfold nrm
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma nrm_const (c : ℝ) : nrm (fun _ => c) = |c| := by
  simp [nrm, Real.sqrt_sq_eq_abs]

lemma nrm_abs (f : ℝ → ℝ) : nrm (fun x => |f x|) = nrm f := by simp [nrm]

/-- A primitive of an integrable function is absolutely continuous, with the expected derivative. -/
lemma ac_of_primitive {f g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, g t) :
    AbsolutelyContinuousOnInterval f 0 1 ∧
      ∀ᵐ x, x ∈ uIoc (0:ℝ) 1 → deriv f x = g x := by
  have hac := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 1 :=
    (contDiff_const.contDiffOn (n := 1)).absolutelyContinuousOnInterval
  have h1 := hconst.add hac
  constructor
  · refine h1.congr ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simpa using (h x hx).symm
  · have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hg.ae_hasDerivAt_integral, hne] with x hx hx1 hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    have hI : x ∈ Ioo (0:ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    have hd := hx (by rw [uIcc_of_le (by norm_num)]; exact Ioo_subset_Icc_self hI) 0 (by simp)
    have hd' := hd.const_add (f 0)
    refine (hd'.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds hI.1 hI.2] with y hy
    exact h y hy

/-- Integration by parts for primitives of integrable functions. -/
lemma ibp_primitive {f f' g g' : ℝ → ℝ} (hf' : IntervalIntegrable f' volume 0 1)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ t in (0:ℝ)..x, g' t) :
    ∫ x in (0:ℝ)..1, f' x * g x = f 1 * g 1 - f 0 * g 0 - ∫ x in (0:ℝ)..1, f x * g' x := by
  obtain ⟨a1, b1⟩ := ac_of_primitive hf' hf
  obtain ⟨a2, b2⟩ := ac_of_primitive hg' hg
  have h := a1.integral_mul_deriv_eq_deriv_mul a2
  have e1 : ∫ x in (0:ℝ)..1, f x * deriv g x = ∫ x in (0:ℝ)..1, f x * g' x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [b2] with x hx hm
    rw [hx hm]
  have e2 : ∫ x in (0:ℝ)..1, deriv f x * g x = ∫ x in (0:ℝ)..1, f' x * g x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [b1] with x hx hm
    rw [hx hm]
  rw [e1, e2] at h
  linarith

namespace IsH2
variable {u u' u'' v v' v'' : ℝ → ℝ}

lemma cont' (h : IsH2 u u' u'') : ContinuousOn u' (Icc 0 1) := by
  have := (ac_of_primitive h.sq.ii h.d2).1.continuousOn
  rwa [uIcc_of_le (by norm_num)] at this

lemma cont (h : IsH2 u u' u'') : ContinuousOn u (Icc 0 1) := by
  have := (ac_of_primitive (cont_ii h.cont') h.d1).1.continuousOn
  rwa [uIcc_of_le (by norm_num)] at this

lemma hasDeriv (h : IsH2 u u' u'') {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt u (u' x) x := by
  have hc := h.cont'
  have hd : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, u' t) (u' x) x := by
    refine integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))
    · exact (hc.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin
        (hc.mono Ioo_subset_Icc_self) measurableSet_Ioo x |>.filter_mono
        (by rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hx.1 hx.2)])
  refine (hd.const_add (u 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact h.d1 y hy

lemma neg (h : IsH2 u u' u'') : IsH2 (fun x => -u x) (fun x => -u' x) (fun x => -u'' x) where
  sq := h.sq.neg
  d1 x hx := by rw [h.d1 x hx, intervalIntegral.integral_neg]; ring
  d2 x hx := by rw [h.d2 x hx, intervalIntegral.integral_neg]; ring

lemma ii_sub {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable f volume 0 x :=
  h.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hx.2)

lemma add (h : IsH2 u u' u'') (k : IsH2 v v' v'') :
    IsH2 (fun x => u x + v x) (fun x => u' x + v' x) (fun x => u'' x + v'' x) where
  sq := h.sq.add k.sq
  d1 x hx := by
    rw [h.d1 x hx, k.d1 x hx, intervalIntegral.integral_add (ii_sub (cont_ii h.cont') hx)
      (ii_sub (cont_ii k.cont') hx)]; ring
  d2 x hx := by
    rw [h.d2 x hx, k.d2 x hx, intervalIntegral.integral_add (ii_sub h.sq.ii hx)
      (ii_sub k.sq.ii hx)]; ring

lemma sub (h : IsH2 u u' u'') (k : IsH2 v v' v'') :
    IsH2 (fun x => u x - v x) (fun x => u' x - v' x) (fun x => u'' x - v'' x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

/-- Classical `C²` functions belong to `H²`. -/
lemma of_deriv (h1 : ∀ x, HasDerivAt u (u' x) x) (h2 : ∀ x, HasDerivAt u' (u'' x) x)
    (hc : Continuous u'') : IsH2 u u' u'' where
  sq := L2.of_cont hc.continuousOn
  d1 x _ := by
    have hc1 : Continuous u' := continuous_iff_continuousAt.mpr (fun x => (h2 x).continuousAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h1 y)
      (hc1.intervalIntegrable _ _)]; ring
  d2 x _ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h2 y)
      (hc.intervalIntegrable _ _)]; ring

/-- Testing `u''` with `ψ(u) P`, where `ψ` and `P` are `C¹`. -/
lemma energy (h : IsH2 u u' u'') {ψ ψ' P P' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hψc : Continuous ψ') (hP : ∀ t, HasDerivAt P (P' t) t) (hPc : Continuous P') :
    ∫ x in (0:ℝ)..1, u'' x * (ψ (u x) * P x) =
      u' 1 * (ψ (u 1) * P 1) - u' 0 * (ψ (u 0) * P 0)
        - ∫ x in (0:ℝ)..1, u' x * (ψ' (u x) * u' x * P x + ψ (u x) * P' x) := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hψ x).continuousAt)
  have cP : Continuous P := continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)
  have hc : ContinuousOn (fun x => ψ' (u x) * u' x * P x + ψ (u x) * P' x) (Icc 0 1) :=
    (((hψc.comp_continuousOn h.cont).mul h.cont').mul cP.continuousOn).add
      ((cψ.comp_continuousOn h.cont).mul hPc.continuousOn)
  refine ibp_primitive h.sq.ii (cont_ii hc) h.d2 ?_
  intro x hx
  have hsub : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x)
    (f := fun x => ψ (u x) * P x) (f' := fun x => ψ' (u x) * u' x * P x + ψ (u x) * P' x) hx.1
    (((cψ.comp_continuousOn h.cont).mul cP.continuousOn).mono hsub)
    (fun y hy => (((hψ (u y)).comp y (h.hasDeriv ⟨hy.1, hy.2.trans_le hx.2⟩)).mul (hP y)))
    (ii_sub (cont_ii hc) hx)
  rw [this]; ring

/-- Integration by parts of `u''` against a classical `C¹` function. -/
lemma ibp (h : IsH2 u u' u'') {G G' : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1))
    (hG' : ContinuousOn G' (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt G (G' x) x) :
    ∫ x in (0:ℝ)..1, u'' x * G x = u' 1 * G 1 - u' 0 * G 0 - ∫ x in (0:ℝ)..1, u' x * G' x := by
  refine ibp_primitive h.sq.ii (cont_ii hG') h.d2 ?_
  intro x hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hG.mono (Icc_subset_Icc_right hx.2)) (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
    (ii_sub (cont_ii hG') hx)]
  ring

end IsH2

/-- Product rule for primitives of integrable functions. -/
lemma primitive_mul {f f' g g' : ℝ → ℝ} (hf' : IntervalIntegrable f' volume 0 1)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ t in (0:ℝ)..x, g' t) :
    ∀ x ∈ Icc (0:ℝ) 1, f x * g x = f 0 * g 0 + ∫ t in (0:ℝ)..x, (f' t * g t + f t * g' t) := by
  obtain ⟨a1, b1⟩ := ac_of_primitive hf' hf
  obtain ⟨a2, b2⟩ := ac_of_primitive hg' hg
  intro x hx
  have hs : uIcc (0:ℝ) x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hx.2
  have h := (a1.mono hs).integral_deriv_mul_eq_sub (a2.mono hs)
  have e : ∫ t in (0:ℝ)..x, (deriv f t * g t + f t * deriv g t)
      = ∫ t in (0:ℝ)..x, (f' t * g t + f t * g' t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [b1, b2] with t h1 h2 hm
    have hm' : t ∈ uIoc (0:ℝ) 1 := by
      rw [uIoc_of_le hx.1] at hm
      rw [uIoc_of_le (by norm_num)]
      exact ⟨hm.1, hm.2.trans hx.2⟩
    rw [h1 hm', h2 hm']
  rw [← e, h]; ring

end PNP
