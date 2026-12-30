import PnpProofs.Basic

/-! # `C¹` replacements of the positive part and of the sign function -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Glue `0` on the left to `F` on the right when `F 0 = F' 0 = 0`. -/
lemma hasDerivAt_glue {F F' : ℝ → ℝ} (hF : ∀ t, 0 ≤ t → HasDerivAt F (F' t) t)
    (h0' : F' 0 = 0) (t : ℝ) :
    HasDerivAt (fun s => F (max s 0)) (F' (max t 0)) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le, h0']
    refine (hasDerivAt_const t (F 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
  · subst h
    rw [max_self, h0']
    have hl : HasDerivWithinAt (fun s => F (max s 0)) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0:ℝ) (Iic 0) (F 0)).congr ?_ (by simp)
      intro y hy
      rw [max_eq_right hy]
    have hr : HasDerivWithinAt (fun s => F (max s 0)) 0 (Ici 0) 0 := by
      have := (hF 0 le_rfl).hasDerivWithinAt (s := Ici 0)
      rw [h0'] at this
      refine this.congr ?_ (by simp)
      intro y hy
      rw [max_eq_left hy]
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [max_eq_left h.le]
    refine (hF t h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- `C¹` approximation of the positive part. -/
def pp (ε t : ℝ) : ℝ := max t 0 ^ 2 / (max t 0 + ε)
/-- Its derivative. -/
def pp' (ε t : ℝ) : ℝ := (max t 0 ^ 2 + 2 * max t 0 * ε) / (max t 0 + ε) ^ 2

section pp
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma pp_den (t : ℝ) : 0 < max t 0 + ε := by positivity

lemma pp_deriv (t : ℝ) : HasDerivAt (pp ε) (pp' ε t) t := by
  refine hasDerivAt_glue (F := fun s => s ^ 2 / (s + ε))
    (F' := fun s => (s ^ 2 + 2 * s * ε) / (s + ε) ^ 2) ?_ (by simp) t
  intro s hs
  have hne : s + ε ≠ 0 := by positivity
  have := (hasDerivAt_pow 2 s).fun_div ((hasDerivAt_id' s).add_const ε) hne
  convert this using 1
  push_cast; congr 1; ring

lemma pp'_cont : Continuous (pp' ε) := by
  have a : Continuous (fun t : ℝ => max t 0 ^ 2 + 2 * max t 0 * ε) := by fun_prop
  have b : Continuous (fun t : ℝ => (max t 0 + ε) ^ 2) := by fun_prop
  exact a.div b (fun t => (pow_pos (pp_den hε t) 2).ne')

lemma pp_cont : Continuous (pp ε) :=
  continuous_iff_continuousAt.mpr (fun x => (pp_deriv hε x).continuousAt)

lemma pp_nonneg (t : ℝ) : 0 ≤ pp ε t := div_nonneg (sq_nonneg _) (pp_den hε t).le

lemma pp'_nonneg (t : ℝ) : 0 ≤ pp' ε t := by
  have := le_max_right t 0
  unfold pp'; positivity

omit hε in
lemma pp_of_nonpos {t : ℝ} (h : t ≤ 0) : pp ε t = 0 := by simp [pp, max_eq_right h]

lemma pp_le {t : ℝ} (h : 0 ≤ t) : pp ε t ≤ t := by
  unfold pp; rw [max_eq_left h, div_le_iff₀ (by positivity)]; nlinarith

lemma le_pp (t : ℝ) : t ≤ pp ε t + ε := by
  rcases le_total t 0 with h | h
  · rw [pp_of_nonpos h]; linarith
  · unfold pp
    rw [max_eq_left h, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]; nlinarith

lemma pp_sq_le (t : ℝ) : pp ε t ^ 2 ≤ t * pp ε t := by
  rcases le_total t 0 with h | h
  · simp [pp_of_nonpos h]
  · have := pp_le hε h
    nlinarith [pp_nonneg hε t]
end pp

/-- One-sided `L²` estimate: if `λ² g'' ≥ m g - ρ` where `g > 0`, `g(1) ≤ 0`, `g'(0) ≥ 0`. -/
lemma onesided {g g' g'' ρ : ℝ → ℝ} (h : IsH2 g g' g'') {lam m ε : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    (hρ : L2 ρ) (h1 : g 1 ≤ 0) (h0 : 0 ≤ g' 0)
    (hpos : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 < g x →
      m * g x - ρ x ≤ lam ^ 2 * g'' x) :
    m * ∫ x in (0:ℝ)..1, pp ε (g x) ^ 2 ≤ ∫ x in (0:ℝ)..1, ρ x * pp ε (g x) := by
  have cψ : ContinuousOn (fun x => pp ε (g x)) (Icc 0 1) := (pp_cont hε).comp_continuousOn h.cont
  have Lψ := L2.of_cont cψ
  have en := h.energy (pp_deriv hε) (pp'_cont hε) (P := fun _ => 1) (P' := fun _ => 0)
    (fun t => hasDerivAt_const t 1) continuous_const
  simp only [mul_one, mul_zero, add_zero, pp_of_nonpos h1, zero_sub] at en
  have hI : 0 ≤ ∫ x in (0:ℝ)..1, g' x * (pp' ε (g x) * g' x) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by
      have := mul_nonneg (pp'_nonneg hε (g x)) (mul_self_nonneg (g' x))
      nlinarith)
  have hle : ∫ x in (0:ℝ)..1, g'' x * pp ε (g x) ≤ 0 := by
    rw [en]; nlinarith [mul_nonneg h0 (pp_nonneg hε (g 0))]
  have hmono : ∫ x in (0:ℝ)..1, (m * pp ε (g x) ^ 2 - ρ x * pp ε (g x)) ≤
      ∫ x in (0:ℝ)..1, lam ^ 2 * (g'' x * pp ε (g x)) := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) ((Lψ.ii_sq.const_mul m).sub (hρ.ii_mul Lψ))
      ((h.sq.ii_mul Lψ).const_mul _) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hpos] with x hx
    rcases le_or_gt (g x) 0 with hg | hg
    · simp [pp_of_nonpos hg]
    · have a := mul_le_mul_of_nonneg_right (hx hg) (pp_nonneg hε (g x))
      have b := mul_le_mul_of_nonneg_left (pp_sq_le hε (g x)) hm
      show m * pp ε (g x) ^ 2 - ρ x * pp ε (g x) ≤ lam ^ 2 * (g'' x * pp ε (g x))
      nlinarith
  rw [intervalIntegral.integral_sub (Lψ.ii_sq.const_mul m) (hρ.ii_mul Lψ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  nlinarith [sq_nonneg lam, mul_nonneg (sq_nonneg lam) (neg_nonneg.mpr hle)]

end PNP
