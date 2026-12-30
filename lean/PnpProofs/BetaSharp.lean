import PnpProofs.StokesGrad

/-! # The constant `β` of eq. (beta) cannot be improved

For the pressure `q = cos(kx) cosh(k(y - H/2))`, `k = 2π/L`, every admissible velocity `w` satisfies
`∫ q ∇·w ≤ β ‖q‖ ‖∇w‖`. -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP
open Pair

section
variable {L H : ℝ} {w1 w2 : ℝ × ℝ → ℝ}

/-- The extremal pressure. -/
def qβ (L H : ℝ) (p : ℝ × ℝ) : ℝ := Real.cos (kn L 1 * p.1) * kc H (kn L 1) p.2

lemma kn_one_pos (hL : 0 < L) : 0 < kn L 1 := by
  have := Real.pi_pos
  unfold kn; push_cast; positivity

lemma kc_cont' (H k : ℝ) : Continuous (kc H k) := kc_c H k

/-- `‖q‖² = (L/2) ∫ cosh²`. -/
lemma qβ_norm (hL : 0 < L) (hH : 0 < H) : nrmΩ L H (qβ L H) ^ 2
    = L / 2 * ∫ y in (0:ℝ)..H, kc H (kn L 1) y * kc H (kn L 1) y := by
  have hk := kn_one_pos hL
  have cc := kc_c H (kn L 1)
  have cq : Continuous fun p : ℝ × ℝ => qβ L H p ^ 2 := by unfold qβ; fun_prop
  rw [nrmΩ_sq, fubini' hL.le hH.le cq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  have d : ∀ x, HasDerivAt (fun x => x / 2 + Real.sin (kn L 1 * x) * Real.cos (kn L 1 * x) / (2 * kn L 1))
      (Real.cos (kn L 1 * x) ^ 2) x := fun x => by
    have l := lin_deriv (kn L 1) x
    refine HasDerivAt.congr_deriv (((hasDerivAt_id' x).div_const 2).fun_add
      ((l.sin.fun_mul l.cos).div_const (2 * kn L 1))) ?_
    have := Real.sin_sq_add_cos_sq (kn L 1 * x)
    have hk' := hk.ne'
    field_simp
    linear_combination (-1 : ℝ) * this
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun x _ => d x)
    ((by fun_prop : Continuous fun x => Real.cos (kn L 1 * x) ^ 2).intervalIntegrable _ _)
  have s : Real.sin (kn L 1 * L) = 0 := by
    rw [kn_L hL.ne']; push_cast; rw [one_mul]; exact Real.sin_two_pi
  rw [s] at i
  simp only [mul_zero, Real.sin_zero, zero_mul, zero_div, add_zero, sub_zero] at i
  have e : ∫ x in (0:ℝ)..L, qβ L H (x, y) ^ 2 = kc H (kn L 1) y ^ 2 * ∫ x in (0:ℝ)..L, Real.cos (kn L 1 * x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x _ => by simp only [qβ]; ring)
  show ∫ x in (0:ℝ)..L, qβ L H (x, y) ^ 2 = _
  rw [e, i]; ring

set_option maxHeartbeats 1000000 in
/-- **Sharpness of `β`**. -/
theorem beta_sharp (hL : 0 < L) (hH : 0 < H) (h1 : ContDiff ℝ 1 w1) (h2 : ContDiff ℝ 1 w2)
    (p1 : Per L w1) (p2 : Per L w2) (v1 : Wall H w1) (v2 : Wall H w2) :
    ∫ p, qβ L H p * (dx w1 p + dy w2 p) ∂(μΩ L H) ≤ beta L H * nrmΩ L H (qβ L H) * grad2 L H w1 w2 := by
  have hL' := hL.ne'
  have hk := kn_one_pos hL
  have cc := kc_c H (kn L 1)
  have cx := cont_dx h1
  have cy := cont_dy h2
  have cg : Continuous fun p => dx w1 p + dy w2 p := cx.add cy
  let W : Pair H := ⟨fun y => -As L 1 w1 y, fun y => -As L 1 (dy w1) y, Ac L 1 w2, Ac L 1 (dy w2),
    fun y => (As_deriv h1 y).fun_neg, Ac_deriv h2, (As_cont (cont_dy h1)).neg, Ac_cont cy,
    by simp [As_wall (fun x => (v1 x).1)], by simp [As_wall (fun x => (v1 x).2)],
    Ac_wall (fun x => (v2 x).1), Ac_wall (fun x => (v2 x).2)⟩
  have dW : ∀ y, dv (kn L 1) W y = Ac L 1 (fun p => dx w1 p + dy w2 p) y := fun y => by
    rw [Ac_add cx cy, Ac_dx hL' h1 p1]; simp only [dv, W]; ring
  -- reduction to the first mode
  have red : ∫ p, qβ L H p * (dx w1 p + dy w2 p) ∂(μΩ L H) = en (kn L 1) (Zc hk hH) W := by
    have cq : Continuous fun p : ℝ × ℝ => qβ L H p * (dx w1 p + dy w2 p) := by unfold qβ; fun_prop
    rw [fubini' hL.le hH.le cq, en_Zc]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    show _ = kc H (kn L 1) y * dv (kn L 1) W y
    rw [dW]; unfold Ac
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x _ => by simp only [qβ]; ring)
  have ez : en (kn L 1) (Zc hk hH) (Zc hk hH)
      = sinf (kn L 1 * H) * ∫ y in (0:ℝ)..H, kc H (kn L 1) y * kc H (kn L 1) y := by
    rw [en_Zc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun y _ => by simp only [dv_Zc]; ring)
  -- the modes `n = ±1` carry at least `2 en W`
  have cA : ∀ n {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun y => Ac L n f y ^ 2 + As L n f y ^ 2 :=
    fun n f hf => ((Ac_cont hf).pow 2).add ((As_cont hf).pow 2)
  have par := ((parseval hL hH cx).add (parseval hL hH (cont_dy h1))).add
      ((parseval hL hH (cont_dx h2)).add (parseval hL hH cy))
  have nn : ∀ n (f : ℝ × ℝ → ℝ), 0 ≤ ∫ y in (0:ℝ)..H, (Ac L n f y ^ 2 + As L n f y ^ 2) := fun n f =>
    intervalIntegral.integral_nonneg hH.le (fun y _ => by positivity)
  have even : ∀ f : ℝ × ℝ → ℝ, ∫ y in (0:ℝ)..H, (Ac L (-1) f y ^ 2 + As L (-1) f y ^ 2)
      = ∫ y in (0:ℝ)..H, (Ac L 1 f y ^ 2 + As L 1 f y ^ 2) := by
    intro f
    have k' : kn L (-1) = -kn L 1 := by unfold kn; push_cast; ring
    have a : ∀ y, Ac L (-1) f y = Ac L 1 f y := fun y => by
      unfold Ac; simp only [k', neg_mul, Real.cos_neg]
    have b : ∀ y, As L (-1) f y = -As L 1 f y := fun y => by
      unfold As; simp only [k', neg_mul, Real.sin_neg, intervalIntegral.integral_neg]
    simp only [a, b, neg_sq]
  have two := sum_le_hasSum ({1, -1} : Finset ℤ) (fun n _ => add_nonneg (add_nonneg (nn n _) (nn n _))
    (add_nonneg (nn n _) (nn n _))) par
  rw [Finset.sum_pair (by norm_num)] at two
  simp only [even] at two
  have le1 : en (kn L 1) W W ≤ (∫ y in (0:ℝ)..H, (Ac L 1 (dx w1) y ^ 2 + As L 1 (dx w1) y ^ 2))
      + (∫ y in (0:ℝ)..H, (Ac L 1 (dy w1) y ^ 2 + As L 1 (dy w1) y ^ 2))
      + ((∫ y in (0:ℝ)..H, (Ac L 1 (dx w2) y ^ 2 + As L 1 (dx w2) y ^ 2))
      + ∫ y in (0:ℝ)..H, (Ac L 1 (dy w2) y ^ 2 + As L 1 (dy w2) y ^ 2)) := by
    have c1 := cA 1 cx
    have c2 := cA 1 (cont_dy h1)
    have c3 := cA 1 (cont_dx h2)
    have c4 := cA 1 cy
    have c12 : Continuous fun y => (Ac L 1 (dx w1) y ^ 2 + As L 1 (dx w1) y ^ 2 + (Ac L 1 (dy w1) y ^ 2 + As L 1 (dy w1) y ^ 2)) := c1.add c2
    have c34 : Continuous fun y => (Ac L 1 (dx w2) y ^ 2 + As L 1 (dx w2) y ^ 2 + (Ac L 1 (dy w2) y ^ 2 + As L 1 (dy w2) y ^ 2)) := c3.add c4
    have c : Continuous fun y => ((Ac L 1 (dx w1) y ^ 2 + As L 1 (dx w1) y ^ 2 + (Ac L 1 (dy w1) y ^ 2 + As L 1 (dy w1) y ^ 2)) + (Ac L 1 (dx w2) y ^ 2 + As L 1 (dx w2) y ^ 2 + (Ac L 1 (dy w2) y ^ 2 + As L 1 (dy w2) y ^ 2))) := c12.add c34
    rw [← int_add' c1 c2, ← int_add' c3 c4, ← int_add' c12 c34]
    refine intervalIntegral.integral_mono_on hH.le ((en_cont _ W W).intervalIntegrable _ _)
      (c.intervalIntegrable _ _) (fun y _ => ?_)
    simp only [Ac_dx hL' h1 p1, As_dx hL' h1 p1, Ac_dx hL' h2 p2, As_dx hL' h2 p2, W]
    nlinarith [sq_nonneg (Ac L 1 (dy w1) y), sq_nonneg (As L 1 (dy w2) y),
      sq_nonneg (kn L 1 * Ac L 1 w1 y), sq_nonneg (kn L 1 * As L 1 w2 y)]
  have G : en (kn L 1) W W ≤ L / 2 * grad2 L H w1 w2 ^ 2 := by rw [grad2_sq]; linarith
  -- conclusion
  set Cc := ∫ y in (0:ℝ)..H, kc H (kn L 1) y * kc H (kn L 1) y with hCc
  have C0 : 0 < Cc := kc_pos hH
  have hb : beta L H = √(sinf (kn L 1 * H)) := by
    unfold beta sinf kn
    have : 2 * Real.pi * H / L = 2 * Real.pi * ((1:ℤ):ℝ) / L * H := by push_cast; ring
    rw [this]
  have s0 : 0 < sinf (kn L 1 * H) := sinf_pos (mul_pos hk hH)
  have g0 : 0 ≤ grad2 L H w1 w2 := Real.sqrt_nonneg _
  have b0 : 0 ≤ beta L H := Real.sqrt_nonneg _
  have b2 : beta L H ^ 2 = sinf (kn L 1 * H) := by rw [hb]; exact Real.sq_sqrt s0.le
  rw [red]
  refine (en_cs hH.le _ W).trans ?_
  rw [← Real.sqrt_mul (en_nonneg hH.le _ _), ez]
  refine Real.sqrt_le_iff.mpr ⟨by have := nrmΩ_nonneg (L := L) (H := H) (qβ L H); positivity, ?_⟩
  rw [mul_pow, mul_pow, qβ_norm hL hH, b2]
  have := mul_le_mul_of_nonneg_left G (mul_nonneg s0.le C0.le)
  linarith

end
end PNP
