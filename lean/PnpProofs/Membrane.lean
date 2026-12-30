import PnpProofs.OneField

/-! # Theorem (ion-selective wall) -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Left-hand side of the membrane equation (mem):
`2λ²φ'' + λ²φ'² - 2e^φ - Jx + A`. -/
def memR (lam J A : ℝ) (φ φ' φ'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * lam ^ 2 * φ'' x + lam ^ 2 * φ' x ^ 2 - 2 * Real.exp (φ x) - J * x + A

lemma memR_L2 {lam J A : ℝ} {φ φ' φ'' : ℝ → ℝ} (h : IsH2 φ φ' φ'') : L2 (memR lam J A φ φ' φ'') := by
  have c : ContinuousOn (fun x => lam ^ 2 * φ' x ^ 2 - 2 * Real.exp (φ x) - J * x + A) (Icc 0 1) :=
    ((((continuousOn_const.mul (h.cont'.pow 2))).sub
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.cont))).sub
      (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  have := (h.sq.const_mul (2 * lam ^ 2)).add (L2.of_cont c)
  refine this.ae_eq (ae_of_all _ (fun x => ?_))
  simp only [memR, Pi.add_apply]; ring

/-- **Theorem (ion-selective wall)**: `‖w (w - w*)‖ ≤ ½ ‖R‖`, `w = e^{φ/2}`, `w* = e^{φ*/2}`. -/
theorem membrane_bound {lam J A K : ℝ} {p p' p'' s s' s'' : ℝ → ℝ}
    (hs : IsH2 s s' s'') (hs0 : s 0 = -K) (hs1 : s 1 = 0)
    (hsol : ∀ᵐ x ∂μI, memR lam J A s s' s'' x = 0)
    (hp : IsH2 p p' p'') (hp0 : p 0 = -K) (hp1 : p 1 = 0) :
    nrm (fun x => Real.exp (p x / 2) * (Real.exp (p x / 2) - Real.exp (s x / 2)))
      ≤ 1 / 2 * nrm (memR lam J A p p' p'') := by
  set w : ℝ → ℝ := fun x => Real.exp (p x / 2) with hw
  set z : ℝ → ℝ := fun x => Real.exp (s x / 2) with hz
  set w' : ℝ → ℝ := fun x => w x * (p' x / 2) with hw'
  set z' : ℝ → ℝ := fun x => z x * (s' x / 2) with hz'
  set e : ℝ → ℝ := fun x => w x - z x with he
  set e' : ℝ → ℝ := fun x => w' x - z' x with he'
  have cw : ContinuousOn w (Icc 0 1) := Real.continuous_exp.comp_continuousOn (hp.cont.div_const 2)
  have cz : ContinuousOn z (Icc 0 1) := Real.continuous_exp.comp_continuousOn (hs.cont.div_const 2)
  have cw' : ContinuousOn w' (Icc 0 1) := cw.mul (hp.cont'.div_const 2)
  have cz' : ContinuousOn z' (Icc 0 1) := cz.mul (hs.cont'.div_const 2)
  have ce : ContinuousOn e (Icc 0 1) := cw.sub cz
  have ce' : ContinuousOn e' (Icc 0 1) := cw'.sub cz'
  have dw : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt w (w' x) x := fun x hx => ((hp.hasDeriv hx).div_const 2).exp
  have dz : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt z (z' x) x := fun x hx => ((hs.hasDeriv hx).div_const 2).exp
  have de : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt e (e' x) x := fun x hx => (dw x hx).sub (dz x hx)
  have e0 : e 0 = 0 := by simp [he, hw, hz, hp0, hs0]
  have e1 : e 1 = 0 := by simp [he, hw, hz, hp1, hs1]
  -- three integrations by parts
  have I1 := hp.ibp (G := fun x => w x * e x) (G' := fun x => w' x * e x + w x * e' x)
    (cw.mul ce) ((cw'.mul ce).add (cw.mul ce')) (fun x hx => (dw x hx).mul (de x hx))
  have I2 := hs.ibp (G := fun x => z x * e x) (G' := fun x => z' x * e x + z x * e' x)
    (cz.mul ce) ((cz'.mul ce).add (cz.mul ce')) (fun x hx => (dz x hx).mul (de x hx))
  have I3 := hs.ibp (G := fun x => e x * e x) (G' := fun x => e' x * e x + e x * e' x)
    (ce.mul ce) ((ce'.mul ce).add (ce.mul ce')) (fun x hx => (de x hx).mul (de x hx))
  simp only [e0, e1, mul_zero, sub_self, zero_sub] at I1 I2 I3
  have LR : L2 (memR lam J A p p' p'') := memR_L2 hp
  have Lwe : L2 (fun x => w x * e x) := L2.of_cont (cw.mul ce)
  have Lze : L2 (fun x => z x * e x) := L2.of_cont (cz.mul ce)
  have Lee : L2 (fun x => e x * e x) := L2.of_cont (ce.mul ce)
  -- the lower-order continuous part
  set Q : ℝ → ℝ := fun x => -(lam ^ 2 * p' x ^ 2 * (w x * e x)) + lam ^ 2 * s' x ^ 2 * (z x * e x)
    + lam ^ 2 * s' x ^ 2 * (e x * e x) with hQ
  have cQ : ContinuousOn Q (Icc 0 1) :=
    ((((continuousOn_const.mul (hp.cont'.pow 2)).mul (cw.mul ce)).neg).add
      ((continuousOn_const.mul (hs.cont'.pow 2)).mul (cz.mul ce))).add
      ((continuousOn_const.mul (hs.cont'.pow 2)).mul (ce.mul ce))
  have i1 := (hp.sq.ii_mul Lwe).const_mul (-(2 * lam ^ 2))
  have i2 := (hs.sq.ii_mul Lze).const_mul (2 * lam ^ 2)
  have i3 := (hs.sq.ii_mul Lee).const_mul (2 * lam ^ 2)
  have iQ := cont_ii cQ
  have iw := Lwe.ii_sq.const_mul 2
  -- pointwise inequality coming from the two equations
  have pt : ∫ x in (0:ℝ)..1, (-(2 * lam ^ 2) * (p'' x * (w x * e x))
        + 2 * lam ^ 2 * (s'' x * (z x * e x)) + 2 * lam ^ 2 * (s'' x * (e x * e x)) + Q x
        + 2 * (w x * e x) ^ 2)
      ≤ ∫ x in (0:ℝ)..1, (-(memR lam J A p p' p'' x)) * (w x * e x) := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) ((((i1.add i2).add i3).add iQ).add iw)
      (L2.ii_mul LR.neg Lwe) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hsol] with x hx
    have hwx : 0 < w x := Real.exp_pos _
    have hzx : 0 < z x := Real.exp_pos _
    have w2 : Real.exp (p x) = w x ^ 2 := by
      rw [hw]; simp only; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have z2 : Real.exp (s x) = z x ^ 2 := by
      rw [hz]; simp only; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    unfold memR at hx ⊢
    rw [z2] at hx
    rw [w2]
    have hex : w x = e x + z x := by simp [he]
    have key : (-(2 * lam ^ 2 * p'' x + lam ^ 2 * p' x ^ 2 - 2 * w x ^ 2 - J * x + A)) * (w x * e x)
        - (-(2 * lam ^ 2) * (p'' x * (w x * e x))
        + 2 * lam ^ 2 * (s'' x * (z x * e x)) + 2 * lam ^ 2 * (s'' x * (e x * e x)) + Q x
        + 2 * (w x * e x) ^ 2) = 2 * (w x * z x) * e x ^ 2
          - (z x * e x + e x * e x) * (2 * lam ^ 2 * s'' x + lam ^ 2 * s' x ^ 2 - 2 * z x ^ 2 - J * x + A) := by
      simp only [hQ]; rw [hex]; ring
    rw [hx, mul_zero, sub_zero] at key
    have : 0 ≤ 2 * (w x * z x) * e x ^ 2 := by positivity
    linarith
  -- the quadratic form is a square after integration by parts
  have sqr : 0 ≤ ∫ x in (0:ℝ)..1, (-(2 * lam ^ 2) * (p'' x * (w x * e x))
        + 2 * lam ^ 2 * (s'' x * (z x * e x)) + 2 * lam ^ 2 * (s'' x * (e x * e x)) + Q x) := by
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) iQ, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, I1, I2, I3]
    have j1 : IntervalIntegrable (fun x => p' x * (w' x * e x + w x * e' x)) volume 0 1 := cont_ii (hp.cont'.mul ((cw'.mul ce).add (cw.mul ce')))
    have j2 : IntervalIntegrable (fun x => s' x * (z' x * e x + z x * e' x)) volume 0 1 := cont_ii (hs.cont'.mul ((cz'.mul ce).add (cz.mul ce')))
    have j3 : IntervalIntegrable (fun x => s' x * (e' x * e x + e x * e' x)) volume 0 1 := cont_ii (hs.cont'.mul ((ce'.mul ce).add (ce.mul ce')))
    have : -(2 * lam ^ 2) * -(∫ x in (0:ℝ)..1, p' x * (w' x * e x + w x * e' x))
        + 2 * lam ^ 2 * -(∫ x in (0:ℝ)..1, s' x * (z' x * e x + z x * e' x))
        + 2 * lam ^ 2 * -(∫ x in (0:ℝ)..1, s' x * (e' x * e x + e x * e' x))
        + ∫ x in (0:ℝ)..1, Q x
        = ∫ x in (0:ℝ)..1, (lam * (2 * e' x - s' x * e x)) ^ 2 := by
      have r : ∀ x, (lam * (2 * e' x - s' x * e x)) ^ 2
          = 2 * lam ^ 2 * (p' x * (w' x * e x + w x * e' x))
            + (-(2 * lam ^ 2)) * (s' x * (z' x * e x + z x * e' x))
            + (-(2 * lam ^ 2)) * (s' x * (e' x * e x + e x * e' x)) + Q x := by
        intro x
        simp only [hQ, he', he, hw', hz']; ring
      simp_rw [r]
      rw [intervalIntegral.integral_add (((j1.const_mul _).add (j2.const_mul _)).add (j3.const_mul _)) iQ,
        intervalIntegral.integral_add ((j1.const_mul _).add (j2.const_mul _)) (j3.const_mul _),
        intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [this]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  rw [intervalIntegral.integral_add (((i1.add i2).add i3).add iQ) iw, intervalIntegral.integral_const_mul, ← nrm_sq] at pt
  have c := cs LR.neg Lwe
  have en : nrm (-memR lam J A p p' p'') = nrm (memR lam J A p p' p'') := by simp [nrm]
  rw [en] at c
  have c2 : 2 * nrm (fun x => w x * e x) ^ 2
      ≤ nrm (memR lam J A p p' p'') * nrm (fun x => w x * e x) := by
    have := pt.trans c
    linarith
  rcases (nrm_nonneg (fun x => w x * e x)).eq_or_lt with h0 | h0
  · show nrm (fun x => w x * e x) ≤ _
    rw [← h0]; have := nrm_nonneg (memR lam J A p p' p''); linarith
  · show nrm (fun x => w x * e x) ≤ _
    nlinarith

/-- If the `L²(0,1)` norm of a continuous function vanishes, so does the function. -/
lemma eq_zero_of_nrm {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h : nrm f = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = 0 := by
  intro x hx
  by_contra hne
  have : 0 < ∫ x in (0:ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_pos (by norm_num) (hf.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x, hx, by positivity⟩
  rw [← nrm_sq, h] at this
  norm_num at this

/-- In particular the membrane problem has at most one solution for given `J`, `A`. -/
theorem membrane_unique {lam J A K : ℝ} {p p' p'' s s' s'' : ℝ → ℝ}
    (hs : IsH2 s s' s'') (hs0 : s 0 = -K) (hs1 : s 1 = 0)
    (hsol : ∀ᵐ x ∂μI, memR lam J A s s' s'' x = 0)
    (hp : IsH2 p p' p'') (hp0 : p 0 = -K) (hp1 : p 1 = 0)
    (hsolp : ∀ᵐ x ∂μI, memR lam J A p p' p'' x = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, p x = s x := by
  have b := membrane_bound hs hs0 hs1 hsol hp hp0 hp1
  have z : nrm (memR lam J A p p' p'') = 0 := by
    refine le_antisymm ?_ (nrm_nonneg _)
    calc _ ≤ nrm (fun _ => (0:ℝ)) := nrm_mono (memR_L2 hp) (L2.of_cont continuousOn_const) (by
          filter_upwards [hsolp] with x hx; rw [hx, abs_zero])
      _ = 0 := by rw [nrm_const, abs_zero]
  rw [z, mul_zero] at b
  have cw : ContinuousOn (fun x => Real.exp (p x / 2)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (hp.cont.div_const 2)
  have cz : ContinuousOn (fun x => Real.exp (s x / 2)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (hs.cont.div_const 2)
  intro x hx
  have := eq_zero_of_nrm (cw.mul (cw.sub cz)) (le_antisymm b (nrm_nonneg _)) x hx
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · have := Real.exp_injective (sub_eq_zero.mp h)
    linarith

end PNP
