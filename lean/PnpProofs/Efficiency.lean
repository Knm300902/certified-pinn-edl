import PnpProofs.OneField

/-! # Section 3.1, paragraph "Reliability and efficiency"

`e = v - φ*`, `b₀ = b₁ = 0`, `m ≤ h' ≤ Q` on the interval of Theorem 1. -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- `h' ≤ Q` on an interval bounds increments of `h` from above. -/
lemma mono_upper {h h' : ℝ → ℝ} {I : Set ℝ} {Q : ℝ} (hI : I.OrdConnected)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hQ : ∀ t ∈ I, h' t ≤ Q) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) : h b - h a ≤ Q * (b - a) := by
  have := strong_mono (h := fun t => -h t) (h' := fun t => -h' t) (m := -Q) hI (fun t => (hh t).fun_neg)
    (fun t ht => neg_le_neg (hQ t ht)) ha hb hab
  linarith

lemma lip_le {h h' : ℝ → ℝ} {I : Set ℝ} {Q : ℝ} (hI : I.OrdConnected)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hQ : ∀ t ∈ I, |h' t| ≤ Q) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    |h a - h b| ≤ Q * |a - b| := by
  have up := fun t ht => (abs_le.mp (hQ t ht)).2
  have lo := fun t ht => (abs_le.mp (hQ t ht)).1
  rcases le_total b a with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact abs_le.mpr ⟨by linarith [strong_mono hI hh lo hb ha l], mono_upper hI hh up hb ha l⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    exact abs_le.mpr ⟨by linarith [mono_upper hI hh up ha hb l], by linarith [strong_mono hI hh lo ha hb l]⟩

/-- `‖h(v) - h(φ)‖`-part and `λ²e''` control each other through the residual. -/
lemma res_split {h : ℝ → ℝ} {lam K Q : ℝ} {v v' v'' φ φ' φ'' : ℝ → ℝ} (hc : Continuous h)
    (hv : IsH2 v v' v'') (sol : IsPB h lam K φ φ' φ'')
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, |h (v x) - h (φ x)| ≤ Q * |v x - φ x|) (hQ0 : 0 ≤ Q) :
    nrm (res h lam v v'') ≤ lam ^ 2 * nrm (fun x => v'' x - φ'' x) + Q * nrm (fun x => v x - φ x) ∧
    lam ^ 2 * nrm (fun x => v'' x - φ'' x) ≤ nrm (res h lam v v'') + Q * nrm (fun x => v x - φ x) := by
  have E := hv.sub sol.h2
  have La : L2 (fun x => |lam ^ 2 * (v'' x - φ'' x)|) := MemLp.abs (E.sq.const_mul (lam ^ 2))
  have Lb : L2 (fun x => Q * |v x - φ x|) := L2.of_cont (continuousOn_const.mul E.cont.abs)
  have Lr : L2 (res h lam v v'') := (hv.sq.const_mul (lam ^ 2)).sub (L2.of_cont (hc.comp_continuousOn hv.cont))
  have na : nrm (fun x => |lam ^ 2 * (v'' x - φ'' x)|) = lam ^ 2 * nrm (fun x => v'' x - φ'' x) := by
    rw [nrm_abs, nrm_const_mul, abs_of_nonneg (sq_nonneg lam)]
  have nb : nrm (fun x => Q * |v x - φ x|) = Q * nrm (fun x => v x - φ x) := by
    rw [nrm_const_mul, abs_of_nonneg hQ0, nrm_abs]
  have pt : ∀ᵐ x ∂μI, lam ^ 2 * (v'' x - φ'' x) = res h lam v v'' x + (h (v x) - h (φ x)) := by
    filter_upwards [sol.eq] with x hx
    unfold res; rw [mul_sub, hx]; ring
  constructor
  · rw [← na, ← nb]
    refine (nrm_mono Lr (La.add Lb) ?_).trans (nrm_add_le La Lb)
    filter_upwards [pt, ae_restrict_mem measurableSet_Ioc] with x hx hm
    have a := hQ x (Ioc_subset_Icc_self hm)
    show |res h lam v v'' x| ≤ |lam ^ 2 * (v'' x - φ'' x)| + Q * |v x - φ x|
    rw [show res h lam v v'' x = lam ^ 2 * (v'' x - φ'' x) - (h (v x) - h (φ x)) by linarith]
    exact (abs_sub _ _).trans (by linarith)
  · rw [← na, ← nb, ← nrm_abs (res h lam v v'')]
    have Lr' : L2 (fun x => |res h lam v v'' x|) := MemLp.abs Lr
    refine (nrm_mono La (Lr'.add Lb) ?_).trans (nrm_add_le Lr' Lb)
    filter_upwards [pt, ae_restrict_mem measurableSet_Ioc] with x hx hm
    have a := hQ x (Ioc_subset_Icc_self hm)
    show |(|lam ^ 2 * (v'' x - φ'' x)|)| ≤ |res h lam v v'' x| + Q * |v x - φ x|
    rw [abs_abs, hx]
    exact (abs_add_le _ _).trans (by linarith)

namespace Setup
variable {h h' : ℝ → ℝ} {I : Set ℝ} {m lam K Q : ℝ} {v v' v'' φ φ' φ'' : ℝ → ℝ}

/-- "The mean value theorem gives `r = λ²e'' - q e` with `m ≤ q ≤ Q`." -/
theorem residual_form (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (hQ : ∀ t ∈ I, h' t ≤ Q) :
    ∃ q : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, m ≤ q x ∧ q x ≤ Q) ∧
      ∀ᵐ x ∂μI, res h lam v v'' x = lam ^ 2 * (v'' x - φ'' x) - q x * (v x - φ x) := by
  refine ⟨fun x => if v x = φ x then h' (φ x) else (h (v x) - h (φ x)) / (v x - φ x), ?_, ?_⟩
  · intro x hx
    have a := S.vI x hx
    have b := S.φI x hx
    show m ≤ (if v x = φ x then h' (φ x) else (h (v x) - h (φ x)) / (v x - φ x)) ∧
      (if v x = φ x then h' (φ x) else (h (v x) - h (φ x)) / (v x - φ x)) ≤ Q
    split_ifs with e
    · exact ⟨S.lower _ b, hQ _ b⟩
    · rcases lt_or_gt_of_ne e with l | l
      · have l' : v x - φ x < 0 := by linarith
        rw [le_div_iff_of_neg l', div_le_iff_of_neg l']
        exact ⟨by linarith [strong_mono S.ival S.deriv S.lower a b l.le],
          by linarith [mono_upper S.ival S.deriv hQ a b l.le]⟩
      · have l' : 0 < v x - φ x := by linarith
        rw [le_div_iff₀ l', div_le_iff₀ l']
        exact ⟨strong_mono S.ival S.deriv S.lower b a l.le, mono_upper S.ival S.deriv hQ b a l.le⟩
  · filter_upwards [S.sol.eq] with x hx
    show res h lam v v'' x = lam ^ 2 * (v'' x - φ'' x)
      - (if v x = φ x then h' (φ x) else (h (v x) - h (φ x)) / (v x - φ x)) * (v x - φ x)
    unfold res
    split_ifs with e
    · rw [mul_sub, hx, e]; ring
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e), mul_sub, hx]; ring

/-- **Reliability and efficiency** (Section 3.1):
`‖r‖ ≤ λ²‖e''‖ + Q‖e‖ ≤ (1 + 2Q/m)‖r‖`. The constants do not contain `λ`. -/
theorem efficiency (S : Setup h h' I m lam K v v' v'' φ φ' φ'') (h0 : v' 0 + K = 0) (h1 : v 1 = 0)
    (hQ : ∀ t ∈ I, h' t ≤ Q) :
    nrm (res h lam v v'') ≤ lam ^ 2 * nrm (fun x => v'' x - φ'' x) + Q * nrm (fun x => v x - φ x) ∧
    lam ^ 2 * nrm (fun x => v'' x - φ'' x) + Q * nrm (fun x => v x - φ x)
      ≤ (1 + 2 * Q / m) * nrm (res h lam v v'') := by
  have hm := S.m_pos
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have Q0 : 0 ≤ Q := hm.le.trans ((S.lower _ (S.φI 0 z)).trans (hQ _ (S.φI 0 z)))
  have L := res_split (SetupC.hcont S) S.hv S.sol (Q := Q) (fun x hx => lip_le S.ival S.deriv
    (fun t ht => by rw [abs_of_nonneg (hm.le.trans (S.lower t ht))]; exact hQ t ht)
    (S.vI x hx) (S.φI x hx)) Q0
  refine ⟨L.1, ?_⟩
  have b := S.thm1_i
  rw [h0, h1] at b
  simp only [abs_zero, mul_zero, zero_div, add_zero] at b
  have c := mul_le_mul_of_nonneg_left b Q0
  have e : (1 + 2 * Q / m) * nrm (res h lam v v'')
      = nrm (res h lam v v'') + 2 * (Q * (nrm (res h lam v v'') / m)) := by ring
  rw [e]; linarith [L.2]

end Setup

/-- **In the `L²` norm alone there is no such lower bound**: for fixed `λ` and any `M`, there are trial
functions that satisfy both boundary conditions, lie as close to `φ*` as desired in the supremum norm, and
have `‖r‖ > M‖v - φ*‖ > 0`. The error is an oscillation `a cos((n + ½)πx)`. -/
theorem no_L2_efficiency {h h' : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (h' t) t) (hc' : Continuous h')
    {lam K : ℝ} (hl : 0 < lam) {φ φ' φ'' : ℝ → ℝ} (sol : IsPB h lam K φ φ' φ'') (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v v' v'' : ℝ → ℝ, IsH2 v v' v'' ∧ v' 0 + K = 0 ∧ v 1 = 0 ∧
      (∀ x ∈ Icc (0:ℝ) 1, |v x - φ x| ≤ δ) ∧ 0 < nrm (fun x => v x - φ x) ∧
      M * nrm (fun x => v x - φ x) < nrm (res h lam v v'') := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun t => (hh t).continuousAt)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn sol.h2.cont
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := -(B + δ)) (b := B + δ)).exists_bound_of_continuousOn hc'.continuousOn
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 z)
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 ⟨by linarith, by linarith⟩)
  -- a frequency with `λ²ω² > M + Q`
  obtain ⟨n, hn⟩ := exists_nat_gt ((|M| + Q) / lam ^ 2)
  set ω := (n + 1 / 2 : ℝ) * Real.pi with hω
  have π3 := Real.pi_gt_three
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ω1 : (n:ℝ) + 1 ≤ ω := by rw [hω]; nlinarith
  have big : M + Q < lam ^ 2 * ω ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    have : (n:ℝ) ≤ ω ^ 2 := by nlinarith
    nlinarith [le_abs_self M, mul_le_mul_of_nonneg_left this (sq_nonneg lam)]
  have l := fun x => lin_deriv ω x
  have d1 : ∀ x, HasDerivAt (fun x => δ * Real.cos (ω * x)) (-(δ * ω) * Real.sin (ω * x)) x := fun x =>
    ((l x).cos.const_mul δ).congr_deriv (by ring)
  have d2 : ∀ x, HasDerivAt (fun x => -(δ * ω) * Real.sin (ω * x)) (-(ω ^ 2) * (δ * Real.cos (ω * x))) x :=
    fun x => ((l x).sin.const_mul (-(δ * ω))).congr_deriv (by ring)
  have U : IsH2 (fun x => δ * Real.cos (ω * x)) (fun x => -(δ * ω) * Real.sin (ω * x))
      (fun x => -(ω ^ 2) * (δ * Real.cos (ω * x))) := IsH2.of_deriv d1 d2 (by fun_prop)
  have V := sol.h2.add U
  have cω : Real.cos (ω * 1) = 0 := by
    rw [mul_one, hω, add_mul, Real.cos_add, Real.sin_nat_mul_pi,
      show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
  have small : ∀ x, |δ * Real.cos (ω * x)| ≤ δ := fun x => by
    rw [abs_mul, abs_of_pos hδ]; exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)
  have e0 : (fun x => φ x + δ * Real.cos (ω * x) - φ x) = fun x => δ * Real.cos (ω * x) := by funext x; ring
  have e2 : (fun x => φ'' x + -(ω ^ 2) * (δ * Real.cos (ω * x)) - φ'' x)
      = fun x => -(ω ^ 2) * (δ * Real.cos (ω * x)) := by funext x; ring
  have pos : 0 < nrm (fun x => δ * Real.cos (ω * x)) := by
    refine Real.sqrt_pos.mpr (intervalIntegral.integral_pos (by norm_num)
      (Continuous.continuousOn (by fun_prop)) (fun x _ => sq_nonneg _) ⟨0, z, ?_⟩)
    simp only [mul_zero, Real.cos_zero, mul_one]; positivity
  refine ⟨_, _, _, V, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sol.left]
  · show φ 1 + δ * Real.cos (ω * 1) = 0
    rw [cω, sol.right]; ring
  · intro x _
    show |φ x + δ * Real.cos (ω * x) - φ x| ≤ δ
    rw [add_sub_cancel_left]; exact small x
  · show 0 < nrm (fun x => φ x + δ * Real.cos (ω * x) - φ x)
    rw [e0]; exact pos
  · have L := (res_split hc V sol (Q := Q) (fun x hx => ?_) Q0).2
    · simp only [e0, e2] at L ⊢
      rw [nrm_const_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)] at L
      have := mul_lt_mul_of_pos_right big pos
      linarith
    · have b := abs_le.mp (hB x hx)
      have s := abs_le.mp (small x)
      exact lip_le (I := Icc (-(B + δ)) (B + δ)) ordConnected_Icc hh hQ
        ⟨by linarith [b.1, s.1], by linarith [b.2, s.2]⟩ ⟨by linarith [b.1], by linarith [b.2]⟩

end PNP
