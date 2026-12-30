import PnpProofs.Curved

/-! # Proposition (curved), eq. (curvedU): mean axial velocity in a straight channel of any cross-section

Conditional on Green's identity, see `GreenDomain`. -/

open MeasureTheory Set Filter Topology

noncomputable section
namespace PNP

/-- Torsion function: `-∇²ω = 1` in `D`, `ω = 0` on the wall. -/
structure Torsion {d : ℕ} (Q : GreenDomain d) (ω : Rd d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ω
  eq : ∀ x ∈ Q.D, -lapE ω x = 1
  wall : ∀ x ∈ frontier Q.D, ω x = 0

/-- Axial velocity driven by the potential `ψ`: `∇²u = ∇²ψ` in `D`, `u = 0` on the wall. -/
structure Axial {d : ℕ} (Q : GreenDomain d) (ψ u : Rd d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  eq : ∀ x ∈ Q.D, lapE u x = lapE ψ x
  wall : ∀ x ∈ frontier Q.D, u x = 0

/-- Mean over the cross-section. -/
def GreenDomain.mean {d : ℕ} (Q : GreenDomain d) (u : Rd d → ℝ) : ℝ := (volume.real Q.D)⁻¹ * ∫ x in Q.D, u x

namespace GreenDomain
variable {d : ℕ} {Q : GreenDomain d} {ω : Rd d → ℝ}

lemma iσn {f g : Rd d → ℝ} (hg : Continuous g) (hf : ContDiff ℝ 1 f) :
    Integrable (fun x => g x * -Q.dn f x) Q.σ := by
  refine (Q.iσ hg hf).neg.congr (ae_of_all _ fun x => ?_)
  show -(g x * Q.dn f x) = g x * -Q.dn f x
  ring

lemma area_pos (Q : GreenDomain d) : 0 < volume.real Q.D :=
  ENNReal.toReal_pos (Q.isOpen.measure_pos volume Q.nonempty).ne' Q.bounded.measure_lt_top.ne

/-- `ω ≥ 0` in `D`. -/
lemma torsion_nonneg (T : Torsion Q ω) : ∀ x ∈ Q.D, 0 ≤ ω x := by
  have h1 := one_pos (α := ℝ)
  have ω1 : ContDiff ℝ 1 ω := T.smooth.of_le (by norm_num)
  have cω := ω1.continuous
  have dF : ∀ t, HasDerivAt (fun t => pp 1 (-t)) (-pp' 1 (-t)) t := fun t =>
    (HasDerivAt.comp (h₂ := pp 1) t (pp_deriv h1 _) (hasDerivAt_id' t).fun_neg).congr_deriv (by ring)
  have cF : Continuous fun t : ℝ => -pp' 1 (-t) := ((pp'_cont h1).comp continuous_neg).neg
  have cp : Continuous fun x => pp 1 (-ω x) := (pp_cont h1).comp cω.neg
  have G := Q.green' T.smooth (cd_comp dF cF ω1)
  have b : ∫ x, pp 1 (-ω x) * Q.dn ω x ∂Q.σ = 0 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0:ℝ)) (by
      filter_upwards [Q.supp] with x hx
      rw [T.wall x hx, neg_zero, pp_of_nonpos le_rfl, zero_mul])]
    simp
  have a : ∫ x in Q.D, lapE ω x * pp 1 (-ω x) = -∫ x in Q.D, pp 1 (-ω x) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Q.ae_D] with x hx
    have := T.eq x hx
    rw [show lapE ω x = -1 by linarith]; ring
  have c : ∫ x in Q.D, grd ω (fun x => pp 1 (-ω x)) x ≤ 0 := by
    refine MeasureTheory.integral_nonpos (fun x => ?_)
    show grd ω (fun x => pp 1 (-ω x)) x ≤ 0
    rw [grd_comp dF ω1]
    nlinarith [mul_nonneg (pp'_nonneg h1 (-ω x)) (grd_nonneg (f := ω) x)]
  have n : 0 ≤ ∫ x in Q.D, pp 1 (-ω x) := MeasureTheory.integral_nonneg (fun x => pp_nonneg h1 _)
  have z : ∫ x in Q.D, pp 1 (-ω x) = 0 := by
    rw [a, b] at G; linarith
  rw [MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => pp_nonneg h1 _) (Q.iD cp)] at z
  have ae : ∀ᵐ x ∂(volume.restrict Q.D), 0 ≤ ω x := by
    filter_upwards [z] with x hx
    have := pp_eq_zero h1 hx
    linarith
  intro x hx
  by_contra hc
  push Not at hc
  have op : IsOpen (Q.D ∩ {x | ω x < 0}) := Q.isOpen.inter (isOpen_lt cω continuous_const)
  have pos := op.measure_pos volume ⟨x, hx, hc⟩
  rw [ae_restrict_iff' Q.isOpen.measurableSet] at ae
  refine pos.ne' (measure_mono_null (fun y hy => ?_) ae)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
  exact ⟨hy.1, by have := hy.2; simp only [mem_ofPred_eq] at this; linarith⟩

/-- `g = -∂ₙω ≥ 0` on the wall. -/
lemma torsion_dn (T : Torsion Q ω) : ∀ᵐ x ∂Q.σ, 0 ≤ -Q.dn ω x := by
  have ω1 : ContDiff ℝ 1 ω := T.smooth.of_le (by norm_num)
  filter_upwards [Q.supp, Q.outward] with x hx ho
  have l : HasDerivAt (fun t : ℝ => x - t • Q.n x) (-Q.n x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (Q.n x)).const_sub x
  have hF : HasFDerivAt ω (fderiv ℝ ω x) (x - (0:ℝ) • Q.n x) := by
    rw [zero_smul, sub_zero]; exact hasF ω1 x
  have D := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x - t • Q.n x) 0 hF l
  have e : fderiv ℝ ω x (-Q.n x) = -Q.dn ω x := by rw [map_neg]; rfl
  rw [e] at D
  have S := (hasDerivAt_iff_tendsto_slope.mp D).mono_left (nhdsWithin_mono (0:ℝ)
    (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun t ht => (ne_of_gt ht : t ≠ 0)))
  refine ge_of_tendsto S ?_
  filter_upwards [ho, self_mem_nhdsWithin] with t ht t0
  have t0 : 0 < t := t0
  have w := torsion_nonneg T _ ht
  have z : ω (x - (0:ℝ) • Q.n x) = 0 := by rw [zero_smul, sub_zero]; exact T.wall x hx
  rw [slope_def_field]
  simp only [Function.comp, z, sub_zero]
  exact div_nonneg w t0.le

/-- `∫_D u = ∫_D ψ + ∫_{∂D} ψ ∂ₙω`. -/
lemma axial_int (T : Torsion Q ω) {ψ u : Rd d → ℝ} (hψ : ContDiff ℝ 2 ψ) (A : Axial Q ψ u) :
    ∫ x in Q.D, u x = (∫ x in Q.D, ψ x) + ∫ x, ψ x * Q.dn ω x ∂Q.σ := by
  have ω1 : ContDiff ℝ 1 ω := T.smooth.of_le (by norm_num)
  have u1 : ContDiff ℝ 1 u := A.smooth.of_le (by norm_num)
  have ψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have g1 := Q.green' T.smooth u1
  have g2 := Q.green' A.smooth ω1
  have g3 := Q.green' hψ ω1
  have g4 := Q.green' T.smooth ψ1
  have wz : ∀ f F : Rd d → ℝ, (∀ x ∈ frontier Q.D, f x = 0) → ∫ x, f x * F x ∂Q.σ = 0 := by
    intro f F hf
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0:ℝ)) (by
      filter_upwards [Q.supp] with x hx; rw [hf x hx, zero_mul])]
    simp
  have li : ∀ f : Rd d → ℝ, ∫ x in Q.D, lapE ω x * f x = -∫ x in Q.D, f x := by
    intro f
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Q.ae_D] with x hx
    have := T.eq x hx
    rw [show lapE ω x = -1 by linarith]; ring
  have lu : ∫ x in Q.D, lapE u x * ω x = ∫ x in Q.D, lapE ψ x * ω x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Q.ae_D] with x hx
    rw [A.eq x hx]
  have s1 : ∫ x in Q.D, grd ω u x = ∫ x in Q.D, grd u ω x := by simp_rw [grd_symm (f := ω) (g := u)]
  have s2 : ∫ x in Q.D, grd ω ψ x = ∫ x in Q.D, grd ψ ω x := by simp_rw [grd_symm (f := ω) (g := ψ)]
  rw [li, wz _ _ A.wall, s1] at g1
  rw [wz _ _ T.wall, lu] at g2
  rw [wz _ _ T.wall] at g3
  rw [li, s2] at g4
  linarith

end GreenDomain

open GreenDomain

/-- `β_ω = (1 + δ²/(4c²))^{1/2} - δ/(2c)`. -/
def betaω (δ c : ℝ) : ℝ := √(1 + δ ^ 2 / (4 * c ^ 2)) - δ / (2 * c)

lemma betaω_pos {δ c : ℝ} (_hδ : 0 < δ) (_hc : 0 < c) : 0 < betaω δ c := by
  have : δ / (2 * c) < √(1 + δ ^ 2 / (4 * c ^ 2)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : (δ / (2 * c)) ^ 2 = δ ^ 2 / (4 * c ^ 2) := by rw [div_pow]; ring
    linarith
  unfold betaω; linarith
/-- `β_ω² + β_ω δ/c = 1`. -/
lemma betaω_eq {δ c : ℝ} (hc : 0 < c) : betaω δ c ^ 2 + betaω δ c * δ / c = 1 := by
  have s : √(1 + δ ^ 2 / (4 * c ^ 2)) ^ 2 = 1 + δ ^ 2 / (4 * c ^ 2) := Real.sq_sqrt (by positivity)
  unfold betaω
  set q := √(1 + δ ^ 2 / (4 * c ^ 2))
  have : (q - δ / (2 * c)) ^ 2 + (q - δ / (2 * c)) * δ / c = q ^ 2 - δ ^ 2 / (4 * c ^ 2) := by
    field_simp; ring
  rw [this, s]; ring

section
variable {d : ℕ} {Q : GreenDomain d} {h h' : ℝ → ℝ} {I : Set ℝ} {m lam c : ℝ} {S v φ ω uv u : Rd d → ℝ}

/-- `c = max |∇ω|` is positive. -/
lemma c_pos (T : Torsion Q ω) (hc : ∀ x ∈ Q.D, √(grd ω ω x) ≤ c) : 0 < c := by
  obtain ⟨x, hx⟩ := Q.nonempty
  by_contra h
  push Not at h
  have z : ∀ y ∈ Q.D, ∀ i, pd i ω y = 0 := by
    intro y hy i
    have a : √(grd ω ω y) = 0 := le_antisymm ((hc y hy).trans h) (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero (grd_nonneg y)] at a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (pd i ω y))).mp a i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp this
  have l : lapE ω x = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have : pd i ω =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Q.isOpen.mem_nhds hx] with y hy using z y hy i
    unfold pd at this ⊢
    rw [this.fderiv_eq]; simp
  have := T.eq x hx
  rw [l] at this; norm_num at this

/-- The boundary weight `G = (c/(β_ω δ)) e^{-β_ω ω/(c δ)}`. -/
def GG (δ c : ℝ) (ω : Rd d → ℝ) (x : Rd d) : ℝ :=
  c / (betaω δ c * δ) * Real.exp (-(betaω δ c * ω x / (c * δ)))

lemma GG_deriv (δ c t : ℝ) : HasDerivAt (fun t => c / (betaω δ c * δ) * Real.exp (-(betaω δ c * t / (c * δ))))
    (-(betaω δ c / (c * δ)) * (c / (betaω δ c * δ) * Real.exp (-(betaω δ c * t / (c * δ))))) t := by
  have a : HasDerivAt (fun t => -(betaω δ c * t / (c * δ))) (-(betaω δ c / (c * δ))) t :=
    ((lin_deriv (betaω δ c) t).div_const (c * δ)).fun_neg
  exact (a.exp.const_mul (c / (betaω δ c * δ))).congr_deriv (by ring)

lemma GG_cd (δ c : ℝ) (hω : ContDiff ℝ 2 ω) : ContDiff ℝ 2 (GG δ c ω) := by
  unfold GG
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul hω).div_const _).neg)

lemma GG_lap (δ c : ℝ) (hω : ContDiff ℝ 2 ω) (x : Rd d) : lapE (GG δ c ω) x
    = (betaω δ c / (c * δ)) ^ 2 * GG δ c ω x * grd ω ω x - betaω δ c / (c * δ) * GG δ c ω x * lapE ω x := by
  have ω1 : ContDiff ℝ 1 ω := hω.of_le (by norm_num)
  have G1 : ContDiff ℝ 1 (GG δ c ω) := (GG_cd δ c hω).of_le (by norm_num)
  have p : ∀ i, pd i (GG δ c ω) = fun y => (-(betaω δ c / (c * δ)) * GG δ c ω y) * pd i ω y := fun i =>
    funext fun y => fd_comp (GG_deriv δ c) ω1 y _
  unfold lapE grd
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [p i]
  have a : pd i (fun y => (-(betaω δ c / (c * δ)) * GG δ c ω y) * pd i ω y) x
      = pd i (fun y => -(betaω δ c / (c * δ)) * GG δ c ω y) x * pd i ω x
        + (-(betaω δ c / (c * δ)) * GG δ c ω x) * pd i (pd i ω) x :=
    fd_mul (contDiff_const.mul G1) (pd_cd hω i) x _
  have b : pd i (fun y => -(betaω δ c / (c * δ)) * GG δ c ω y) x = -(betaω δ c / (c * δ)) * pd i (GG δ c ω) x :=
    fd_comp (F := fun t => -(betaω δ c / (c * δ)) * t) (lin_deriv _) G1 x _
  rw [a, b, p i]; ring

/-- Boundary integral of the error: `m ∫_{∂D} g|e| ≤ ∫_D G|r|`, `g = -∂ₙω`. -/
lemma wall_bound (C : CurvedSetup Q h h' I m lam S v φ) (T : Torsion Q ω)
    (hc : ∀ x ∈ Q.D, √(grd ω ω x) ≤ c) :
    m * ∫ x, |v x - φ x| * -Q.dn ω x ∂Q.σ ≤ ∫ x in Q.D, GG (lam / √m) c ω x * |rC h lam v x| := by
  have hm := C.m_pos
  have hl := C.lam_pos
  have c0 := c_pos T hc
  have sm : 0 < √m := Real.sqrt_pos.mpr hm
  have sq : √m ^ 2 = m := Real.sq_sqrt hm.le
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = lam / √m := ⟨_, rfl⟩
  rw [← hδd]
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hlδ : lam ^ 2 = m * δ ^ 2 := by rw [hδd, div_pow, sq]; field_simp
  have b0 := betaω_pos hδ c0
  have b1 := betaω_eq (δ := δ) c0
  have ω1 : ContDiff ℝ 1 ω := T.smooth.of_le (by norm_num)
  have G2 := GG_cd δ c T.smooth
  have G1 : ContDiff ℝ 1 (GG δ c ω) := G2.of_le (by norm_num)
  have Gp : ∀ x, 0 < GG δ c ω x := fun x => by unfold GG; positivity
  have cG := G1.continuous
  have clG := lapE_cont G2
  have cr := C.r_cont
  have ce := C.e2.continuous
  have e1 : ContDiff ℝ 1 (fun x => v x - φ x) := C.e2.of_le (by norm_num)
  have cl := lapE_cont C.e2
  -- `λ²∇²G ≤ m G`
  have sup : ∀ x ∈ Q.D, lam ^ 2 * lapE (GG δ c ω) x ≤ m * GG δ c ω x := by
    intro x hx
    have g2 : grd ω ω x ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hc x hx) 2
      rwa [Real.sq_sqrt (grd_nonneg x)] at this
    have l : lapE ω x = -1 := by linarith [T.eq x hx]
    rw [GG_lap δ c T.smooth, l, hlδ]
    have a : m * δ ^ 2 * ((betaω δ c / (c * δ)) ^ 2 * GG δ c ω x * grd ω ω x - betaω δ c / (c * δ) * GG δ c ω x * -1)
        = m * GG δ c ω x * (betaω δ c ^ 2 * (grd ω ω x / c ^ 2) + betaω δ c * δ / c) := by field_simp; ring
    rw [a]
    have q : grd ω ω x / c ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr g2
    have : betaω δ c ^ 2 * (grd ω ω x / c ^ 2) + betaω δ c * δ / c ≤ 1 := by
      rw [← b1]; nlinarith [sq_nonneg (betaω δ c)]
    have p := mul_pos hm (Gp x)
    nlinarith
  -- `λ²∂ₙG = m g` on the wall
  have nG : ∀ᵐ x ∂Q.σ, lam ^ 2 * Q.dn (GG δ c ω) x = m * -Q.dn ω x := by
    filter_upwards [Q.supp] with x hx
    have a : Q.dn (GG δ c ω) x = -(betaω δ c / (c * δ)) * GG δ c ω x * Q.dn ω x :=
      fd_comp (GG_deriv δ c) ω1 x _
    have b : GG δ c ω x = c / (betaω δ c * δ) := by unfold GG; rw [T.wall x hx]; simp
    rw [a, b, hlδ]; field_simp
  have gn := torsion_dn T
  -- regularised statement
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ x, (1:ℝ) * -Q.dn ω x ∂Q.σ := ⟨_, rfl⟩
  have i1 : Integrable (fun x => (1:ℝ) * -Q.dn ω x) Q.σ := by
    exact iσn continuous_const ω1
  have hV0 : 0 ≤ V := by
    rw [hV]; refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [gn] with x hx
    show 0 ≤ 1 * -Q.dn ω x
    linarith
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set ε := η / (m * V + 1) with hεd
  have hε : 0 < ε := by positivity
  have cs : Continuous fun x => sgnε ε (v x - φ x) := (sgn_cont hε).comp ce
  have cJ : Continuous fun x => sabs ε (v x - φ x) := (sabs_cont hε).comp ce
  have cs' : Continuous fun x => sgnε' ε (v x - φ x) := (sgn'_cont hε).comp ce
  have sd := cd_comp (sgn_deriv hε) (sgn'_cont hε) e1
  have Jd := cd_comp (sabs_deriv hε) (sgn_cont hε) e1
  have A1 := Q.green' C.e2 (G1.mul sd)
  have A2 := Q.green' G2 Jd
  have z : ∫ x, (GG δ c ω x * sgnε ε (v x - φ x)) * Q.dn (fun x => v x - φ x) x ∂Q.σ = 0 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0:ℝ)) (by
      filter_upwards [C.bdry] with x hx; rw [hx, mul_zero])]
    simp
  rw [z] at A1
  have cge : Continuous (grd (fun x => v x - φ x) (GG δ c ω)) := grd_cont e1 G1
  have cee : Continuous (grd (fun x => v x - φ x) (fun x => v x - φ x)) := grd_cont e1 e1
  -- gradient terms
  have g1 : ∫ x in Q.D, grd (fun x => v x - φ x) (fun x => GG δ c ω x * sgnε ε (v x - φ x)) x
      ≥ ∫ x in Q.D, grd (GG δ c ω) (fun x => sabs ε (v x - φ x)) x := by
    refine MeasureTheory.integral_mono (Q.iD (grd_cont G1 Jd)) (Q.iD (grd_cont e1 (G1.mul sd))) (fun x => ?_)
    show grd (GG δ c ω) (fun x => sabs ε (v x - φ x)) x
      ≤ grd (fun x => v x - φ x) (fun x => GG δ c ω x * sgnε ε (v x - φ x)) x
    rw [grd_mul G1 sd, grd_comp (sabs_deriv hε) e1, grd_comp (sgn_deriv hε) e1,
      grd_symm (f := GG δ c ω)]
    have := mul_nonneg (Gp x).le (mul_nonneg (sgn'_nonneg hε (v x - φ x)) (grd_nonneg (f := fun x => v x - φ x) x))
    linarith
  -- boundary term
  have B : lam ^ 2 * ∫ x, sabs ε (v x - φ x) * Q.dn (GG δ c ω) x ∂Q.σ
      = m * ∫ x, sabs ε (v x - φ x) * -Q.dn ω x ∂Q.σ := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [nG] with x hx
    linear_combination sabs ε (v x - φ x) * hx
  -- interior terms
  have I1 : ∫ x in Q.D, (lam ^ 2 * (lapE (GG δ c ω) x * sabs ε (v x - φ x))
        - lam ^ 2 * (lapE (fun x => v x - φ x) x * (GG δ c ω x * sgnε ε (v x - φ x))))
      ≤ ∫ x in Q.D, GG δ c ω x * |rC h lam v x| := by
    refine MeasureTheory.integral_mono_ae (Q.iD (by fun_prop)) (Q.iD (by fun_prop)) ?_
    filter_upwards [Q.ae_D] with x hx
    show lam ^ 2 * (lapE (GG δ c ω) x * sabs ε (v x - φ x))
        - lam ^ 2 * (lapE (fun x => v x - φ x) x * (GG δ c ω x * sgnε ε (v x - φ x))) ≤ GG δ c ω x * |rC h lam v x|
    have J0 : 0 ≤ sabs ε (v x - φ x) := by
      have : ε ≤ √((v x - φ x) ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v x - φ x)])
      unfold sabs; linarith
    have J1 : sabs ε (v x - φ x) ≤ (v x - φ x) * sgnε ε (v x - φ x) := by
      have r0 := root_pos hε (v x - φ x)
      have r1 := root_sq hε (v x - φ x)
      have r2 : ε ≤ √((v x - φ x) ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v x - φ x)])
      unfold sabs sgnε
      rw [← mul_div_assoc, le_div_iff₀ r0]; nlinarith
    have a2 := C.mono_mul hx (mul_sgn_nonneg hε (v x - φ x)) (fun z => by rw [z, sgn_zero])
    have a4 : -|rC h lam v x| ≤ rC h lam v x * sgnε ε (v x - φ x) := by
      have := neg_abs_le (rC h lam v x * sgnε ε (v x - φ x))
      rw [abs_mul] at this
      nlinarith [sgn_abs_le hε (v x - φ x), abs_nonneg (rC h lam v x)]
    have b := C.err x hx
    have s1 := mul_le_mul_of_nonneg_right (sup x hx) J0
    have s2 : lam ^ 2 * (lapE (fun x => v x - φ x) x * (GG δ c ω x * sgnε ε (v x - φ x)))
        = GG δ c ω x * (rC h lam v x * sgnε ε (v x - φ x) + (h (v x) - h (φ x)) * sgnε ε (v x - φ x)) := by
      rw [← mul_assoc, b]; ring
    have s3 : m * sabs ε (v x - φ x) - |rC h lam v x|
        ≤ rC h lam v x * sgnε ε (v x - φ x) + (h (v x) - h (φ x)) * sgnε ε (v x - φ x) := by nlinarith
    have s4 := mul_le_mul_of_nonneg_left s3 (Gp x).le
    rw [s2]; nlinarith
  rw [MeasureTheory.integral_sub (Q.iD (by fun_prop)) (Q.iD (by fun_prop)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at I1
  have key : m * ∫ x, sabs ε (v x - φ x) * -Q.dn ω x ∂Q.σ ≤ ∫ x in Q.D, GG δ c ω x * |rC h lam v x| := by
    rw [← B, ← A2]
    refine le_trans ?_ I1
    have l2 := sq_nonneg lam
    have : ∫ x in Q.D, lapE (fun x => v x - φ x) x * (GG δ c ω x * sgnε ε (v x - φ x))
        = -∫ x in Q.D, grd (fun x => v x - φ x) (fun x => GG δ c ω x * sgnε ε (v x - φ x)) x := by linarith
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left g1 l2]
  -- remove the regularisation
  have j1 : Integrable (fun x => |v x - φ x| * -Q.dn ω x) Q.σ := by
    exact iσn (g := fun x => |v x - φ x|) (by fun_prop) ω1
  have j2 : Integrable (fun x => sabs ε (v x - φ x) * -Q.dn ω x) Q.σ := by
    exact iσn cJ ω1
  have lst : ∫ x, |v x - φ x| * -Q.dn ω x ∂Q.σ ≤ (∫ x, sabs ε (v x - φ x) * -Q.dn ω x ∂Q.σ) + ε * V := by
    rw [hV, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add j2 (i1.const_mul ε)]
    refine MeasureTheory.integral_mono_ae j1 (j2.add (i1.const_mul ε)) ?_
    filter_upwards [gn] with x hx
    show |v x - φ x| * -Q.dn ω x ≤ sabs ε (v x - φ x) * -Q.dn ω x + ε * (1 * -Q.dn ω x)
    have := mul_le_mul_of_nonneg_right (le_sabs hε (v x - φ x)) hx
    linarith
  have fin := mul_le_mul_of_nonneg_left lst hm.le
  have : ε * (m * V + 1) = η := by rw [hεd]; field_simp
  nlinarith

/-- **Eq. (curvedU)** (conditional on Green's identity): bound for the mean axial velocity. The constant is
`c = max |∇ω|` over the closed cross-section, `δ = λ/√m`. -/
theorem curvedU (C : CurvedSetup Q h h' I m lam S v φ) (T : Torsion Q ω)
    (hc : IsGreatest ((fun x => √(grd ω ω x)) '' closure Q.D) c) (Av : Axial Q v uv) (Aφ : Axial Q φ u) :
    |Q.mean uv - Q.mean u| ≤ 1 / (m * volume.real Q.D) * ∫ x in Q.D,
      (1 + c / (betaω (lam / √m) c * (lam / √m))
        * Real.exp (-(betaω (lam / √m) c * ω x / (c * (lam / √m))))) * |rC h lam v x| := by
  have hc' : ∀ x ∈ Q.D, √(grd ω ω x) ≤ c := fun x hx => hc.2 ⟨x, subset_closure hx, rfl⟩
  have hm := C.m_pos
  have a0 := Q.area_pos
  have ω1 : ContDiff ℝ 1 ω := T.smooth.of_le (by norm_num)
  have cv := C.hv.continuous
  have cφ := C.hφ.continuous
  have cr := C.r_cont
  have cG : Continuous (GG (lam / √m) c ω) := (GG_cd _ c T.smooth).continuous
  have iv := axial_int T C.hv Av
  have iφ := axial_int T C.hφ Aφ
  have W := wall_bound C T hc'
  have L := C.curved_l1
  have gn := torsion_dn T
  have e1 : (∫ x in Q.D, uv x) - ∫ x in Q.D, u x = (∫ x in Q.D, (v x - φ x)) + ∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ := by
    rw [iv, iφ, MeasureTheory.integral_sub (Q.iD cv) (Q.iD cφ)]
    have : ∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ = (∫ x, v x * Q.dn ω x ∂Q.σ) - ∫ x, φ x * Q.dn ω x ∂Q.σ := by
      rw [← MeasureTheory.integral_sub (Q.iσ cv ω1) (Q.iσ cφ ω1)]
      congr 1; funext x; ring
    rw [this]; ring
  have b1 : |∫ x in Q.D, (v x - φ x)| ≤ ∫ x in Q.D, |v x - φ x| := MeasureTheory.abs_integral_le_integral_abs
  have b2 : |∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ| ≤ ∫ x, |v x - φ x| * -Q.dn ω x ∂Q.σ := by
    refine MeasureTheory.abs_integral_le_integral_abs.trans (le_of_eq ?_)
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [gn] with x hx
    rw [abs_mul, ← abs_neg (Q.dn ω x), abs_of_nonneg hx]
  have R : ∫ x in Q.D, (1 + c / (betaω (lam / √m) c * (lam / √m))
        * Real.exp (-(betaω (lam / √m) c * ω x / (c * (lam / √m))))) * |rC h lam v x|
      = (∫ x in Q.D, |rC h lam v x|) + ∫ x in Q.D, GG (lam / √m) c ω x * |rC h lam v x| := by
    rw [← MeasureTheory.integral_add (Q.iD (by fun_prop)) (Q.iD (by fun_prop))]
    congr 1; funext x; unfold GG; ring
  rw [R]
  unfold GreenDomain.mean
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr a0), e1]
  have tri := abs_add_le (∫ x in Q.D, (v x - φ x)) (∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ)
  have big : m * |(∫ x in Q.D, (v x - φ x)) + ∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ|
      ≤ (∫ x in Q.D, |rC h lam v x|) + ∫ x in Q.D, GG (lam / √m) c ω x * |rC h lam v x| := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc _ = m * |(∫ x in Q.D, (v x - φ x)) + ∫ x, (v x - φ x) * Q.dn ω x ∂Q.σ| := by field_simp
    _ ≤ _ := big

end
end PNP
