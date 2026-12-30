import PnpProofs.OneField

/-! # Calculus on the periodic channel `[0,L] × [0,H]` for smooth fields -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Partial derivatives of `f(x,y)`. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (s, p.2)) p.1
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (p.1, s)) p.2
/-- Laplacian. -/
def lap (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dx (dx f) p + dy (dy f) p

/-- `L`-periodicity in `x`. -/
def Per (L : ℝ) (f : ℝ × ℝ → ℝ) : Prop := ∀ x y, f (x + L, y) = f (x, y)

/-- Lebesgue measure on the channel cell. -/
def μΩ (L H : ℝ) : Measure (ℝ × ℝ) := volume.restrict (Ioc 0 L ×ˢ Ioc 0 H)

/-- `L²(Ω)` norm. -/
def nrmΩ (L H : ℝ) (f : ℝ × ℝ → ℝ) : ℝ := √(∫ p, f p ^ 2 ∂(μΩ L H))

section partials
variable {f g : ℝ × ℝ → ℝ} {n : ℕ∞}

lemma two_cd (h : ContDiff ℝ 2 f) : ContDiff ℝ (((1:ℕ∞) : WithTop ℕ∞) + 1) f := by
  have e : (((1:ℕ∞) : WithTop ℕ∞) + 1) = 2 := one_add_one_eq_two
  rw [e]; exact h

lemma dx_eq (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) : dx f p = fderiv ℝ f p (1, 0) := by
  have h := (hf.differentiable (by norm_num) p).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, p.2)) ((1:ℝ), (0:ℝ)) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h hl).deriv

lemma dy_eq (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) : dy f p = fderiv ℝ f p (0, 1) := by
  have h := (hf.differentiable (by norm_num) p).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (p.1, s)) ((0:ℝ), (1:ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h hl).deriv

lemma hasDx (hf : ContDiff ℝ 1 f) (x y : ℝ) : HasDerivAt (fun s => f (s, y)) (dx f (x, y)) x := by
  have : Differentiable ℝ (fun s => f (s, y)) :=
    (hf.differentiable (by norm_num)).comp (by fun_prop)
  exact (this x).hasDerivAt

lemma hasDy (hf : ContDiff ℝ 1 f) (x y : ℝ) : HasDerivAt (fun s => f (x, s)) (dy f (x, y)) y := by
  have : Differentiable ℝ (fun s => f (x, s)) :=
    (hf.differentiable (by norm_num)).comp (by fun_prop)
  exact (this y).hasDerivAt

lemma dx_cd (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (dx f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have : dx f = fun p => fderiv ℝ f p (1, 0) := funext (dx_eq h1)
  rw [this]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma dy_cd (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (dy f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have : dy f = fun p => fderiv ℝ f p (0, 1) := funext (dy_eq h1)
  rw [this]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- Mixed partial derivatives commute. -/
lemma dx_dy_comm (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) : dx (dy f) p = dy (dx f) p := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hy : ContDiff ℝ 1 (dy f) := dy_cd (n := 1) (two_cd hf)
  have hx : ContDiff ℝ 1 (dx f) := dx_cd (n := 1) (two_cd hf)
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    (hd.differentiable (by norm_num) p).hasFDerivAt
  rw [dx_eq hy, dy_eq hx]
  have e1 : dy f = fun p => fderiv ℝ f p (0, 1) := funext (dy_eq h1)
  have e2 : dx f = fun p => fderiv ℝ f p (1, 0) := funext (dx_eq h1)
  rw [e1, e2, (hdd.clm_apply (hasFDerivAt_const _ _)).fderiv,
    (hdd.clm_apply (hasFDerivAt_const _ _)).fderiv]
  have := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  simpa using this (1, 0) (0, 1)

lemma dx_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dx (fun p => f p + g p) p = dx f p + dx g p := ((hasDx hf p.1 p.2).add (hasDx hg p.1 p.2)).deriv
lemma dy_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dy (fun p => f p + g p) p = dy f p + dy g p := ((hasDy hf p.1 p.2).add (hasDy hg p.1 p.2)).deriv
lemma dx_sub (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dx (fun p => f p - g p) p = dx f p - dx g p := ((hasDx hf p.1 p.2).sub (hasDx hg p.1 p.2)).deriv
lemma dy_sub (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dy (fun p => f p - g p) p = dy f p - dy g p := ((hasDy hf p.1 p.2).sub (hasDy hg p.1 p.2)).deriv
lemma dx_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dx (fun p => f p * g p) p = dx f p * g p + f p * dx g p :=
  ((hasDx hf p.1 p.2).mul (hasDx hg p.1 p.2)).deriv
lemma dy_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    dy (fun p => f p * g p) p = dy f p * g p + f p * dy g p :=
  ((hasDy hf p.1 p.2).mul (hasDy hg p.1 p.2)).deriv

lemma lap_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    lap (fun p => f p - g p) p = lap f p - lap g p := by
  have f1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have g1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hf' : ContDiff ℝ (((1:ℕ∞) : WithTop ℕ∞) + 1) f := two_cd hf
  have hg' : ContDiff ℝ (((1:ℕ∞) : WithTop ℕ∞) + 1) g := two_cd hg
  unfold lap
  rw [show dx (fun p => f p - g p) = fun p => dx f p - dx g p from funext (dx_sub f1 g1),
    show dy (fun p => f p - g p) = fun p => dy f p - dy g p from funext (dy_sub f1 g1),
    dx_sub (dx_cd (n := 1) hf') (dx_cd (n := 1) hg'), dy_sub (dy_cd (n := 1) hf') (dy_cd (n := 1) hg')]
  ring

end partials

section per
variable {L : ℝ} {f g : ℝ × ℝ → ℝ}

lemma Per.dx (h : Per L f) : Per L (dx f) := by
  intro x y
  show deriv (fun s => f (s, y)) (x + L) = deriv (fun s => f (s, y)) x
  rw [← deriv_comp_add_const (fun s => f (s, y)) L x]
  congr 1; funext s; exact h s y

lemma Per.dy (h : Per L f) : Per L (dy f) := by
  intro x y
  show deriv (fun s => f (x + L, s)) y = deriv (fun s => f (x, s)) y
  congr 1; funext s; exact h x s

lemma Per.sub (h : Per L f) (k : Per L g) : Per L (fun p => f p - g p) := fun x y => by
  show f _ - g _ = f _ - g _; rw [h, k]
lemma Per.add (h : Per L f) (k : Per L g) : Per L (fun p => f p + g p) := fun x y => by
  show f _ + g _ = f _ + g _; rw [h, k]
lemma Per.mul (h : Per L f) (k : Per L g) : Per L (fun p => f p * g p) := fun x y => by
  show f _ * g _ = f _ * g _; rw [h, k]
lemma Per.comp (h : Per L f) (F : ℝ → ℝ) : Per L (fun p => F (f p)) := fun x y => by
  show F (f _) = F (f _); rw [h]

/-- `f` vanishes on both walls. -/
def Wall (H : ℝ) (f : ℝ × ℝ → ℝ) : Prop := ∀ x, f (x, 0) = 0 ∧ f (x, H) = 0

end per

section integral
variable {L H : ℝ} {f g : ℝ × ℝ → ℝ}

instance : IsFiniteMeasure (μΩ L H) := by
  unfold μΩ
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (by simp)

lemma ae_mem : ∀ᵐ p ∂(μΩ L H), p ∈ Ioc 0 L ×ˢ Ioc 0 H :=
  ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

lemma memΩ (hf : Continuous f) : MemLp f 2 (μΩ L H) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 L ×ˢ Icc 0 H)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem] with p hp
  exact hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

lemma intΩ (hf : Continuous f) : Integrable f (μΩ L H) := (memΩ hf).integrable (by norm_num)

/-- Fubini on the cell. -/
lemma fubini (hL : 0 ≤ L) (hH : 0 ≤ H) (hf : Continuous f) :
    ∫ p, f p ∂(μΩ L H) = ∫ x in (0:ℝ)..L, ∫ y in (0:ℝ)..H, f (x, y) := by
  have hi := intΩ (L := L) (H := H) hf
  unfold μΩ at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le hL]
  simp_rw [intervalIntegral.integral_of_le hH]

lemma fubini' (hL : 0 ≤ L) (hH : 0 ≤ H) (hf : Continuous f) :
    ∫ p, f p ∂(μΩ L H) = ∫ y in (0:ℝ)..H, ∫ x in (0:ℝ)..L, f (x, y) := by
  have hi := intΩ (L := L) (H := H) hf
  unfold μΩ at hi ⊢
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  rw [MeasureTheory.integral_prod_symm f hi, intervalIntegral.integral_of_le hH]
  simp_rw [intervalIntegral.integral_of_le hL]

lemma int_dx (hL : 0 ≤ L) (hH : 0 ≤ H) (hf : ContDiff ℝ 1 f) (hp : Per L f) :
    ∫ p, dx f p ∂(μΩ L H) = 0 := by
  have c : Continuous (dx f) := (dx_cd (n := 0) (by simpa using hf)).continuous
  rw [fubini' hL hH c]
  have : ∀ y, ∫ x in (0:ℝ)..L, dx f (x, y) = 0 := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDx hf x y)
      ((c.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).intervalIntegrable _ _)]
    have := hp 0 y
    rw [zero_add] at this
    rw [this, sub_self]
  simp [this]

lemma int_dy (hL : 0 ≤ L) (hH : 0 ≤ H) (hf : ContDiff ℝ 1 f) :
    ∫ p, dy f p ∂(μΩ L H) = ∫ x in (0:ℝ)..L, (f (x, H) - f (x, 0)) := by
  have c : Continuous (dy f) := (dy_cd (n := 0) (by simpa using hf)).continuous
  rw [fubini hL hH c]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDy hf x y)
      ((c.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _)

lemma nrmΩ_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ nrmΩ L H f := Real.sqrt_nonneg _
lemma nrmΩ_sq (f : ℝ × ℝ → ℝ) : nrmΩ L H f ^ 2 = ∫ p, f p ^ 2 ∂(μΩ L H) :=
  Real.sq_sqrt (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))

/-- Cauchy–Schwarz. -/
lemma csΩ (hf : Continuous f) (hg : Continuous g) :
    ∫ p, f p * g p ∂(μΩ L H) ≤ nrmΩ L H f * nrmΩ L H g := by
  set a := ∫ p, f p ^ 2 ∂(μΩ L H)
  set b := ∫ p, g p ^ 2 ∂(μΩ L H)
  set c := ∫ p, f p * g p ∂(μΩ L H)
  have key : ∀ t : ℝ, 0 ≤ a * (t * t) + (2 * c) * t + b := by
    intro t
    have h0 : 0 ≤ ∫ p, (t * f p + g p) ^ 2 ∂(μΩ L H) :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have : ∫ p, (t * f p + g p) ^ 2 ∂(μΩ L H) = a * (t * t) + (2 * c) * t + b := by
      have e : ∀ p, (t * f p + g p) ^ 2 = (t * t) * f p ^ 2 + (2 * t) * (f p * g p) + g p ^ 2 := by
        intro x; ring
      simp_rw [e]
      rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
        MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have : c ^ 2 ≤ a * b := by nlinarith
  calc c ≤ |c| := le_abs_self _
    _ = √(c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
    _ ≤ √(a * b) := Real.sqrt_le_sqrt this
    _ = _ := Real.sqrt_mul (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)) _

lemma nrmΩ_mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ Icc 0 L ×ˢ Icc 0 H, |f p| ≤ g p) : nrmΩ L H f ≤ nrmΩ L H g := by
  refine Real.sqrt_le_sqrt (MeasureTheory.integral_mono_ae (intΩ (by fun_prop)) (intΩ (by fun_prop)) ?_)
  filter_upwards [ae_mem] with p hp
  have hx := h p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  exact sq_le_sq' (by linarith [neg_abs_le (f p)]) ((le_abs_self _).trans hx)

lemma nrmΩ_abs (f : ℝ × ℝ → ℝ) : nrmΩ L H (fun p => |f p|) = nrmΩ L H f := by simp [nrmΩ]
lemma nrmΩ_neg (f : ℝ × ℝ → ℝ) : nrmΩ L H (fun p => -f p) = nrmΩ L H f := by simp [nrmΩ]

lemma nrmΩ_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) : nrmΩ L H (fun p => c * f p) = |c| * nrmΩ L H f := by
  unfold nrmΩ
  simp_rw [mul_pow]
  rw [MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma nrmΩ_add_le (hf : Continuous f) (hg : Continuous g) :
    nrmΩ L H (fun p => f p + g p) ≤ nrmΩ L H f + nrmΩ L H g := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (nrmΩ_nonneg _) (nrmΩ_nonneg _), ?_⟩
  have e : ∀ p, (f p + g p) ^ 2 = f p ^ 2 + 2 * (f p * g p) + g p ^ 2 := by intro x; ring
  simp_rw [e]
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_const_mul, ← nrmΩ_sq, ← nrmΩ_sq]
  nlinarith [csΩ (L := L) (H := H) hf hg]

/-- Green's identity: `∫ Δf g = -∫ ∇f·∇g` for periodic `f`, `g` with `g = 0` on the walls. -/
lemma green (hL : 0 ≤ L) (hH : 0 ≤ H) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (pf : Per L f) (pg : Per L g) (wg : Wall H g) :
    ∫ p, lap f p * g p ∂(μΩ L H) = -∫ p, (dx f p * dx g p + dy f p * dy g p) ∂(μΩ L H) := by
  have hf' : ContDiff ℝ (((1:ℕ∞) : WithTop ℕ∞) + 1) f := two_cd hf
  have cx : ContDiff ℝ 1 (dx f) := dx_cd (n := 1) hf'
  have cy : ContDiff ℝ 1 (dy f) := dy_cd (n := 1) hf'
  have cxx : Continuous (dx (dx f)) := (dx_cd (n := 0) (by simpa using cx)).continuous
  have cyy : Continuous (dy (dy f)) := (dy_cd (n := 0) (by simpa using cy)).continuous
  have gx : Continuous (dx g) := (dx_cd (n := 0) (by simpa using hg)).continuous
  have gy : Continuous (dy g) := (dy_cd (n := 0) (by simpa using hg)).continuous
  have g0 := hg.continuous
  have x0 := cx.continuous
  have y0 := cy.continuous
  have A := int_dx (L := L) (H := H) hL hH (cx.mul hg) (pf.dx.mul pg)
  have B := int_dy (L := L) (H := H) hL hH (cy.mul hg)
  simp only [(wg _).1, (wg _).2, mul_zero, sub_self, intervalIntegral.integral_zero] at B
  simp_rw [dx_mul cx hg] at A
  simp_rw [dy_mul cy hg] at B
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop))] at A B
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop))]
  have : ∀ p, lap f p * g p = dx (dx f) p * g p + dy (dy f) p * g p := fun p => by
    unfold lap; ring
  simp_rw [this]
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop))]
  linarith

end integral
end PNP
