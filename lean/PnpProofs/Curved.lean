import PnpProofs.MeanVelocity
import PnpProofs.ChannelPotential
import PnpProofs.ModeStokes

/-! # Proposition (curved): walls of any shape

**This file is conditional.** Mathlib has no surface measure, trace theorem or Green formula on `C²`
domains. The structure `GreenDomain` therefore *assumes* Green's first identity (field `green`) and the
elementary facts on the outward normal that hold for every bounded `C²` domain. Fields are assumed `C²` up
to the boundary (the paper: `H²`). Everything else in the proof of the proposition is checked. -/

open MeasureTheory Set Filter Topology

noncomputable section
namespace PNP

/-- `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

section calculus
variable {d : ℕ}

/-- `∂ᵢ f`. -/
def pd (i : Fin d) (f : Rd d → ℝ) (x : Rd d) : ℝ := fderiv ℝ f x (EuclideanSpace.single i 1)
/-- `∇f · ∇g`. -/
def grd (f g : Rd d → ℝ) (x : Rd d) : ℝ := ∑ i, pd i f x * pd i g x
/-- `∇²f`. -/
def lapE (f : Rd d → ℝ) (x : Rd d) : ℝ := ∑ i, pd i (pd i f) x

variable {f g e : Rd d → ℝ}

lemma pd_cont (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (pd i f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
lemma pd_cd (hf : ContDiff ℝ 2 f) (i : Fin d) : ContDiff ℝ 1 (pd i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
lemma lapE_cont (hf : ContDiff ℝ 2 f) : Continuous (lapE f) :=
  continuous_finsetSum _ (fun i _ => pd_cont (pd_cd hf i) i)
lemma grd_cont (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : Continuous (grd f g) :=
  continuous_finsetSum _ (fun i _ => (pd_cont hf i).mul (pd_cont hg i))

lemma hasF (hf : ContDiff ℝ 1 f) (x : Rd d) : HasFDerivAt f (fderiv ℝ f x) x :=
  (hf.differentiable (by norm_num) x).hasFDerivAt

lemma fd_sub (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x w : Rd d) :
    fderiv ℝ (fun x => f x - g x) x w = fderiv ℝ f x w - fderiv ℝ g x w := by
  rw [((hasF hf x).fun_sub (hasF hg x)).fderiv]; rfl
lemma fd_comp {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (he : ContDiff ℝ 1 e) (x w : Rd d) :
    fderiv ℝ (fun x => F (e x)) x w = F' (e x) * fderiv ℝ e x w := by
  have := (HasDerivAt.comp_hasFDerivAt (h₂ := F) x (hF (e x)) (hasF he x)).fderiv
  change fderiv ℝ (fun x => F (e x)) x = _ at this
  rw [this]; rfl
lemma fd_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x w : Rd d) :
    fderiv ℝ (fun x => f x * g x) x w = fderiv ℝ f x w * g x + f x * fderiv ℝ g x w := by
  rw [((hasF hf x).fun_mul (hasF hg x)).fderiv]
  change f x * fderiv ℝ g x w + g x * fderiv ℝ f x w = _
  ring

lemma lapE_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Rd d) :
    lapE (fun x => f x - g x) x = lapE f x - lapE g x := by
  unfold lapE
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : pd i (fun x => f x - g x) = fun x => pd i f x - pd i g x :=
    funext (fun x => fd_sub (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) x _)
  rw [this]; exact fd_sub (pd_cd hf i) (pd_cd hg i) x _

lemma grd_comp {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (he : ContDiff ℝ 1 e) (x : Rd d) :
    grd f (fun x => F (e x)) x = F' (e x) * grd f e x := by
  unfold grd; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : pd i (fun x => F (e x)) x = F' (e x) * pd i e x := fd_comp hF he x _
  rw [this]; ring
lemma grd_mul {k : Rd d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Rd d) :
    grd k (fun x => f x * g x) x = g x * grd k f x + f x * grd k g x := by
  unfold grd; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : pd i (fun x => f x * g x) x = pd i f x * g x + f x * pd i g x := fd_mul hf hg x _
  rw [this]; ring
lemma grd_symm (x : Rd d) : grd f g x = grd g f x := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
lemma grd_nonneg (x : Rd d) : 0 ≤ grd f f x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma cd_comp {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (cF : Continuous F') (he : ContDiff ℝ 1 e) :
    ContDiff ℝ 1 (fun x => F (e x)) := by
  have : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    have : deriv F = F' := funext (fun t => (hF t).deriv)
    exact ⟨fun t => (hF t).differentiableAt, this ▸ cF⟩
  exact this.comp he
end calculus

lemma apply_meas {d : ℕ} {F : Rd d → (Rd d →L[ℝ] ℝ)} (hF : Continuous F) {n : Rd d → Rd d}
    (hn : Measurable n) : Measurable fun x => F x (n x) := by
  have e : ∀ x, F x (n x) = ∑ i, (n x) i * F x (EuclideanSpace.single i 1) := by
    intro x
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (n x)
    conv_lhs => rw [← h]
    simp
  simp_rw [e]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have a : Measurable fun x => (n x) i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hn
  have b : Continuous fun x => F x (EuclideanSpace.single i 1) := hF.clm_apply continuous_const
  exact a.mul b.measurable

/-- A bounded domain together with its surface measure `σ` and outward normal `n`, for which Green's first
identity holds. For a bounded `C²` domain all fields are classical theorems; `green` is **assumed** here
because Mathlib does not contain it. -/
structure GreenDomain (d : ℕ) where
  D : Set (Rd d)
  isOpen : IsOpen D
  bounded : Bornology.IsBounded D
  nonempty : D.Nonempty
  σ : Measure (Rd d)
  finite : IsFiniteMeasure σ
  supp : ∀ᵐ x ∂σ, x ∈ frontier D
  n : Rd d → Rd d
  n_meas : Measurable n
  n_unit : ∀ x, ‖n x‖ ≤ 1
  outward : ∀ᵐ x ∂σ, ∀ᶠ t in 𝓝[>] (0:ℝ), x - t • n x ∈ D
  green : ∀ u w : Rd d → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 1 w →
    ∫ x in D, (lapE u x * w x + grd u w x) = ∫ x, w x * fderiv ℝ u x (n x) ∂σ

namespace GreenDomain
variable {d : ℕ} (Q : GreenDomain d) {f g e : Rd d → ℝ}

/-- Normal derivative. -/
def dn (f : Rd d → ℝ) (x : Rd d) : ℝ := fderiv ℝ f x (Q.n x)
/-- `L²(D)` norm. -/
def nrmD (f : Rd d → ℝ) : ℝ := √(∫ x in Q.D, f x ^ 2)
/-- `‖∇f‖`. -/
def gradD (f : Rd d → ℝ) : ℝ := √(∫ x in Q.D, grd f f x)

instance : IsFiniteMeasure (volume.restrict Q.D) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Q.bounded.measure_lt_top⟩
instance : IsFiniteMeasure Q.σ := Q.finite

lemma ae_D : ∀ᵐ x ∂(volume.restrict Q.D), x ∈ Q.D := ae_restrict_mem Q.isOpen.measurableSet

lemma cpt : IsCompact (closure Q.D) := Q.bounded.isCompact_closure

lemma iD (hf : Continuous f) : Integrable f (volume.restrict Q.D) := by
  obtain ⟨C, hC⟩ := Q.cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [Q.ae_D] with x hx using hC x (subset_closure hx)

lemma dn_meas (hf : ContDiff ℝ 1 f) : Measurable (Q.dn f) := by
  have hF : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  exact apply_meas hF Q.n_meas

/-- Continuous functions times a normal derivative are integrable on the boundary. -/
lemma iσ (hg : Continuous g) (hf : ContDiff ℝ 1 f) : Integrable (fun x => g x * Q.dn f x) Q.σ := by
  obtain ⟨C, hC⟩ := Q.cpt.exists_bound_of_continuousOn hg.continuousOn
  have cf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨M, hM⟩ := Q.cpt.exists_bound_of_continuousOn cf.continuousOn
  have ms : Measurable fun x => g x * Q.dn f x := hg.measurable.mul (Q.dn_meas hf)
  have b : ∀ᵐ x ∂Q.σ, ‖g x * Q.dn f x‖ ≤ C * M := by
    filter_upwards [Q.supp] with x hx
    have h := frontier_subset_closure hx
    have a : ‖Q.dn f x‖ ≤ ‖fderiv ℝ f x‖ * ‖Q.n x‖ := (fderiv ℝ f x).le_opNorm (Q.n x)
    have b : ‖fderiv ℝ f x‖ * ‖Q.n x‖ ≤ ‖fderiv ℝ f x‖ := mul_le_of_le_one_right (norm_nonneg _) (Q.n_unit x)
    rw [norm_mul]
    exact mul_le_mul (hC x h) ((a.trans b).trans (hM x h)) (norm_nonneg _) ((norm_nonneg _).trans (hC x h))
  exact Integrable.of_bound ms.aestronglyMeasurable (C * M) b

lemma green' (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ x in Q.D, lapE f x * g x) + ∫ x in Q.D, grd f g x = ∫ x, g x * Q.dn f x ∂Q.σ := by
  have c : Continuous fun x => lapE f x * g x := (lapE_cont hf).mul hg.continuous
  rw [← MeasureTheory.integral_add (Q.iD c) (Q.iD (grd_cont (hf.of_le (by norm_num)) hg))]
  exact Q.green f g hf hg

lemma nrmD_nonneg (f : Rd d → ℝ) : 0 ≤ Q.nrmD f := Real.sqrt_nonneg _
lemma nrmD_sq (f : Rd d → ℝ) : Q.nrmD f ^ 2 = ∫ x in Q.D, f x ^ 2 :=
  Real.sq_sqrt (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))

lemma csD (hf : Continuous f) (hg : Continuous g) : ∫ x in Q.D, f x * g x ≤ Q.nrmD f * Q.nrmD g := by
  refine quad_cs (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)) (fun t => ?_)
  have h0 : 0 ≤ ∫ x in Q.D, (t * f x + g x) ^ 2 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have e : ∀ x, (t * f x + g x) ^ 2 = (t * t) * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := fun x => by ring
  simp_rw [e] at h0
  rw [MeasureTheory.integral_add (Q.iD (by fun_prop)) (Q.iD (by fun_prop)),
    MeasureTheory.integral_add (Q.iD (by fun_prop)) (Q.iD (by fun_prop)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h0
  linarith

/-- Testing with a monotone function of `e` when `∂ₙe = 0`. -/
lemma test_mono {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (cF : Continuous F') (he : ContDiff ℝ 2 e)
    (h0 : ∀ᵐ x ∂Q.σ, Q.dn e x = 0) :
    ∫ x in Q.D, lapE e x * F (e x) = -∫ x in Q.D, F' (e x) * grd e e x := by
  have e1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have G := Q.green' he (cd_comp hF cF e1)
  have z : ∫ x, F (e x) * Q.dn e x ∂Q.σ = 0 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0:ℝ)) (by filter_upwards [h0] with x hx; rw [hx, mul_zero])]
    simp
  rw [z] at G
  simp_rw [grd_comp hF e1] at G
  linarith

end GreenDomain

/-- Setting of the first part of the proposition: `λ²∇²φ* = h(φ*)`, `λ∂ₙφ* = S = λ∂ₙv` on the wall, where
`S` may vary along the wall. -/
structure CurvedSetup {d : ℕ} (Q : GreenDomain d) (h h' : ℝ → ℝ) (I : Set ℝ) (m lam : ℝ) (S v φ : Rd d → ℝ) : Prop where
  lam_pos : 0 < lam
  m_pos : 0 < m
  ival : I.OrdConnected
  deriv : ∀ t, HasDerivAt h (h' t) t
  cont : Continuous h'
  lower : ∀ t ∈ I, m ≤ h' t
  hv : ContDiff ℝ 2 v
  hφ : ContDiff ℝ 2 φ
  vI : ∀ x ∈ Q.D, v x ∈ I
  φI : ∀ x ∈ Q.D, φ x ∈ I
  eq : ∀ x ∈ Q.D, lam ^ 2 * lapE φ x = h (φ x)
  bφ : ∀ᵐ x ∂Q.σ, lam * Q.dn φ x = S x
  bv : ∀ᵐ x ∂Q.σ, lam * Q.dn v x = S x

/-- `r = λ²∇²v - h(v)`. -/
def rC {d : ℕ} (h : ℝ → ℝ) (lam : ℝ) (v : Rd d → ℝ) (x : Rd d) : ℝ := lam ^ 2 * lapE v x - h (v x)

namespace CurvedSetup
variable {d : ℕ} {Q : GreenDomain d} {h h' : ℝ → ℝ} {I : Set ℝ} {m lam : ℝ} {S v φ : Rd d → ℝ}

lemma h_cont (C : CurvedSetup Q h h' I m lam S v φ) : Continuous h :=
  continuous_iff_continuousAt.mpr (fun t => (C.deriv t).continuousAt)
lemma e2 (C : CurvedSetup Q h h' I m lam S v φ) : ContDiff ℝ 2 (fun x => v x - φ x) := C.hv.sub C.hφ
lemma r_cont (C : CurvedSetup Q h h' I m lam S v φ) : Continuous (rC h lam v) :=
  (continuous_const.mul (lapE_cont C.hv)).sub (C.h_cont.comp C.hv.continuous)

lemma bdry (C : CurvedSetup Q h h' I m lam S v φ) : ∀ᵐ x ∂Q.σ, Q.dn (fun x => v x - φ x) x = 0 := by
  filter_upwards [C.bφ, C.bv] with x a b
  have : Q.dn (fun x => v x - φ x) x = Q.dn v x - Q.dn φ x :=
    fd_sub (C.hv.of_le (by norm_num)) (C.hφ.of_le (by norm_num)) x _
  rw [this]
  have := C.lam_pos.ne'
  exact (mul_right_injective₀ this) (by simp only [mul_sub, a, b, sub_self, mul_zero])

lemma err (C : CurvedSetup Q h h' I m lam S v φ) : ∀ x ∈ Q.D,
    lam ^ 2 * lapE (fun x => v x - φ x) x = rC h lam v x + (h (v x) - h (φ x)) := fun x hx => by
  rw [lapE_sub C.hv C.hφ, mul_sub, C.eq x hx]; unfold rC; ring

/-- `(h(v) - h(φ)) F ≥ m (v - φ) F` when `F` has the sign of `v - φ`. -/
lemma mono_mul (C : CurvedSetup Q h h' I m lam S v φ) {x : Rd d} (hx : x ∈ Q.D) {F : ℝ}
    (hF : 0 ≤ (v x - φ x) * F) (hz : v x - φ x = 0 → F = 0) :
    m * ((v x - φ x) * F) ≤ (h (v x) - h (φ x)) * F := by
  rcases lt_trichotomy (φ x) (v x) with l | l | l
  · have := strong_mono C.ival C.deriv C.lower (C.φI x hx) (C.vI x hx) l.le
    have F0 : 0 ≤ F := nonneg_of_mul_nonneg_right hF (by linarith)
    nlinarith
  · rw [hz (by linarith)]; simp
  · have := strong_mono C.ival C.deriv C.lower (C.vI x hx) (C.φI x hx) l.le
    have F0 : F ≤ 0 := by by_contra hc; push Not at hc; nlinarith
    nlinarith

lemma energy (C : CurvedSetup Q h h' I m lam S v φ) :
    lam ^ 2 * Q.gradD (fun x => v x - φ x) ^ 2 + m * Q.nrmD (fun x => v x - φ x) ^ 2
      ≤ Q.nrmD (rC h lam v) * Q.nrmD (fun x => v x - φ x) := by
  have T := Q.test_mono (F := fun t => t) (F' := fun _ => 1) hasDerivAt_id' continuous_const C.e2 C.bdry
  simp only [one_mul] at T
  have cr := C.r_cont
  have ce := C.e2.continuous
  have cl := lapE_cont C.e2
  have gr : Q.gradD (fun x => v x - φ x) ^ 2 = ∫ x in Q.D, grd (fun x => v x - φ x) (fun x => v x - φ x) x :=
    Real.sq_sqrt (MeasureTheory.integral_nonneg (fun x => grd_nonneg x))
  have low : ∫ x in Q.D, (rC h lam v x * (v x - φ x) + m * (v x - φ x) ^ 2)
      ≤ ∫ x in Q.D, lam ^ 2 * (lapE (fun x => v x - φ x) x * (v x - φ x)) := by
    refine MeasureTheory.integral_mono_ae (Q.iD (by fun_prop)) (Q.iD (by fun_prop)) ?_
    filter_upwards [Q.ae_D] with x hx
    have a := C.mono_mul hx (F := v x - φ x) (mul_self_nonneg _) id
    have b := C.err x hx
    show rC h lam v x * (v x - φ x) + m * (v x - φ x) ^ 2 ≤ lam ^ 2 * (lapE (fun x => v x - φ x) x * (v x - φ x))
    rw [← mul_assoc, b]; nlinarith
  rw [MeasureTheory.integral_const_mul, T, ← gr,
    MeasureTheory.integral_add (Q.iD (by fun_prop)) (Q.iD (by fun_prop)), MeasureTheory.integral_const_mul,
    ← Q.nrmD_sq] at low
  have cs := Q.csD (f := fun x => -rC h lam v x) (g := fun x => v x - φ x) (by fun_prop) (by fun_prop)
  have n : Q.nrmD (fun x => -rC h lam v x) = Q.nrmD (rC h lam v) := by simp [GreenDomain.nrmD]
  have i : ∫ x in Q.D, -rC h lam v x * (v x - φ x) = -∫ x in Q.D, rC h lam v x * (v x - φ x) := by
    rw [← MeasureTheory.integral_neg]; congr 1; funext x; ring
  rw [n, i] at cs
  linarith

/-- **Eq. (curved), first bound** (conditional on Green's identity). -/
theorem curved_l2 (C : CurvedSetup Q h h' I m lam S v φ) :
    Q.nrmD (fun x => v x - φ x) ≤ Q.nrmD (rC h lam v) / m := by
  have E := C.energy
  have hm := C.m_pos
  have r0 := Q.nrmD_nonneg (rC h lam v)
  rw [le_div_iff₀ hm]
  rcases (Q.nrmD_nonneg (fun x => v x - φ x)).eq_or_lt with z | z
  · rw [← z, zero_mul]; exact r0
  · have : Q.nrmD (fun x => v x - φ x) * m * Q.nrmD (fun x => v x - φ x)
        ≤ Q.nrmD (rC h lam v) * Q.nrmD (fun x => v x - φ x) := by
      nlinarith [mul_nonneg (sq_nonneg lam) (sq_nonneg (Q.gradD (fun x => v x - φ x)))]
    exact le_of_mul_le_mul_right this z

/-- **Eq. (curved), third bound** (conditional on Green's identity). -/
theorem curved_grad (C : CurvedSetup Q h h' I m lam S v φ) :
    lam * Q.gradD (fun x => v x - φ x) ≤ Q.nrmD (rC h lam v) / (2 * √m) := by
  have E := C.energy
  have hm := C.m_pos
  have sm : 0 < √m := Real.sqrt_pos.mpr hm
  have sq : √m ^ 2 = m := Real.sq_sqrt hm.le
  have r0 := Q.nrmD_nonneg (rC h lam v)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [div_pow, mul_pow, mul_pow, sq, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Q.nrmD (rC h lam v) - 2 * m * Q.nrmD (fun x => v x - φ x))]

/-- **Eq. (curved), second bound** (conditional on Green's identity); `R` is any bound of `|r|` in `D`. -/
theorem curved_sup (C : CurvedSetup Q h h' I m lam S v φ) {R : ℝ} (hR : ∀ᵐ x ∂(volume.restrict Q.D), |rC h lam v x| ≤ R) :
    ∀ x ∈ Q.D, |v x - φ x| ≤ R / m := by
  have hm := C.m_pos
  have cr := C.r_cont
  have ce := C.e2.continuous
  have cl := lapE_cont C.e2
  have h1 := one_pos (α := ℝ)
  have one : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Q.D, s * (v x - φ x) ≤ R / m := by
    intro s hs
    have dF : ∀ t, HasDerivAt (fun t => pp 1 (s * t - R / m)) (pp' 1 (s * t - R / m) * s) t := fun t =>
      HasDerivAt.comp (h₂ := pp 1) t (pp_deriv h1 _) ((lin_deriv s t).sub_const (R / m))
    have cF' : Continuous (fun t => pp' 1 (s * t - R / m) * s) :=
      ((pp'_cont h1).comp (by fun_prop)).mul continuous_const
    have T := Q.test_mono dF cF' C.e2 C.bdry
    have cp : Continuous fun x => pp 1 (s * (v x - φ x) - R / m) := (pp_cont h1).comp (by fun_prop)
    have neg : s * ∫ x in Q.D, lapE (fun x => v x - φ x) x * pp 1 (s * (v x - φ x) - R / m) ≤ 0 := by
      rw [T, mul_neg, ← MeasureTheory.integral_const_mul]
      refine neg_nonpos.mpr (MeasureTheory.integral_nonneg (fun x => ?_))
      show 0 ≤ s * (pp' 1 (s * (v x - φ x) - R / m) * s * grd (fun x => v x - φ x) (fun x => v x - φ x) x)
      have a : 0 ≤ pp' 1 (s * (v x - φ x) - R / m) := pp'_nonneg h1 _
      have b := grd_nonneg (f := fun x => v x - φ x) x
      have : s * (pp' 1 (s * (v x - φ x) - R / m) * s * grd (fun x => v x - φ x) (fun x => v x - φ x) x)
        = s ^ 2 * (pp' 1 (s * (v x - φ x) - R / m) * grd (fun x => v x - φ x) (fun x => v x - φ x) x) := by ring
      rw [this]; positivity
    have low : ∫ x in Q.D, m * pp 1 (s * (v x - φ x) - R / m) ^ 2
        ≤ ∫ x in Q.D, (lam ^ 2 * s) * (lapE (fun x => v x - φ x) x * pp 1 (s * (v x - φ x) - R / m)) := by
      refine MeasureTheory.integral_mono_ae (Q.iD (continuous_const.mul (cp.pow 2))) (Q.iD (by fun_prop)) ?_
      filter_upwards [Q.ae_D, hR] with x hx hr
      show m * pp 1 (s * (v x - φ x) - R / m) ^ 2
        ≤ (lam ^ 2 * s) * (lapE (fun x => v x - φ x) x * pp 1 (s * (v x - φ x) - R / m))
      rcases le_or_gt (s * (v x - φ x) - R / m) 0 with l | l
      · simp [pp_of_nonpos l]
      · have a1 := pp_sq_le h1 (s * (v x - φ x) - R / m)
        have a2 := pp_nonneg h1 (s * (v x - φ x) - R / m)
        have R0 : 0 ≤ R := (abs_nonneg _).trans hr
        have q0 : 0 ≤ R / m := by positivity
        have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have a3 := C.mono_mul hx (F := s) (by nlinarith) (fun z => by rw [z] at l; linarith)
        have a4 := C.err x hx
        have a5 := abs_le.mp hr
        have a6 : m * (s * (v x - φ x) - R / m) ≤ lam ^ 2 * s * lapE (fun x => v x - φ x) x := by
          have b1 : lam ^ 2 * s * lapE (fun x => v x - φ x) x = s * rC h lam v x + (h (v x) - h (φ x)) * s := by
            linear_combination s * a4
          have b2 : m * (R / m) = R := by field_simp
          rw [b1, mul_sub, b2]
          rcases hs with rfl | rfl <;> linarith [a5.1, a5.2]
        nlinarith [mul_le_mul_of_nonneg_right a6 a2]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at low
    have z : ∫ x in Q.D, pp 1 (s * (v x - φ x) - R / m) ^ 2 = 0 := by
      refine le_antisymm ?_ (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))
      nlinarith [mul_nonneg (sq_nonneg lam) (neg_nonneg.mpr neg)]
    rw [MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (Q.iD (cp.pow 2))] at z
    -- a.e. on an open set, hence everywhere by continuity
    have ae : ∀ᵐ x ∂(volume.restrict Q.D), s * (v x - φ x) - R / m ≤ 0 := by
      filter_upwards [z] with x hx; exact pp_eq_zero h1 (by simpa using hx)
    intro x hx
    by_contra hc
    push Not at hc
    have op : IsOpen (Q.D ∩ {x | R / m < s * (v x - φ x)}) :=
      Q.isOpen.inter (isOpen_lt continuous_const (by fun_prop))
    have pos := op.measure_pos volume ⟨x, hx, hc⟩
    rw [ae_restrict_iff' Q.isOpen.measurableSet] at ae
    refine pos.ne' (measure_mono_null (fun y hy => ?_) ae)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
    exact ⟨hy.1, by have := hy.2; simp only [mem_ofPred_eq] at this; linarith⟩
  intro x hx
  exact abs_le.mpr ⟨by linarith [one (-1) (Or.inr rfl) x hx], by linarith [one 1 (Or.inl rfl) x hx]⟩

/-- `m ∫|v - φ*| ≤ ∫|r|`. -/
lemma curved_l1 (C : CurvedSetup Q h h' I m lam S v φ) :
    m * ∫ x in Q.D, |v x - φ x| ≤ ∫ x in Q.D, |rC h lam v x| := by
  have hm := C.m_pos
  have cr := C.r_cont
  have ce := C.e2.continuous
  have cl := lapE_cont C.e2
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ _x in Q.D, (1:ℝ) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact MeasureTheory.integral_nonneg (fun _ => zero_le_one)
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set ε := η / (m * V + 1) with hεd
  have hε : 0 < ε := by positivity
  have T := Q.test_mono (sgn_deriv hε) (sgn'_cont hε) C.e2 C.bdry
  have cs : Continuous fun x => sgnε ε (v x - φ x) := (sgn_cont hε).comp (by fun_prop)
  have neg : ∫ x in Q.D, lapE (fun x => v x - φ x) x * sgnε ε (v x - φ x) ≤ 0 := by
    rw [T]; exact neg_nonpos.mpr (MeasureTheory.integral_nonneg (fun x => mul_nonneg (sgn'_nonneg hε _) (grd_nonneg x)))
  have low : ∫ x in Q.D, ((m * |v x - φ x| - m * ε * 1) - |rC h lam v x|)
      ≤ ∫ x in Q.D, lam ^ 2 * (lapE (fun x => v x - φ x) x * sgnε ε (v x - φ x)) := by
    refine MeasureTheory.integral_mono_ae (Q.iD (by fun_prop)) (Q.iD (by fun_prop)) ?_
    filter_upwards [Q.ae_D] with x hx
    have a1 := mul_sgn hε (v x - φ x)
    have a2 := C.mono_mul hx (mul_sgn_nonneg hε (v x - φ x)) (fun z => by rw [z, sgn_zero])
    have a4 : -|rC h lam v x| ≤ rC h lam v x * sgnε ε (v x - φ x) := by
      have := neg_abs_le (rC h lam v x * sgnε ε (v x - φ x))
      rw [abs_mul] at this
      nlinarith [sgn_abs_le hε (v x - φ x), abs_nonneg (rC h lam v x)]
    have b := C.err x hx
    show m * |v x - φ x| - m * ε * 1 - |rC h lam v x| ≤ lam ^ 2 * (lapE (fun x => v x - φ x) x * sgnε ε (v x - φ x))
    rw [← mul_assoc, b]; nlinarith
  rw [MeasureTheory.integral_sub (Q.iD (by fun_prop)) (Q.iD (by fun_prop)),
    MeasureTheory.integral_sub (Q.iD (by fun_prop)) (Q.iD (by fun_prop)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hV] at low
  have : ε * (m * V + 1) = η := by rw [hεd]; field_simp
  nlinarith [mul_nonneg (sq_nonneg lam) (neg_nonneg.mpr neg)]

end CurvedSetup
end PNP
