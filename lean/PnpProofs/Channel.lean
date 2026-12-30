import PnpProofs.Plane
import PnpProofs.MeanVelocity

/-! # Heterogeneous channel: potential bounds (b2dphi) and Proposition (rate) -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Closed cell (one period, both walls). -/
abbrev cell (L H : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 H

/-- Exact potential: `λ²∇²φ = sinh φ` in the channel, `φ = ζ` on the walls, `L`-periodic. -/
structure PotSol (L H lam : ℝ) (ζ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 φ
  per : Per L φ
  bot : ∀ x, φ (x, 0) = ζ x
  top : ∀ x, φ (x, H) = ζ x
  eq : ∀ x, ∀ y ∈ Icc 0 H, lam ^ 2 * lap φ (x, y) = Real.sinh (φ (x, y))

/-- Trial potential: smooth, periodic, with the exact wall values. -/
structure PotTrial (L H : ℝ) (ζ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 φ
  per : Per L φ
  bot : ∀ x, φ (x, 0) = ζ x
  top : ∀ x, φ (x, H) = ζ x

/-- `r_PB = λ²∇²φ_θ - sinh φ_θ`. -/
def rPB (lam : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := lam ^ 2 * lap φ p - Real.sinh (φ p)

lemma cont_dx {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 f) : Continuous (dx f) :=
  (dx_cd (n := 0) (by simpa using h)).continuous
lemma cont_dy {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 f) : Continuous (dy f) :=
  (dy_cd (n := 0) (by simpa using h)).continuous
lemma cd1_dx {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dx f) := dx_cd (n := 1) (two_cd h)
lemma cd1_dy {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dy f) := dy_cd (n := 1) (two_cd h)
lemma cd2_dx {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 3 f) : ContDiff ℝ 2 (dx f) :=
  dx_cd (n := 2) (h.of_le (by norm_num))
lemma cd2_dy {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 3 f) : ContDiff ℝ 2 (dy f) :=
  dy_cd (n := 2) (h.of_le (by norm_num))
lemma cont_lap {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 f) : Continuous (lap f) :=
  (cont_dx (cd1_dx h)).add (cont_dy (cd1_dy h))
lemma cd1_lap {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 3 f) : ContDiff ℝ 1 (lap f) :=
  (cd1_dx (cd2_dx h)).add (cd1_dy (cd2_dy h))

/-- `∂ₓ` commutes with the Laplacian. -/
lemma dx_lap {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ 3 f) (p : ℝ × ℝ) : dx (lap f) p = lap (dx f) p := by
  have e := dx_add (cd1_dx (cd2_dx h)) (cd1_dy (cd2_dy h)) p
  have c2 : ContDiff ℝ 2 f := h.of_le (by norm_num)
  have e2 : dx (dy (dy f)) p = dy (dx (dy f)) p := dx_dy_comm (cd2_dy h) p
  have e3 : dx (dy f) = dy (dx f) := funext (dx_dy_comm c2)
  rw [e3] at e2
  show dx (fun p => dx (dx f) p + dy (dy f) p) p = _
  rw [e, e2]; rfl

lemma dx_comp {F F' : ℝ → ℝ} {e : ℝ × ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (he : ContDiff ℝ 1 e)
    (p : ℝ × ℝ) : dx (fun p => F (e p)) p = F' (e p) * dx e p :=
  (HasDerivAt.comp (h₂ := F) (h := fun s => e (s, p.2)) p.1 (hF _) (hasDx he p.1 p.2)).deriv
lemma dy_comp {F F' : ℝ → ℝ} {e : ℝ × ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (he : ContDiff ℝ 1 e)
    (p : ℝ × ℝ) : dy (fun p => F (e p)) p = F' (e p) * dy e p :=
  (HasDerivAt.comp (h₂ := F) (h := fun s => e (p.1, s)) p.2 (hF _) (hasDy he p.1 p.2)).deriv

/-- L¹ weight-free test function argument on the channel. -/
lemma mean_abs_le {L H lam : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) {e r q : ℝ × ℝ → ℝ} (he : ContDiff ℝ 2 e)
    (pe : Per L e) (we : Wall H e) (hr : Continuous r)
    (hq : ∀ p ∈ cell L H, 1 ≤ q p) (eq : ∀ p ∈ cell L H, lam ^ 2 * lap e p = r p + q p * e p) :
    ∫ p, |e p| ∂(μΩ L H) ≤ ∫ p, |r p| ∂(μΩ L H) := by
  have c0 := he.continuous
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ _p, (1:ℝ) ∂(μΩ L H) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact MeasureTheory.integral_nonneg (fun _ => zero_le_one)
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set ε := η / (V + 1) with hεd
  have hε : 0 < ε := by positivity
  have hj : ContDiff ℝ 1 (sgnε ε) := by
    rw [contDiff_one_iff_deriv]
    have : deriv (sgnε ε) = sgnε' ε := funext (fun t => (sgn_deriv hε t).deriv)
    exact ⟨fun t => (sgn_deriv hε t).differentiableAt, this ▸ sgn'_cont hε⟩
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hψ : ContDiff ℝ 1 (fun p => sgnε ε (e p)) := hj.comp he1
  have G := green (H := H) hL hH he hψ pe (pe.comp _) (fun x => by simp [(we x).1, (we x).2, sgn_zero])
  have ex : ∀ p, dx (fun p => sgnε ε (e p)) p = sgnε' ε (e p) * dx e p := fun p =>
    dx_comp (sgn_deriv hε) he1 p
  have ey : ∀ p, dy (fun p => sgnε ε (e p)) p = sgnε' ε (e p) * dy e p := fun p =>
    dy_comp (sgn_deriv hε) he1 p
  have neg : ∫ p, lap e p * sgnε ε (e p) ∂(μΩ L H) ≤ 0 := by
    rw [G]
    refine neg_nonpos.mpr (MeasureTheory.integral_nonneg (fun p => ?_))
    show 0 ≤ dx e p * dx (fun p => sgnε ε (e p)) p + dy e p * dy (fun p => sgnε ε (e p)) p
    rw [ex, ey]
    nlinarith [mul_nonneg (sgn'_nonneg hε (e p)) (mul_self_nonneg (dx e p)),
      mul_nonneg (sgn'_nonneg hε (e p)) (mul_self_nonneg (dy e p))]
  have cl := cont_lap he
  have cs := hψ.continuous
  have low : ∫ p, ((|e p| - ε * 1) - |r p|) ∂(μΩ L H)
      ≤ ∫ p, lam ^ 2 * (lap e p * sgnε ε (e p)) ∂(μΩ L H) := by
    refine MeasureTheory.integral_mono_ae (intΩ (by fun_prop)) (intΩ (by fun_prop)) ?_
    filter_upwards [ae_mem] with p hp
    have hp' : p ∈ cell L H := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    have a1 := mul_sgn hε (e p)
    have a2 := mul_sgn_nonneg hε (e p)
    have a3 := hq p hp'
    have a4 : -|r p| ≤ r p * sgnε ε (e p) := by
      have := neg_abs_le (r p * sgnε ε (e p))
      rw [abs_mul] at this
      nlinarith [sgn_abs_le hε (e p), abs_nonneg (r p)]
    show |e p| - ε * 1 - |r p| ≤ lam ^ 2 * (lap e p * sgnε ε (e p))
    calc |e p| - ε * 1 - |r p| ≤ q p * (e p * sgnε ε (e p)) + r p * sgnε ε (e p) := by nlinarith
      _ = (r p + q p * e p) * sgnε ε (e p) := by ring
      _ = _ := by rw [← eq p hp']; ring
  rw [MeasureTheory.integral_sub (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_sub (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hV] at low
  have : ε * (V + 1) = η := by rw [hεd]; field_simp
  nlinarith [mul_nonneg (sq_nonneg lam) (neg_nonneg.mpr neg)]

/-- Difference quotient of `sinh`. -/
def qq (a b : ℝ) : ℝ := if a = b then Real.cosh a else (Real.sinh a - Real.sinh b) / (a - b)

lemma qq_mul (a b : ℝ) : qq a b * (a - b) = Real.sinh a - Real.sinh b := by
  unfold qq
  split_ifs with h
  · rw [h]; ring
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma one_le_qq (a b : ℝ) : 1 ≤ qq a b := by
  unfold qq
  split_ifs with h
  · exact Real.one_le_cosh a
  · rcases lt_or_gt_of_ne h with h | h
    · rw [le_div_iff_of_neg (by linarith)]
      have := strong_mono ordConnected_univ Real.hasDerivAt_sinh (fun t _ => Real.one_le_cosh t)
        (mem_univ a) (mem_univ b) h.le
      linarith
    · rw [le_div_iff₀ (by linarith)]
      have := strong_mono ordConnected_univ Real.hasDerivAt_sinh (fun t _ => Real.one_le_cosh t)
        (mem_univ b) (mem_univ a) h.le
      linarith

section
variable {L H lam : ℝ} {ζ : ℝ → ℝ} {φθ φ : ℝ × ℝ → ℝ}

lemma pot_err_eq (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    ∀ x, ∀ y ∈ Icc 0 H, lam ^ 2 * lap (fun p => φθ p - φ p) (x, y)
      = rPB lam φθ (x, y) + (Real.sinh (φθ (x, y)) - Real.sinh (φ (x, y))) := by
  intro x y hy
  rw [lap_sub (T.smooth.of_le (by norm_num)) (S.smooth.of_le (by norm_num)), mul_sub, S.eq x y hy]
  unfold rPB; ring

/-- `∫|φ_θ - φ| ≤ ∫|r_PB|`. -/
lemma pot_l1 (hL : 0 < L) (hH : 0 < H) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ) :
    ∫ p, |φθ p - φ p| ∂(μΩ L H) ≤ ∫ p, |rPB lam φθ p| ∂(μΩ L H) := by
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  refine mean_abs_le (lam := lam) (q := fun p => qq (φθ p) (φ p)) hL.le hH.le (t2.sub s2)
    (T.per.sub S.per) (fun x => ⟨by simp [T.bot, S.bot], by simp [T.top, S.top]⟩) ?_
    (fun p _ => one_le_qq _ _) (fun p hp => ?_)
  · have := cont_lap t2
    have := t2.continuous
    unfold rPB; fun_prop
  · rw [qq_mul]; exact pot_err_eq T S p.1 p.2 hp.2

/-- Exact Stokes flow with the electric force `λ⁻² sinh φ e_x` (`E_x = 1`), eq. (st2d). -/
structure FlowSol (L H lam : ℝ) (φ u v π : ℝ × ℝ → ℝ) : Prop where
  su : ContDiff ℝ 2 u
  sv : ContDiff ℝ 2 v
  sp : ContDiff ℝ 1 π
  pu : Per L u
  pv : Per L v
  pp : Per L π
  wu : Wall H u
  wv : Wall H v
  momx : ∀ x, ∀ y ∈ Icc 0 H, -dx π (x, y) + lap u (x, y) = 1 / lam ^ 2 * Real.sinh (φ (x, y))
  momy : ∀ x, ∀ y ∈ Icc 0 H, -dy π (x, y) + lap v (x, y) = 0
  div : ∀ x, ∀ y ∈ Icc 0 H, dx u (x, y) + dy v (x, y) = 0

/-- **Proposition (rate), eq. (rate)**: the mean velocity is the mean of `φ - ζ`. -/
theorem rate (hL : 0 < L) (hH : 0 < H) (hl : 0 < lam) (S : PotSol L H lam ζ φ) {u v π : ℝ × ℝ → ℝ}
    (F : FlowSol L H lam φ u v π) :
    1 / (L * H) * ∫ p, u p ∂(μΩ L H) = 1 / (L * H) * ∫ p, (φ p - ζ p.1) ∂(μΩ L H) := by
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have u1 : ContDiff ℝ 1 u := F.su.of_le (by norm_num)
  have s1 : ContDiff ℝ 1 φ := s2.of_le (by norm_num)
  have hζ : ζ = fun x => φ (x, 0) := funext (fun x => (S.bot x).symm)
  have cζ : Continuous ζ := by rw [hζ]; exact s2.continuous.comp (by fun_prop)
  -- the torsion function
  set ω : ℝ × ℝ → ℝ := fun p => p.2 * (H - p.2) / 2 with hω
  have sω : ContDiff ℝ 2 ω := by rw [hω]; fun_prop
  have ω1 : ContDiff ℝ 1 ω := sω.of_le (by norm_num)
  have pω : Per L ω := fun x y => rfl
  have wω : Wall H ω := fun x => by simp [hω]
  have dxω : ∀ p, dx ω p = 0 := fun p => (hasDerivAt_const p.1 (p.2 * (H - p.2) / 2)).deriv
  have dyω : ∀ p, dy ω p = H / 2 - p.2 := fun p => by
    have : HasDerivAt (fun s : ℝ => s * (H - s) / 2) ((1 * (H - p.2) + p.2 * (-1)) / 2) p.2 :=
      ((hasDerivAt_id' p.2).fun_mul ((hasDerivAt_id' p.2).const_sub H)).div_const 2
    show deriv (fun s : ℝ => s * (H - s) / 2) p.2 = _
    rw [this.deriv]; ring
  have lapω : ∀ p, lap ω p = -1 := fun p => by
    unfold lap
    rw [show dx ω = fun _ => 0 from funext dxω, show dy ω = fun p => H / 2 - p.2 from funext dyω]
    have : dy (fun p : ℝ × ℝ => H / 2 - p.2) p = -1 := by
      show deriv (fun s : ℝ => H / 2 - s) p.2 = -1
      simp
    rw [this]; simp [dx]
  -- pressure term
  have P : ∫ p, dx (fun p => π p * ω p) p ∂(μΩ L H) = 0 :=
    int_dx hL.le hH.le (F.sp.mul ω1) (F.pp.mul pω)
  simp_rw [dx_mul F.sp ω1, dxω, mul_zero, add_zero] at P
  -- velocity term
  have U1 := green (H := H) hL.le hH.le F.su ω1 F.pu pω wω
  have U2 := green (H := H) hL.le hH.le sω u1 pω F.pu F.wu
  simp_rw [lapω] at U2
  -- potential term
  have Φ1 := green (H := H) hL.le hH.le s2 ω1 S.per pω wω
  have cφ := s2.continuous
  have cφy := cont_dy s1
  have Φ2 := int_dy (L := L) (H := H) hL.le hH.le (s1.mul (cd1_dy sω))
  simp_rw [dy_mul s1 (cd1_dy sω), dyω, S.bot, S.top] at Φ2
  have dyyω : ∀ p, dy (dy ω) p = -1 := fun p => by
    have := lapω p
    unfold lap at this
    rw [show dx ω = fun _ => 0 from funext dxω] at this
    simpa [dx] using this
  simp_rw [dyyω] at Φ2
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop))] at Φ2
  have cux := cont_dx u1
  have cuy := cont_dy u1
  have cφx := cont_dx s1
  have cu := F.su.continuous
  simp_rw [dxω, dyω, mul_zero, zero_add] at U1 Φ1
  simp_rw [dxω, dyω, zero_mul, zero_add] at U2
  -- momentum equation times ω
  have cπ := cont_dx F.sp
  have clu := cont_lap F.su
  have clφ := cont_lap s2
  have cω := sω.continuous
  have M : ∫ p, (-(dx π p * ω p) + lap u p * ω p) ∂(μΩ L H) = ∫ p, lap φ p * ω p ∂(μΩ L H) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_mem] with p hp
    have hy : p.2 ∈ Icc 0 H := Ioc_subset_Icc_self hp.2
    have h1 := F.momx p.1 p.2 hy
    have h2 := S.eq p.1 p.2 hy
    have : lap φ p = 1 / lam ^ 2 * Real.sinh (φ p) := by rw [← h2]; field_simp
    show -(dx π p * ω p) + lap u p * ω p = lap φ p * ω p
    rw [this, ← h1]; ring
  rw [MeasureTheory.integral_add (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    MeasureTheory.integral_neg, P, neg_zero, zero_add, U1, Φ1] at M
  -- wall term
  have W : ∫ p : ℝ × ℝ, ζ p.1 ∂(μΩ L H) = ∫ x in (0:ℝ)..L, H * ζ x := by
    rw [fubini hL.le hH.le (by fun_prop)]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp
  have W2 : ∫ x in (0:ℝ)..L, (ζ x * (H / 2 - H) - ζ x * (H / 2 - 0)) = -∫ x in (0:ℝ)..L, H * ζ x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [W2, ← W] at Φ2
  have c1 : ∫ p, dy u p * (H / 2 - p.2) ∂(μΩ L H) = ∫ p, (H / 2 - p.2) * dy u p ∂(μΩ L H) :=
    MeasureTheory.integral_congr_ae (ae_of_all _ (fun p => mul_comm _ _))
  have c2 : ∫ p, -1 * u p ∂(μΩ L H) = -∫ p, u p ∂(μΩ L H) := by
    rw [MeasureTheory.integral_const_mul]; ring
  have c3 : ∫ p, φ p * -1 ∂(μΩ L H) = -∫ p, φ p ∂(μΩ L H) := by
    rw [MeasureTheory.integral_mul_const]; ring
  rw [c2] at U2
  rw [c3] at Φ2
  rw [MeasureTheory.integral_sub (intΩ cφ) (intΩ (by fun_prop))]
  congr 1
  linarith

/-- **Proposition (rate), eq. (rateerr)**. -/
theorem rate_err (hL : 0 < L) (hH : 0 < H) (hl : 0 < lam) (T : PotTrial L H ζ φθ)
    (S : PotSol L H lam ζ φ) {u v π : ℝ × ℝ → ℝ} (F : FlowSol L H lam φ u v π) :
    |1 / (L * H) * ∫ p, (φθ p - ζ p.1) ∂(μΩ L H) - 1 / (L * H) * ∫ p, u p ∂(μΩ L H)|
      ≤ 1 / (L * H) * ∫ p, |rPB lam φθ p| ∂(μΩ L H) := by
  have cζ : Continuous ζ := by
    rw [show ζ = fun x => φ (x, 0) from funext (fun x => (S.bot x).symm)]
    exact S.smooth.continuous.comp (by fun_prop)
  have a := T.smooth.continuous
  have b := S.smooth.continuous
  rw [rate hL hH hl S F, ← mul_sub, ← MeasureTheory.integral_sub (intΩ (by fun_prop)) (intΩ (by fun_prop)),
    abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (pot_l1 hL hH T S)
  refine (MeasureTheory.abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1; funext p; congr 1; ring

end
end PNP
