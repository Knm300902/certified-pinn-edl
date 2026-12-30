import PnpProofs.WallIneq

/-! # The Stokes problem for one Fourier mode in `x`, and the inf–sup constant `β` -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

lemma int_add' {f g : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ y in a..b, (f y + g y) = (∫ y in a..b, f y) + ∫ y in a..b, g y :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
lemma int_sub' {f g : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ y in a..b, (f y - g y) = (∫ y in a..b, f y) - ∫ y in a..b, g y :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- A pair `(a, b)` of `C¹` functions of `y` that vanish at the walls `y = 0`, `y = H`. -/
structure Pair (H : ℝ) where
  a : ℝ → ℝ
  a' : ℝ → ℝ
  b : ℝ → ℝ
  b' : ℝ → ℝ
  da : ∀ y, HasDerivAt a (a' y) y
  db : ∀ y, HasDerivAt b (b' y) y
  ca' : Continuous a'
  cb' : Continuous b'
  a0 : a 0 = 0
  a1 : a H = 0
  b0 : b 0 = 0
  b1 : b H = 0

namespace Pair
variable {H : ℝ}

lemma ca (W : Pair H) : Continuous W.a := continuous_iff_continuousAt.mpr (fun y => (W.da y).continuousAt)
lemma cb (W : Pair H) : Continuous W.b := continuous_iff_continuousAt.mpr (fun y => (W.db y).continuousAt)

/-- Linear combination `s W + t Z`. -/
def comb (s : ℝ) (W : Pair H) (t : ℝ) (Z : Pair H) : Pair H where
  a := fun y => s * W.a y + t * Z.a y
  a' := fun y => s * W.a' y + t * Z.a' y
  b := fun y => s * W.b y + t * Z.b y
  b' := fun y => s * W.b' y + t * Z.b' y
  da := fun y => ((W.da y).const_mul s).fun_add ((Z.da y).const_mul t)
  db := fun y => ((W.db y).const_mul s).fun_add ((Z.db y).const_mul t)
  ca' := (continuous_const.mul W.ca').add (continuous_const.mul Z.ca')
  cb' := (continuous_const.mul W.cb').add (continuous_const.mul Z.cb')
  a0 := by simp [W.a0, Z.a0]
  a1 := by simp [W.a1, Z.a1]
  b0 := by simp [W.b0, Z.b0]
  b1 := by simp [W.b1, Z.b1]

/-- Dirichlet form `∫ ∇W : ∇Z` of the mode with wavenumber `k`. -/
def en (k : ℝ) (W Z : Pair H) : ℝ :=
  ∫ y in (0:ℝ)..H, (W.a' y * Z.a' y + W.b' y * Z.b' y + k ^ 2 * (W.a y * Z.a y + W.b y * Z.b y))

/-- Divergence of the mode. -/
def dv (k : ℝ) (W : Pair H) (y : ℝ) : ℝ := W.b' y - k * W.a y

lemma cdv (k : ℝ) (W : Pair H) : Continuous (dv k W) := W.cb'.sub (continuous_const.mul W.ca)

lemma en_cont (k : ℝ) (W Z : Pair H) : Continuous
    (fun y => W.a' y * Z.a' y + W.b' y * Z.b' y + k ^ 2 * (W.a y * Z.a y + W.b y * Z.b y)) :=
  ((W.ca'.mul Z.ca').add (W.cb'.mul Z.cb')).add
    (continuous_const.mul ((W.ca.mul Z.ca).add (W.cb.mul Z.cb)))

lemma en_symm (k : ℝ) (W Z : Pair H) : en k W Z = en k Z W :=
  intervalIntegral.integral_congr (fun y _ => by ring)

lemma en_comb (k s t : ℝ) (W Z Y : Pair H) : en k (comb s W t Z) Y = s * en k W Y + t * en k Z Y := by
  have c1 := en_cont k W Y
  have c2 := en_cont k Z Y
  unfold en
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← int_add' (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr (fun y _ => by simp only [comb]; ring)

lemma en_comb' (k s t : ℝ) (W Z Y : Pair H) : en k Y (comb s W t Z) = s * en k Y W + t * en k Y Z := by
  rw [en_symm, en_comb, en_symm k W, en_symm k Z]

lemma dv_comb (k s t : ℝ) (W Z : Pair H) (y : ℝ) : dv k (comb s W t Z) y = s * dv k W y + t * dv k Z y := by
  simp only [dv, comb]; ring

lemma en_nonneg (hH : 0 ≤ H) (k : ℝ) (W : Pair H) : 0 ≤ en k W W :=
  intervalIntegral.integral_nonneg hH (fun y _ => by
    nlinarith [mul_self_nonneg (W.a' y), mul_self_nonneg (W.b' y), sq_nonneg k,
      mul_nonneg (sq_nonneg k) (add_nonneg (mul_self_nonneg (W.a y)) (mul_self_nonneg (W.b y)))])

end Pair

/-- Cauchy–Schwarz from a non-negative quadratic. -/
lemma quad_cs {a b c : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ a * (t * t) + (2 * c) * t + b) : c ≤ √a * √b := by
  have hd := discrim_le_zero h
  rw [discrim] at hd
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

open Pair

section
variable {H k : ℝ}

lemma en_cs (hH : 0 ≤ H) (W Z : Pair H) : en k W Z ≤ √(en k W W) * √(en k Z Z) := by
  refine quad_cs (en_nonneg hH k W) (fun t => ?_)
  have := en_nonneg hH k (comb t W 1 Z)
  rw [en_comb, en_comb', en_comb', en_symm k Z W] at this
  linarith

/-- Weak form of `W'' - k²W = ∇_k q + R`. -/
lemma pairing (Z W : Pair H) {q q' R1 R2 : ℝ → ℝ}
    (h1 : ∀ y, HasDerivAt Z.a' (k ^ 2 * Z.a y + k * q y + R1 y) y)
    (h2 : ∀ y, HasDerivAt Z.b' (k ^ 2 * Z.b y + q' y + R2 y) y)
    (hq : ∀ y, HasDerivAt q (q' y) y) (c1 : Continuous R1) (c2 : Continuous R2) :
    en k Z W = (∫ y in (0:ℝ)..H, q y * dv k W y) - ∫ y in (0:ℝ)..H, (R1 y * W.a y + R2 y * W.b y) := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr (fun y => (hq y).continuousAt)
  have i1 : Continuous fun y => q y * dv k W y := cq.mul (cdv k W)
  have i2 : Continuous fun y => R1 y * W.a y + R2 y * W.b y := (c1.mul W.ca).add (c2.mul W.cb)
  have i3 := en_cont k Z W
  have F : ∀ y, HasDerivAt (fun y => Z.a' y * W.a y + Z.b' y * W.b y - q y * W.b y)
      ((Z.a' y * W.a' y + Z.b' y * W.b' y + k ^ 2 * (Z.a y * W.a y + Z.b y * W.b y))
        - q y * dv k W y + (R1 y * W.a y + R2 y * W.b y)) y := fun y => by
    refine HasDerivAt.congr_deriv ((((h1 y).fun_mul (W.da y)).fun_add ((h2 y).fun_mul (W.db y))).fun_sub
      ((hq y).fun_mul (W.db y))) ?_
    unfold dv; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := H) (fun y _ => F y)
    (((i3.sub i1).add i2).intervalIntegrable _ _)
  rw [W.a0, W.a1, W.b0, W.b1] at this
  have i4 : Continuous fun y => (Z.a' y * W.a' y + Z.b' y * W.b' y + k ^ 2 * (Z.a y * W.a y + Z.b y * W.b y))
      - q y * dv k W y := i3.sub i1
  rw [int_add' i4 i2, int_sub' i3 i1] at this
  unfold en
  linarith

/-- Energy estimate for one mode, given a field `W` with the same divergence. -/
lemma mode_est (hH : 0 ≤ H) (e W : Pair H) {q q' R1 R2 : ℝ → ℝ} {ρ b : ℝ}
    (h1 : ∀ y, HasDerivAt e.a' (k ^ 2 * e.a y + k * q y + R1 y) y)
    (h2 : ∀ y, HasDerivAt e.b' (k ^ 2 * e.b y + q' y + R2 y) y)
    (hq : ∀ y, HasDerivAt q (q' y) y) (c1 : Continuous R1) (c2 : Continuous R2) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ Y : Pair H, -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y) ≤ ρ * √(en k Y Y))
    (hW : ∀ y ∈ Icc 0 H, dv k W y = dv k e y) (hb : √(en k W W) ≤ b) :
    √(en k e e) ≤ ρ + 2 * b := by
  set X := √(en k e e) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := (Real.sqrt_nonneg _).trans hb
  have XX : X ^ 2 = en k e e := Real.sq_sqrt (en_nonneg hH k e)
  set Y := comb 1 e (-1) W with hY
  have p := pairing e Y h1 h2 hq c1 c2
  have z : ∫ y in (0:ℝ)..H, q y * dv k Y y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_)]
    · simp
    · rw [uIcc_of_le hH] at hy
      show q y * dv k Y y = 0
      rw [hY, dv_comb, hW y hy]; ring
  rw [z, zero_sub] at p
  have p2 : en k e Y = en k e e - en k e W := by rw [hY, en_comb']; ring
  have cs := en_cs (k := k) hH e W
  rw [← hX] at cs
  have nY : √(en k Y Y) ≤ X + b := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have cs' := en_cs (k := k) hH e (comb (-1) W 0 W)
    have e1 : en k Y Y = en k e e + 2 * en k e (comb (-1) W 0 W) + en k W W := by
      rw [hY]; simp only [en_comb, en_comb']; rw [en_symm k W e]; ring
    have e2 : en k (comb (-1) W 0 W) (comb (-1) W 0 W) = en k W W := by
      simp only [en_comb, en_comb']; ring
    rw [e2, ← hX] at cs'
    have e3 : √(en k W W) ^ 2 = en k W W := Real.sq_sqrt (en_nonneg hH k W)
    rw [e1, ← XX, ← e3]
    have := Real.sqrt_nonneg (en k W W)
    nlinarith [mul_le_mul_of_nonneg_left hb X0]
  have key : X ^ 2 ≤ X * b + ρ * (X + b) := by
    have a1 := hρ Y
    have a2 := mul_le_mul_of_nonneg_left nY hρ0
    have a3 := mul_le_mul_of_nonneg_left hb X0
    rw [XX]; linarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg X0 b0, mul_nonneg hρ0 b0, mul_pos (show 0 < X by linarith) (sub_pos.mpr hc)]

/-! ### The inf–sup constant -/

/-- `s = ½(1 - x/sinh x)` with `x = kH`. -/
def sinf (x : ℝ) : ℝ := 1 / 2 * (1 - x / Real.sinh x)

lemma sinf_pos {x : ℝ} (hx : 0 < x) : 0 < sinf x := by
  have s := Real.sinh_pos_iff.mpr hx
  have : x / Real.sinh x < 1 := (div_lt_one s).mpr (Real.self_lt_sinh_iff.mpr hx)
  unfold sinf; linarith

lemma sinf_le {x : ℝ} (hx : 0 < x) : sinf x ≤ 1 / 2 := by
  have : 0 < x / Real.sinh x := div_pos hx (Real.sinh_pos_iff.mpr hx)
  unfold sinf; linarith

/-- `x / sinh x` decreases, so the smallest wavenumber gives the smallest value. -/
lemma sinf_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sinf x ≤ sinf y := by
  have hy := hx.trans_le hxy
  have sx := Real.sinh_pos_iff.mpr hx
  have sy := Real.sinh_pos_iff.mpr hy
  have key : y / Real.sinh y ≤ x / Real.sinh x := by
    rw [div_le_div_iff₀ sy sx]
    -- `F(t) = t cosh t - sinh t ≥ 0`, hence `sinh t / t` increases
    have F : ∀ t, 0 < t → 0 ≤ t * Real.cosh t - Real.sinh t := by
      intro t ht
      have d : ∀ s, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (s * Real.sinh s) s := fun s =>
        (((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub (Real.hasDerivAt_sinh s)).congr_deriv
          (by ring)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => d s)
        ((by fun_prop : Continuous fun s : ℝ => s * Real.sinh s).intervalIntegrable _ _)
      have p : 0 ≤ ∫ s in (0:ℝ)..t, s * Real.sinh s := intervalIntegral.integral_nonneg ht.le
        (fun s hs => mul_nonneg hs.1 (Real.sinh_nonneg_iff.mpr hs.1))
      rw [this] at p; simpa using p
    have d : ∀ t ∈ uIcc x y, HasDerivAt (fun t => Real.sinh t / t)
        ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t := fun t ht => by
      rw [uIcc_of_le hxy] at ht
      exact (Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) (hx.trans_le ht.1).ne'
    have c : ContinuousOn (fun t => (Real.cosh t * t - Real.sinh t * 1) / t ^ 2) (Icc x y) :=
      ContinuousOn.div (f := fun t => Real.cosh t * t - Real.sinh t * 1) (g := fun t => t ^ 2)
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        (fun t ht => (pow_pos (hx.trans_le ht.1) 2).ne')
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable_of_Icc hxy)
    have p : 0 ≤ ∫ t in x..y, (Real.cosh t * t - Real.sinh t * 1) / t ^ 2 :=
      intervalIntegral.integral_nonneg hxy (fun t ht => by
        have := F t (hx.trans_le ht.1)
        exact div_nonneg (by linarith) (sq_nonneg _))
    rw [i] at p
    have p' : Real.sinh x / x ≤ Real.sinh y / y := by linarith
    rw [div_le_div_iff₀ hx hy] at p'
    linarith
  unfold sinf; linarith

/-- The potential field `∇(Ψ cos kx)` with `Ψ'' - k²Ψ = g`, `Ψ = Ψ' = 0` at the walls. -/
lemma potential_field (hk : 0 < k) {g : ℝ → ℝ} (cg : Continuous g)
    (o1 : ∫ y in (0:ℝ)..H, Real.exp (k * y) * g y = 0) (o2 : ∫ y in (0:ℝ)..H, Real.exp (-(k * y)) * g y = 0) :
    ∃ W : Pair H, (∀ y, dv k W y = g y) ∧ en k W W = ∫ y in (0:ℝ)..H, g y ^ 2 := by
  have ne := hk.ne'
  set P : ℝ → ℝ := fun y => ∫ t in (0:ℝ)..y, Real.exp (k * t) * g t with hP
  set M : ℝ → ℝ := fun y => ∫ t in (0:ℝ)..y, Real.exp (-(k * t)) * g t with hM
  have cP : Continuous fun t => Real.exp (k * t) * g t := by fun_prop
  have cM : Continuous fun t => Real.exp (-(k * t)) * g t := by fun_prop
  have dP : ∀ y, HasDerivAt P (Real.exp (k * y) * g y) y := fun y => cP.integral_hasStrictDerivAt 0 y |>.hasDerivAt
  have dM : ∀ y, HasDerivAt M (Real.exp (-(k * y)) * g y) y := fun y => cM.integral_hasStrictDerivAt 0 y |>.hasDerivAt
  have d1 : ∀ y, HasDerivAt (fun y => Real.exp (k * y)) (Real.exp (k * y) * k) y := fun y => (lin_deriv k y).exp
  have d2 : ∀ y, HasDerivAt (fun y => Real.exp (-(k * y))) (Real.exp (-(k * y)) * -k) y := fun y =>
    (lin_deriv k y).fun_neg.exp
  have mm : ∀ y, Real.exp (k * y) * Real.exp (-(k * y)) = 1 := fun y => by rw [← Real.exp_add]; simp
  set Ψ : ℝ → ℝ := fun y => (Real.exp (k * y) * M y - Real.exp (-(k * y)) * P y) / (2 * k) with hΨ
  set Ψ' : ℝ → ℝ := fun y => (Real.exp (k * y) * M y + Real.exp (-(k * y)) * P y) / 2 with hΨ'
  have D1 : ∀ y, HasDerivAt Ψ (Ψ' y) y := fun y => by
    refine HasDerivAt.congr_deriv ((((d1 y).fun_mul (dM y)).fun_sub ((d2 y).fun_mul (dP y))).div_const (2 * k)) ?_
    simp only [hΨ']; field_simp; ring
  have D2 : ∀ y, HasDerivAt Ψ' (k ^ 2 * Ψ y + g y) y := fun y => by
    refine HasDerivAt.congr_deriv ((((d1 y).fun_mul (dM y)).fun_add ((d2 y).fun_mul (dP y))).div_const 2) ?_
    simp only [hΨ]; field_simp
    linear_combination (2 * g y) * mm y
  have cΨ : Continuous Ψ := continuous_iff_continuousAt.mpr (fun y => (D1 y).continuousAt)
  have cΨ' : Continuous Ψ' := continuous_iff_continuousAt.mpr (fun y => (D2 y).continuousAt)
  have P0 : P 0 = 0 := by simp [hP]
  have M0 : M 0 = 0 := by simp [hM]
  have PH : P H = 0 := o1
  have MH : M H = 0 := o2
  refine ⟨⟨fun y => k * Ψ y, fun y => k * Ψ' y, Ψ', fun y => k ^ 2 * Ψ y + g y,
    fun y => (D1 y).const_mul k, D2, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [hΨ, P0, M0]
  · simp [hΨ, PH, MH]
  · simp [hΨ', P0, M0]
  · simp [hΨ', PH, MH]
  · intro y; simp only [dv]; ring
  · have F : ∀ y, HasDerivAt (fun y => 2 * k ^ 2 * (Ψ y * Ψ' y))
        (2 * k ^ 2 * (Ψ' y * Ψ' y + Ψ y * (k ^ 2 * Ψ y + g y))) y := fun y =>
      ((D1 y).fun_mul (D2 y)).const_mul _
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := H) (fun y _ => F y)
      ((by fun_prop : Continuous fun y => 2 * k ^ 2 * (Ψ' y * Ψ' y + Ψ y * (k ^ 2 * Ψ y + g y))).intervalIntegrable _ _)
    have z : 2 * k ^ 2 * (Ψ H * Ψ' H) - 2 * k ^ 2 * (Ψ 0 * Ψ' 0) = 0 := by
      simp [hΨ', P0, M0, PH, MH]
    rw [z] at i
    have : (∫ y in (0:ℝ)..H, g y ^ 2) = (∫ y in (0:ℝ)..H, g y ^ 2)
        + ∫ y in (0:ℝ)..H, 2 * k ^ 2 * (Ψ' y * Ψ' y + Ψ y * (k ^ 2 * Ψ y + g y)) := by rw [i, add_zero]
    rw [this, ← intervalIntegral.integral_add ((by fun_prop : Continuous fun y => g y ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y => 2 * k ^ 2 * (Ψ' y * Ψ' y + Ψ y * (k ^ 2 * Ψ y + g y))).intervalIntegrable _ _)]
    unfold en
    exact intervalIntegral.integral_congr (fun y _ => by ring)

end
end PNP
