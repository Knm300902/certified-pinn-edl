import PnpProofs.FourierX

/-! # Energy estimate for the Stokes error in the periodic channel -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP
open Pair

/-- Norm of a vector field, `‖(f,g)‖`. -/
def nrm2 (L H : ℝ) (f g : ℝ × ℝ → ℝ) : ℝ := √(nrmΩ L H f ^ 2 + nrmΩ L H g ^ 2)
/-- Norm of the gradient of a scalar field. -/
def grad1 (L H : ℝ) (f : ℝ × ℝ → ℝ) : ℝ := nrm2 L H (dx f) (dy f)
/-- Norm of the gradient of a vector field. -/
def grad2 (L H : ℝ) (f g : ℝ × ℝ → ℝ) : ℝ := √(grad1 L H f ^ 2 + grad1 L H g ^ 2)

lemma nrm2_sq (L H : ℝ) (f g : ℝ × ℝ → ℝ) : nrm2 L H f g ^ 2 = nrmΩ L H f ^ 2 + nrmΩ L H g ^ 2 :=
  Real.sq_sqrt (by positivity)
lemma grad2_sq (L H : ℝ) (f g : ℝ × ℝ → ℝ) : grad2 L H f g ^ 2
    = nrmΩ L H (dx f) ^ 2 + nrmΩ L H (dy f) ^ 2 + (nrmΩ L H (dx g) ^ 2 + nrmΩ L H (dy g) ^ 2) := by
  unfold grad2 grad1
  rw [Real.sq_sqrt (by positivity), nrm2_sq, nrm2_sq]

/-- The inf–sup constant of eq. (beta): `β² = ½(1 - κ/sinh κ)`, `κ = 2πH/L`. -/
def beta (L H : ℝ) : ℝ := √(1 / 2 * (1 - (2 * Real.pi * H / L) / Real.sinh (2 * Real.pi * H / L)))

/-- Summation of the mode estimates (Minkowski in `ℓ²`). -/
lemma l2_sum {x1 x2 r1 r2 p1 p2 g1 g2 : ℤ → ℝ} {L X R P G c : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hG : 0 ≤ G) (hc : 0 ≤ c) (x10 : ∀ n, 0 ≤ x1 n) (x20 : ∀ n, 0 ≤ x2 n)
    (h1 : ∀ n, x1 n ≤ r1 n + p1 n + c * g1 n) (h2 : ∀ n, x2 n ≤ r2 n + p2 n + c * g2 n)
    (sx : HasSum (fun n => x1 n ^ 2 + x2 n ^ 2) (L * X ^ 2))
    (sr : HasSum (fun n => r1 n ^ 2 + r2 n ^ 2) (L * R ^ 2))
    (sp : HasSum (fun n => p1 n ^ 2 + p2 n ^ 2) (L * P ^ 2))
    (sg : HasSum (fun n => g1 n ^ 2 + g2 n ^ 2) (L * G ^ 2)) : X ≤ R + P + c * G := by
  have fin : ∀ {u1 u2 : ℤ → ℝ} {U : ℝ}, HasSum (fun n => u1 n ^ 2 + u2 n ^ 2) (L * U ^ 2) →
      ∀ s : Finset ℤ, ∑ n ∈ s, (u1 n ^ 2 + u2 n ^ 2) ≤ L * U ^ 2 := fun h s =>
    sum_le_hasSum s (fun n _ => by positivity) h
  have cross : ∀ {u1 u2 v1 v2 : ℤ → ℝ} {U V : ℝ}, 0 ≤ U → 0 ≤ V →
      HasSum (fun n => u1 n ^ 2 + u2 n ^ 2) (L * U ^ 2) → HasSum (fun n => v1 n ^ 2 + v2 n ^ 2) (L * V ^ 2) →
      ∀ s : Finset ℤ, ∑ n ∈ s, (u1 n * v1 n + u2 n * v2 n) ≤ L * (U * V) := by
    intro u1 u2 v1 v2 U V hU hV hu hv s
    have q := quad_cs (a := L * U ^ 2) (b := L * V ^ 2) (c := ∑ n ∈ s, (u1 n * v1 n + u2 n * v2 n))
      (by positivity) (fun t => by
        have p : 0 ≤ ∑ n ∈ s, ((t * u1 n + v1 n) ^ 2 + (t * u2 n + v2 n) ^ 2) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have e : ∑ n ∈ s, ((t * u1 n + v1 n) ^ 2 + (t * u2 n + v2 n) ^ 2)
            = (t * t) * ∑ n ∈ s, (u1 n ^ 2 + u2 n ^ 2) + (2 * t) * ∑ n ∈ s, (u1 n * v1 n + u2 n * v2 n)
              + ∑ n ∈ s, (v1 n ^ 2 + v2 n ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun n _ => by ring)
        have a := mul_le_mul_of_nonneg_left (fin hu s) (mul_self_nonneg t)
        have b := fin hv s
        linarith)
    refine q.trans (le_of_eq ?_)
    rw [← Real.sqrt_mul (by positivity), show L * U ^ 2 * (L * V ^ 2) = (L * (U * V)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have T0 : 0 ≤ R + P + c * G := by positivity
  have key : L * X ^ 2 ≤ L * (R + P + c * G) ^ 2 := by
    refine le_of_tendsto' sx (fun s => ?_)
    have a : ∑ n ∈ s, (x1 n ^ 2 + x2 n ^ 2) ≤ ∑ n ∈ s, ((r1 n + p1 n + c * g1 n) ^ 2 + (r2 n + p2 n + c * g2 n) ^ 2) :=
      Finset.sum_le_sum (fun n _ => add_le_add (pow_le_pow_left₀ (x10 n) (h1 n) 2)
        (pow_le_pow_left₀ (x20 n) (h2 n) 2))
    have e : ∑ n ∈ s, ((r1 n + p1 n + c * g1 n) ^ 2 + (r2 n + p2 n + c * g2 n) ^ 2)
        = ∑ n ∈ s, (r1 n ^ 2 + r2 n ^ 2) + ∑ n ∈ s, (p1 n ^ 2 + p2 n ^ 2) + c ^ 2 * ∑ n ∈ s, (g1 n ^ 2 + g2 n ^ 2)
          + 2 * ∑ n ∈ s, (r1 n * p1 n + r2 n * p2 n) + (2 * c) * ∑ n ∈ s, (r1 n * g1 n + r2 n * g2 n)
          + (2 * c) * ∑ n ∈ s, (p1 n * g1 n + p2 n * g2 n) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    have b1 := fin sr s
    have b2 := fin sp s
    have b3 := mul_le_mul_of_nonneg_left (fin sg s) (sq_nonneg c)
    have b4 := cross hR hP sr sp s
    have b5 := mul_le_mul_of_nonneg_left (cross hR hG sr sg s) (show 0 ≤ 2 * c by positivity)
    have b6 := mul_le_mul_of_nonneg_left (cross hP hG sp sg s) (show 0 ≤ 2 * c by positivity)
    rw [e] at a
    nlinarith
  exact abs_le_of_sq_le_sq' (le_of_mul_le_mul_left key hL) T0 |>.2

/-- One Fourier mode of the error, with data `S` and a gradient-type part `Φ`. -/
lemma mode_full {H k κ ρ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (e : Pair H) {q q' S1 S2 Φ Φ' Φ'' : ℝ → ℝ}
    (hk : k = 0 ∨ κ ≤ |k| * H) (d1 : ∀ y, HasDerivAt Φ (Φ' y) y) (d2 : ∀ y, HasDerivAt Φ' (Φ'' y) y)
    (cΦ : Continuous Φ'')
    (h1 : ∀ y, HasDerivAt e.a' (k ^ 2 * e.a y + k * q y + (S1 y + (Φ'' y - k ^ 2 * Φ y))) y)
    (h2 : ∀ y, HasDerivAt e.b' (k ^ 2 * e.b y + q' y + S2 y) y)
    (hq : ∀ y, HasDerivAt q (q' y) y) (c1 : Continuous S1) (c2 : Continuous S2) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ Y : Pair H, -∫ y in (0:ℝ)..H, (S1 y * Y.a y + S2 y * Y.b y) ≤ ρ * √(en k Y Y)) :
    √(en k e e) ≤ ρ + √(∫ y in (0:ℝ)..H, (Φ' y ^ 2 + (k * Φ y) ^ 2))
      + 2 / √(sinf κ) * √(∫ y in (0:ℝ)..H, dv k e y ^ 2) := by
  have c0 : Continuous Φ := continuous_iff_continuousAt.mpr (fun y => (d1 y).continuousAt)
  have h : (k = 0 ∧ ∫ y in (0:ℝ)..H, dv k e y = 0) ∨ κ ≤ |k| * H := by
    rcases hk with rfl | hk
    · refine Or.inl ⟨rfl, ?_⟩
      have : ∫ y in (0:ℝ)..H, dv 0 e y = ∫ y in (0:ℝ)..H, e.b' y :=
        intervalIntegral.integral_congr (fun y _ => by simp [dv])
      rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => e.db y)
        (e.cb'.intervalIntegrable _ _), e.b0, e.b1, sub_self]
    · exact Or.inr hk
  obtain ⟨W, w1, w2⟩ := infsup hH hκ (cdv k e) h
  have m := mode_est hH.le e W (ρ := ρ + √(∫ y in (0:ℝ)..H, (Φ' y ^ 2 + (k * Φ y) ^ 2))) h1 h2 hq
    (by fun_prop) c2 (by positivity) (fun Y => ?_) (fun y _ => w1 y) w2
  · refine m.trans (le_of_eq (by ring))
  · have a := hρ Y
    have b := func_grad (k := k) hH d1 d2 cΦ Y
    have ca := Y.ca
    have cb := Y.cb
    have s : ∫ y in (0:ℝ)..H, ((S1 y + (Φ'' y - k ^ 2 * Φ y)) * Y.a y + S2 y * Y.b y)
        = (∫ y in (0:ℝ)..H, (S1 y * Y.a y + S2 y * Y.b y)) + ∫ y in (0:ℝ)..H, (Φ'' y - k ^ 2 * Φ y) * Y.a y := by
      rw [← int_add' (by fun_prop) (by fun_prop)]
      exact intervalIntegral.integral_congr (fun y _ => by ring)
    rw [s, neg_add, add_mul]
    exact add_le_add a b

lemma kn_cases {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (n : ℤ) : kn L n = 0 ∨ 2 * Real.pi * H / L ≤ |kn L n| * H := by
  rcases eq_or_ne n 0 with rfl | hn
  · left; simp [kn]
  · right
    have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hp := Real.pi_pos
    have : |kn L n| = 2 * Real.pi * |(n:ℝ)| / L := by
      unfold kn; rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    rw [this, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hL.le
    nlinarith [mul_pos hp hH]

section
variable {L H : ℝ} {e1 e2 π Φ : ℝ × ℝ → ℝ}

lemma sum_grad (hL : 0 < L) (hH : 0 < H) (hΦ : ContDiff ℝ 2 Φ) (pΦ : Per L Φ) :
    HasSum (fun n => √(∫ y in (0:ℝ)..H, ((-As L n (dy Φ) y) ^ 2 + (kn L n * -As L n Φ y) ^ 2)) ^ 2
      + √(∫ y in (0:ℝ)..H, ((Ac L n (dy Φ) y) ^ 2 + (kn L n * Ac L n Φ y) ^ 2)) ^ 2) (L * grad1 L H Φ ^ 2) := by
  have hL' := hL.ne'
  have Φ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have nn : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → 0 ≤ ∫ y in (0:ℝ)..H, f y := fun h =>
    intervalIntegral.integral_nonneg hH.le (fun y _ => h y)
  have cA : ∀ n {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun y => Ac L n f y ^ 2 + As L n f y ^ 2 :=
    fun n f hf => ((Ac_cont hf).pow 2).add ((As_cont hf).pow 2)
  have ssq : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → √(∫ y in (0:ℝ)..H, f y) ^ 2 = ∫ y in (0:ℝ)..H, f y := fun h =>
    Real.sq_sqrt (nn h)
  have a := (parseval hL hH (cont_dx Φ1)).add (parseval hL hH (cont_dy Φ1))
  unfold grad1
  rw [nrm2_sq]
  convert a using 1
  · funext n
    have c1 := As_cont (L := L) (n := n) hΦ.continuous
    have c2 := Ac_cont (L := L) (n := n) hΦ.continuous
    have c3 := As_cont (L := L) (n := n) (cont_dy Φ1)
    have c4 := Ac_cont (L := L) (n := n) (cont_dy Φ1)
    rw [ssq (fun y => by positivity), ssq (fun y => by positivity),
      ← int_add' (cA n (cont_dx Φ1)) (cA n (cont_dy Φ1)), ← int_add' (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    simp only [Ac_dx hL' Φ1 pΦ, As_dx hL' Φ1 pΦ]
    ring
  · ring

lemma sum_vec (hL : 0 < L) (hH : 0 < H) (c : ℝ) {f1 f2 : ℝ × ℝ → ℝ} (c1 : Continuous f1) (c2 : Continuous f2) :
    HasSum (fun n : ℤ => (c * √(∫ y in (0:ℝ)..H, (As L n f1 y ^ 2 + Ac L n f2 y ^ 2))) ^ 2
        + (c * √(∫ y in (0:ℝ)..H, (Ac L n f1 y ^ 2 + As L n f2 y ^ 2))) ^ 2) (L * (c * nrm2 L H f1 f2) ^ 2) := by
  have nn : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → 0 ≤ ∫ y in (0:ℝ)..H, f y := fun h =>
    intervalIntegral.integral_nonneg hH.le (fun y _ => h y)
  have cA : ∀ n {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun y => Ac L n f y ^ 2 + As L n f y ^ 2 :=
    fun n f hf => ((Ac_cont hf).pow 2).add ((As_cont hf).pow 2)
  have ssq : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → √(∫ y in (0:ℝ)..H, f y) ^ 2 = ∫ y in (0:ℝ)..H, f y := fun h =>
    Real.sq_sqrt (nn h)
  have a := ((parseval hL hH c1).add (parseval hL hH c2)).mul_left (c ^ 2)
  have t : c ^ 2 * (L * nrmΩ L H f1 ^ 2 + L * nrmΩ L H f2 ^ 2) = L * (c * nrm2 L H f1 f2) ^ 2 := by
    rw [mul_pow, nrm2_sq]; ring
  rw [t] at a
  refine (congrArg (fun F : ℤ → ℝ => HasSum F (L * (c * nrm2 L H f1 f2) ^ 2)) (funext fun n => ?_)).mpr a
  have k1 := As_cont (L := L) (n := n) c1
  have k2 := Ac_cont (L := L) (n := n) c1
  have k3 := As_cont (L := L) (n := n) c2
  have k4 := Ac_cont (L := L) (n := n) c2
  have u : (∫ y in (0:ℝ)..H, (As L n f1 y ^ 2 + Ac L n f2 y ^ 2)) + ∫ y in (0:ℝ)..H, (Ac L n f1 y ^ 2 + As L n f2 y ^ 2)
      = (∫ y in (0:ℝ)..H, (Ac L n f1 y ^ 2 + As L n f1 y ^ 2)) + ∫ y in (0:ℝ)..H, (Ac L n f2 y ^ 2 + As L n f2 y ^ 2) := by
    rw [← int_add' (by fun_prop) (by fun_prop), ← int_add' (by fun_prop) (by fun_prop)]
    exact intervalIntegral.integral_congr (fun y _ => by ring)
  rw [mul_pow, mul_pow, ssq (fun y => by positivity), ssq (fun y => by positivity), ← mul_add, u]

set_option maxHeartbeats 1000000 in
/-- **Energy estimate** for `-∇π + Δe = s + ΔΦ e_x`, `e = 0` on the walls, periodic.
`ρ` is either `(H/π)‖s‖` or `2‖d s‖`. -/
theorem stokes_grad (hL : 0 < L) (hH : 0 < H) (h1 : ContDiff ℝ 2 e1) (h2 : ContDiff ℝ 2 e2)
    (hπ : ContDiff ℝ 1 π) (hΦ : ContDiff ℝ 2 Φ) (p1 : Per L e1) (p2 : Per L e2) (pπ : Per L π)
    (pΦ : Per L Φ) (w1 : Wall H e1) (w2 : Wall H e2) {s1 s2 g : ℝ × ℝ → ℝ}
    (hs1 : s1 = fun p => -dx π p + lap e1 p - lap Φ p) (hs2 : s2 = fun p => -dy π p + lap e2 p)
    (hg : g = fun p => dx e1 p + dy e2 p) :
    grad2 L H e1 e2 ≤ min (H / Real.pi * nrm2 L H s1 s2)
        (2 * nrm2 L H (fun p => dist2 H p.2 * s1 p) (fun p => dist2 H p.2 * s2 p))
      + grad1 L H Φ + 2 / beta L H * nrmΩ L H g := by
  have hL' := hL.ne'
  have e11 : ContDiff ℝ 1 e1 := h1.of_le (by norm_num)
  have e21 : ContDiff ℝ 1 e2 := h2.of_le (by norm_num)
  have Φ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have cs1 : Continuous s1 := by
    rw [hs1]; exact ((cont_dx hπ).neg.add (cont_lap h1)).sub (cont_lap hΦ)
  have cs2 : Continuous s2 := by rw [hs2]; exact (cont_dy hπ).neg.add (cont_lap h2)
  have cg : Continuous g := by rw [hg]; exact (cont_dx e11).add (cont_dy e21)
  have cd : Continuous fun p : ℝ × ℝ => dist2 H p.2 := by unfold dist2; fun_prop
  have hκ : 0 < 2 * Real.pi * H / L := by have := Real.pi_pos; positivity
  have hb : beta L H = √(sinf (2 * Real.pi * H / L)) := rfl
  -- the two real systems of mode `n`
  let E1 : ℤ → Pair H := fun n => ⟨fun y => -As L n e1 y, fun y => -As L n (dy e1) y, Ac L n e2, Ac L n (dy e2),
    fun y => (As_deriv e11 y).fun_neg, Ac_deriv e21, (As_cont (cont_dy e11)).neg, Ac_cont (cont_dy e21),
    by simp [As_wall (fun x => (w1 x).1)], by simp [As_wall (fun x => (w1 x).2)],
    Ac_wall (fun x => (w2 x).1), Ac_wall (fun x => (w2 x).2)⟩
  let E2 : ℤ → Pair H := fun n => ⟨Ac L n e1, Ac L n (dy e1), As L n e2, As L n (dy e2),
    Ac_deriv e11, As_deriv e21, Ac_cont (cont_dy e11), As_cont (cont_dy e21),
    Ac_wall (fun x => (w1 x).1), Ac_wall (fun x => (w1 x).2),
    As_wall (fun x => (w2 x).1), As_wall (fun x => (w2 x).2)⟩
  -- transformed equations
  have t1 : ∀ n y, As L n s1 y = kn L n * Ac L n π y + (As L n (dy (dy e1)) y - kn L n ^ 2 * As L n e1 y)
      - (As L n (dy (dy Φ)) y - kn L n ^ 2 * As L n Φ y) := fun n y => by
    have a : As L n s1 y = As L n (fun p => lap e1 p - dx π p) y - As L n (lap Φ) y := by
      rw [← As_sub (f := fun p => lap e1 p - dx π p) ((cont_lap h1).sub (cont_dx hπ)) (cont_lap hΦ), hs1]; congr 1; funext p; ring
    rw [a, As_sub (cont_lap h1) (cont_dx hπ), As_lap hL' h1 p1, As_lap hL' hΦ pΦ, As_dx hL' hπ pπ]; ring
  have t2 : ∀ n y, Ac L n s1 y = -(kn L n * As L n π y) + (Ac L n (dy (dy e1)) y - kn L n ^ 2 * Ac L n e1 y)
      - (Ac L n (dy (dy Φ)) y - kn L n ^ 2 * Ac L n Φ y) := fun n y => by
    have a : Ac L n s1 y = Ac L n (fun p => lap e1 p - dx π p) y - Ac L n (lap Φ) y := by
      rw [← Ac_sub (f := fun p => lap e1 p - dx π p) ((cont_lap h1).sub (cont_dx hπ)) (cont_lap hΦ), hs1]; congr 1; funext p; ring
    rw [a, Ac_sub (cont_lap h1) (cont_dx hπ), Ac_lap hL' h1 p1, Ac_lap hL' hΦ pΦ, Ac_dx hL' hπ pπ]; ring
  have t3 : ∀ n y, Ac L n s2 y = (Ac L n (dy (dy e2)) y - kn L n ^ 2 * Ac L n e2 y) - Ac L n (dy π) y := fun n y => by
    rw [← Ac_lap hL' h2 p2, ← Ac_sub (cont_lap h2) (cont_dy hπ), hs2]; congr 1; funext p; ring
  have t4 : ∀ n y, As L n s2 y = (As L n (dy (dy e2)) y - kn L n ^ 2 * As L n e2 y) - As L n (dy π) y := fun n y => by
    rw [← As_lap hL' h2 p2, ← As_sub (cont_lap h2) (cont_dy hπ), hs2]; congr 1; funext p; ring
  have g1 : ∀ n y, dv (kn L n) (E1 n) y = Ac L n g y := fun n y => by
    have : Ac L n g y = Ac L n (dx e1) y + Ac L n (dy e2) y := by
      rw [← Ac_add (cont_dx e11) (cont_dy e21), hg]
    rw [this, Ac_dx hL' e11 p1]; simp only [dv, E1]; ring
  have g2 : ∀ n y, dv (kn L n) (E2 n) y = As L n g y := fun n y => by
    have : As L n g y = As L n (dx e1) y + As L n (dy e2) y := by
      rw [← As_add (cont_dx e11) (cont_dy e21), hg]
    rw [this, As_dx hL' e11 p1]; simp only [dv, E2]; ring
  -- estimate for the modes with a generic `ρ`
  have M1 : ∀ n (ρ : ℝ), 0 ≤ ρ → (∀ Y : Pair H, -∫ y in (0:ℝ)..H, (-As L n s1 y * Y.a y + Ac L n s2 y * Y.b y)
      ≤ ρ * √(en (kn L n) Y Y)) → √(en (kn L n) (E1 n) (E1 n)) ≤ ρ
        + √(∫ y in (0:ℝ)..H, ((-As L n (dy Φ) y) ^ 2 + (kn L n * -As L n Φ y) ^ 2))
        + 2 / beta L H * √(∫ y in (0:ℝ)..H, Ac L n g y ^ 2) := by
    intro n ρ hρ0 hρ
    have := mode_full hH hκ (E1 n) (q := Ac L n π) (q' := Ac L n (dy π)) (S1 := fun y => -As L n s1 y)
      (S2 := Ac L n s2) (Φ := fun y => -As L n Φ y) (Φ' := fun y => -As L n (dy Φ) y)
      (Φ'' := fun y => -As L n (dy (dy Φ)) y) (kn_cases hL hH n) (fun y => (As_deriv Φ1 y).fun_neg)
      (fun y => (As_deriv (cd1_dy hΦ) y).fun_neg) (As_cont (cont_dy (cd1_dy hΦ))).neg
      (fun y => ((As_deriv (cd1_dy h1) y).fun_neg).congr_deriv (by rw [t1]; simp only [E1]; ring))
      (fun y => (Ac_deriv (cd1_dy h2) y).congr_deriv (by rw [t3]; simp only [E1]; ring))
      (Ac_deriv hπ) (As_cont cs1).neg (Ac_cont cs2) hρ0 hρ
    simp_rw [g1] at this
    exact this
  have M2 : ∀ n (ρ : ℝ), 0 ≤ ρ → (∀ Y : Pair H, -∫ y in (0:ℝ)..H, (Ac L n s1 y * Y.a y + As L n s2 y * Y.b y)
      ≤ ρ * √(en (kn L n) Y Y)) → √(en (kn L n) (E2 n) (E2 n)) ≤ ρ
        + √(∫ y in (0:ℝ)..H, ((Ac L n (dy Φ) y) ^ 2 + (kn L n * Ac L n Φ y) ^ 2))
        + 2 / beta L H * √(∫ y in (0:ℝ)..H, As L n g y ^ 2) := by
    intro n ρ hρ0 hρ
    have := mode_full hH hκ (E2 n) (q := As L n π) (q' := As L n (dy π)) (S1 := Ac L n s1)
      (S2 := As L n s2) (Φ := Ac L n Φ) (Φ' := Ac L n (dy Φ))
      (Φ'' := Ac L n (dy (dy Φ))) (kn_cases hL hH n) (Ac_deriv Φ1)
      (Ac_deriv (cd1_dy hΦ)) (Ac_cont (cont_dy (cd1_dy hΦ)))
      (fun y => (Ac_deriv (cd1_dy h1) y).congr_deriv (by rw [t2]; simp only [E2]; ring))
      (fun y => (As_deriv (cd1_dy h2) y).congr_deriv (by rw [t4]; simp only [E2]; ring))
      (As_deriv hπ) (Ac_cont cs1) (As_cont cs2) hρ0 hρ
    simp_rw [g2] at this
    exact this
  -- Parseval sums
  have nn : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → 0 ≤ ∫ y in (0:ℝ)..H, f y := fun h =>
    intervalIntegral.integral_nonneg hH.le (fun y _ => h y)
  have cA : ∀ n {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun y => Ac L n f y ^ 2 + As L n f y ^ 2 :=
    fun n f hf => ((Ac_cont hf).pow 2).add ((As_cont hf).pow 2)
  have ssq : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → √(∫ y in (0:ℝ)..H, f y) ^ 2 = ∫ y in (0:ℝ)..H, f y := fun h =>
    Real.sq_sqrt (nn h)
  have SX : HasSum (fun n => √(en (kn L n) (E1 n) (E1 n)) ^ 2 + √(en (kn L n) (E2 n) (E2 n)) ^ 2)
      (L * grad2 L H e1 e2 ^ 2) := by
    have a := ((parseval hL hH (cont_dx e11)).add (parseval hL hH (cont_dy e11))).add
      ((parseval hL hH (cont_dx e21)).add (parseval hL hH (cont_dy e21)))
    rw [grad2_sq]
    convert a using 1
    · funext n
      rw [Real.sq_sqrt (en_nonneg hH.le _ _), Real.sq_sqrt (en_nonneg hH.le _ _),
        ← int_add' (cA n (cont_dx e11)) (cA n (cont_dy e11)), ← int_add' (cA n (cont_dx e21)) (cA n (cont_dy e21)),
        ← int_add' (f := fun y => Ac L n (dx e1) y ^ 2 + As L n (dx e1) y ^ 2 + (Ac L n (dy e1) y ^ 2 + As L n (dy e1) y ^ 2))
          (g := fun y => Ac L n (dx e2) y ^ 2 + As L n (dx e2) y ^ 2 + (Ac L n (dy e2) y ^ 2 + As L n (dy e2) y ^ 2))
          ((cA n (cont_dx e11)).add (cA n (cont_dy e11))) ((cA n (cont_dx e21)).add (cA n (cont_dy e21)))]
      unfold en
      rw [← int_add' (en_cont _ (E1 n) (E1 n)) (en_cont _ (E2 n) (E2 n))]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      simp only [Ac_dx hL' e11 p1, As_dx hL' e11 p1, Ac_dx hL' e21 p2, As_dx hL' e21 p2, E1, E2]
      ring
    · ring
  have SΦ := sum_grad hL hH hΦ pΦ
  have SG : HasSum (fun n => √(∫ y in (0:ℝ)..H, Ac L n g y ^ 2) ^ 2 + √(∫ y in (0:ℝ)..H, As L n g y ^ 2) ^ 2)
      (L * nrmΩ L H g ^ 2) := by
    convert parseval hL hH cg using 1
    funext n
    rw [ssq (fun y => sq_nonneg _), ssq (fun y => sq_nonneg _),
      ← int_add' (by have := Ac_cont (L := L) (n := n) cg; fun_prop) (by have := As_cont (L := L) (n := n) cg; fun_prop)]
  have SR := fun (c : ℝ) {f1 f2 : ℝ × ℝ → ℝ} (c1 : Continuous f1) (c2 : Continuous f2) => sum_vec hL hH c c1 c2
  have cc : 0 ≤ 2 / beta L H := by unfold beta; positivity
  have π0 := Real.pi_pos
  have fin : ∀ (R : ℝ), 0 ≤ R → ∀ r1 r2 : ℤ → ℝ, (∀ n, 0 ≤ r1 n) → (∀ n, 0 ≤ r2 n) →
      HasSum (fun n => r1 n ^ 2 + r2 n ^ 2) (L * R ^ 2) →
      (∀ n (Y : Pair H), -∫ y in (0:ℝ)..H, (-As L n s1 y * Y.a y + Ac L n s2 y * Y.b y) ≤ r1 n * √(en (kn L n) Y Y)) →
      (∀ n (Y : Pair H), -∫ y in (0:ℝ)..H, (Ac L n s1 y * Y.a y + As L n s2 y * Y.b y) ≤ r2 n * √(en (kn L n) Y Y)) →
      grad2 L H e1 e2 ≤ R + grad1 L H Φ + 2 / beta L H * nrmΩ L H g := by
    intro R hR r1 r2 r10 r20 hr a b
    exact l2_sum hL hR (Real.sqrt_nonneg _) (nrmΩ_nonneg _) cc (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (fun n => M1 n _ (r10 n) (a n)) (fun n => M2 n _ (r20 n) (b n)) SX hr SΦ SG
  rcases min_choice (H / Real.pi * nrm2 L H s1 s2)
      (2 * nrm2 L H (fun p => dist2 H p.2 * s1 p) (fun p => dist2 H p.2 * s2 p)) with h | h <;> rw [h]
  · refine fin _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) _ _ (fun n => by positivity) (fun n => by positivity)
      (SR (H / Real.pi) cs1 cs2) (fun n Y => ?_) (fun n Y => ?_)
    · have := func_poincare (k := kn L n) hH (As_cont (L := L) (n := n) cs1).neg (Ac_cont (L := L) (n := n) cs2) Y
      simpa only [Pi.neg_apply, neg_sq] using this
    · exact func_poincare (k := kn L n) hH (Ac_cont cs1) (As_cont cs2) Y
  · have dA : ∀ n (f : ℝ × ℝ → ℝ) y, Ac L n (fun p => dist2 H p.2 * f p) y = dist2 H y * Ac L n f y := by
      intro n f y; unfold Ac; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun x _ => by ring)
    have dS : ∀ n (f : ℝ × ℝ → ℝ) y, As L n (fun p => dist2 H p.2 * f p) y = dist2 H y * As L n f y := by
      intro n f y; unfold As; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun x _ => by ring)
    refine fin _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) _ _ (fun n => by positivity) (fun n => by positivity)
      (SR 2 (cd.mul cs1) (cd.mul cs2)) (fun n Y => ?_) (fun n Y => ?_)
    · have := func_hardy (k := kn L n) hH (As_cont (L := L) (n := n) cs1).neg (Ac_cont (L := L) (n := n) cs2) Y
      simpa only [Pi.neg_apply, mul_neg, neg_sq, dA, dS] using this
    · simp only [dA, dS]
      exact func_hardy (k := kn L n) hH (Ac_cont cs1) (As_cont cs2) Y

/-- Poincaré inequality on the channel for vector fields. -/
lemma poincareΩ (hL : 0 < L) (hH : 0 < H) (h1 : ContDiff ℝ 1 e1) (h2 : ContDiff ℝ 1 e2) (w1 : Wall H e1)
    (w2 : Wall H e2) : nrm2 L H e1 e2 ≤ H / Real.pi * grad2 L H e1 e2 := by
  have π0 := Real.pi_pos
  have one : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → Wall H f →
      nrmΩ L H f ^ 2 ≤ (H / Real.pi) ^ 2 * nrmΩ L H (dy f) ^ 2 := by
    intro f hf wf
    have c := hf.continuous
    have cy := cont_dy hf
    rw [nrmΩ_sq, nrmΩ_sq, fubini hL.le hH.le (f := fun p => f p ^ 2) (by fun_prop),
      fubini hL.le hH.le (f := fun p => dy f p ^ 2) (by fun_prop), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le ?_ ?_ (fun x _ =>
      poincare hH (fun y => hasDy hf x y) (by fun_prop) (wf x).1 (wf x).2)
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 H).intervalIntegrable _ _
    · exact (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 H)).intervalIntegrable _ _
  unfold nrm2
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, grad2_sq]
  have a := one h1 w1
  have b := one h2 w2
  have c := mul_nonneg (sq_nonneg (H / Real.pi)) (sq_nonneg (nrmΩ L H (dx e1)))
  have d := mul_nonneg (sq_nonneg (H / Real.pi)) (sq_nonneg (nrmΩ L H (dx e2)))
  linarith

end
end PNP
