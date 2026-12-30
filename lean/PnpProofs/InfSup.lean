import PnpProofs.ModeStokes

/-! # Inf–sup constant of the periodic channel, eq. (beta), and the residual functional, mode by mode -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP
open Pair

section
variable {H k : ℝ}

/-- `cosh k(y - H/2)`, `sinh k(y - H/2)`. -/
def kc (H k y : ℝ) : ℝ := Real.cosh (k * (y - H / 2))
def ks (H k y : ℝ) : ℝ := Real.sinh (k * (y - H / 2))

lemma d_arg (H k y : ℝ) : HasDerivAt (fun y => k * (y - H / 2)) k y :=
  (((hasDerivAt_id' y).sub_const (H / 2)).const_mul k).congr_deriv (by ring)
lemma kc_d (H k y : ℝ) : HasDerivAt (kc H k) (k * ks H k y) y :=
  ((d_arg H k y).cosh).congr_deriv (by unfold ks; ring)
lemma ks_d (H k y : ℝ) : HasDerivAt (ks H k) (k * kc H k y) y :=
  ((d_arg H k y).sinh).congr_deriv (by unfold kc; ring)
lemma kc_c (H k : ℝ) : Continuous (kc H k) := by unfold kc; fun_prop
lemma ks_c (H k : ℝ) : Continuous (ks H k) := by unfold ks; fun_prop

/-- `½(ȳ sinh kȳ - α cosh kȳ)` and its derivative. -/
def zA (H k α y : ℝ) : ℝ := 1 / 2 * ((y - H / 2) * ks H k y - α * kc H k y)
def zA' (H k α y : ℝ) : ℝ := 1 / 2 * (ks H k y + k * (y - H / 2) * kc H k y - α * (k * ks H k y))
/-- `½(ȳ cosh kȳ - α sinh kȳ)` and its derivative. -/
def zB (H k α y : ℝ) : ℝ := 1 / 2 * ((y - H / 2) * kc H k y - α * ks H k y)
def zB' (H k α y : ℝ) : ℝ := 1 / 2 * (kc H k y + k * (y - H / 2) * ks H k y - α * (k * kc H k y))

lemma d_y (H y : ℝ) : HasDerivAt (fun y => y - H / 2) 1 y := (hasDerivAt_id' y).sub_const (H / 2)

lemma zA_d (H k α y : ℝ) : HasDerivAt (zA H k α) (zA' H k α y) y := by
  refine HasDerivAt.congr_deriv ((((d_y H y).fun_mul (ks_d H k y)).fun_sub
    ((kc_d H k y).const_mul α)).const_mul (1 / 2)) ?_
  unfold zA'; ring
lemma zB_d (H k α y : ℝ) : HasDerivAt (zB H k α) (zB' H k α y) y := by
  refine HasDerivAt.congr_deriv ((((d_y H y).fun_mul (kc_d H k y)).fun_sub
    ((ks_d H k y).const_mul α)).const_mul (1 / 2)) ?_
  unfold zB'; ring
lemma zA'_d (H k α y : ℝ) : HasDerivAt (zA' H k α) (k ^ 2 * zA H k α y + k * kc H k y) y := by
  refine HasDerivAt.congr_deriv ((((ks_d H k y).fun_add (((d_y H y).const_mul k).fun_mul (kc_d H k y))).fun_sub
    (((ks_d H k y).const_mul k).const_mul α)).const_mul (1 / 2)) ?_
  unfold zA; ring
lemma zB'_d (H k α y : ℝ) : HasDerivAt (zB' H k α) (k ^ 2 * zB H k α y + k * ks H k y) y := by
  refine HasDerivAt.congr_deriv ((((kc_d H k y).fun_add (((d_y H y).const_mul k).fun_mul (ks_d H k y))).fun_sub
    (((kc_d H k y).const_mul k).const_mul α)).const_mul (1 / 2)) ?_
  unfold zB; ring
lemma zA'_c (H k α : ℝ) : Continuous (zA' H k α) := continuous_iff_continuousAt.mpr (fun y => (zA'_d H k α y).continuousAt)
lemma zB'_c (H k α : ℝ) : Continuous (zB' H k α) := continuous_iff_continuousAt.mpr (fun y => (zB'_d H k α y).continuousAt)

/-- `a tanh(ka)`, `a coth(ka)` with `a = H/2`. -/
def αT (H k : ℝ) : ℝ := H / 2 * (Real.sinh (k * (H / 2)) / Real.cosh (k * (H / 2)))
def αC (H k : ℝ) : ℝ := H / 2 * (Real.cosh (k * (H / 2)) / Real.sinh (k * (H / 2)))

lemma sh_pos (hk : 0 < k) (hH : 0 < H) : 0 < Real.sinh (k * (H / 2)) := Real.sinh_pos_iff.mpr (by positivity)

lemma zA_wall : zA H k (αT H k) 0 = 0 ∧ zA H k (αT H k) H = 0 := by
  have c := (Real.cosh_pos (k * (H / 2))).ne'
  have e0 : k * (0 - H / 2) = -(k * (H / 2)) := by ring
  have e1 : k * (H - H / 2) = k * (H / 2) := by ring
  unfold zA kc ks αT
  rw [e0, e1, Real.sinh_neg, Real.cosh_neg]
  constructor <;> field_simp <;> ring
lemma zB_wall (hk : 0 < k) (hH : 0 < H) : zB H k (αC H k) 0 = 0 ∧ zB H k (αC H k) H = 0 := by
  have c := (sh_pos hk hH).ne'
  have e0 : k * (0 - H / 2) = -(k * (H / 2)) := by ring
  have e1 : k * (H - H / 2) = k * (H / 2) := by ring
  unfold zB kc ks αC
  rw [e0, e1, Real.sinh_neg, Real.cosh_neg]
  constructor <;> field_simp <;> ring

/-- Eigenfields of the proof: pressure `cosh kȳ` and pressure `sinh kȳ`. -/
def Zc (hk : 0 < k) (hH : 0 < H) : Pair H :=
  ⟨_, _, _, _, zA_d H k (αT H k), zB_d H k (αC H k), zA'_c _ _ _, zB'_c _ _ _,
    zA_wall.1, zA_wall.2, (zB_wall hk hH).1, (zB_wall hk hH).2⟩
def Zs (hk : 0 < k) (hH : 0 < H) : Pair H :=
  ⟨_, _, _, _, zB_d H k (αC H k), zA_d H k (αT H k), zB'_c _ _ _, zA'_c _ _ _,
    (zB_wall hk hH).1, (zB_wall hk hH).2, zA_wall.1, zA_wall.2⟩

lemma alpha_diff (hk : 0 < k) (hH : 0 < H) : k * (αC H k - αT H k) = k * H / Real.sinh (k * H) := by
  have s := (sh_pos hk hH).ne'
  have c := (Real.cosh_pos (k * (H / 2))).ne'
  have e : Real.sinh (k * H) = 2 * Real.sinh (k * (H / 2)) * Real.cosh (k * (H / 2)) := by
    rw [← Real.sinh_two_mul]; congr 1; ring
  rw [e]; unfold αC αT
  field_simp
  have := Real.cosh_sq (k * (H / 2))
  have e2 : k * (H / 2) = k * H / 2 := by ring
  rw [e2] at this
  nlinarith

lemma dv_Zc (hk : 0 < k) (hH : 0 < H) (y : ℝ) : dv k (Zc hk hH) y = sinf (k * H) * kc H k y := by
  have := alpha_diff hk hH
  unfold sinf; rw [← this]
  simp only [dv, Zc, zB', zA]; ring
/-- `s₊ = ½(1 + kH/sinh kH)`. -/
def ssup (x : ℝ) : ℝ := 1 / 2 * (1 + x / Real.sinh x)
lemma dv_Zs (hk : 0 < k) (hH : 0 < H) (y : ℝ) : dv k (Zs hk hH) y = ssup (k * H) * ks H k y := by
  have := alpha_diff hk hH
  unfold ssup; rw [← this]
  simp only [dv, Zs, zA', zB]; ring

lemma en_Zc (hk : 0 < k) (hH : 0 < H) (W : Pair H) :
    en k (Zc hk hH) W = ∫ y in (0:ℝ)..H, kc H k y * dv k W y := by
  have := pairing (k := k) (Zc hk hH) W (q := kc H k) (q' := fun y => k * ks H k y) (R1 := fun _ => 0)
    (R2 := fun _ => 0) (fun y => (zA'_d H k _ y).congr_deriv (by simp [Zc]))
    (fun y => (zB'_d H k _ y).congr_deriv (by simp [Zc])) (kc_d H k) continuous_const continuous_const
  simpa using this
lemma en_Zs (hk : 0 < k) (hH : 0 < H) (W : Pair H) :
    en k (Zs hk hH) W = ∫ y in (0:ℝ)..H, ks H k y * dv k W y := by
  have := pairing (k := k) (Zs hk hH) W (q := ks H k) (q' := fun y => k * kc H k y) (R1 := fun _ => 0)
    (R2 := fun _ => 0) (fun y => (zB'_d H k _ y).congr_deriv (by simp [Zs]))
    (fun y => (zA'_d H k _ y).congr_deriv (by simp [Zs])) (ks_d H k) continuous_const continuous_const
  simpa using this

/-- `cosh kȳ` and `sinh kȳ` are orthogonal. -/
lemma cs_orth (hk : 0 < k) : ∫ y in (0:ℝ)..H, kc H k y * ks H k y = 0 := by
  have c1 := kc_c H k
  have c2 := ks_c H k
  have d : ∀ y, HasDerivAt (fun y => ks H k y ^ 2 / (2 * k)) (kc H k y * ks H k y) y := fun y => by
    refine HasDerivAt.congr_deriv (((ks_d H k y).fun_pow 2).div_const (2 * k)) ?_
    have := hk.ne'
    push_cast; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
    ((c1.mul c2).intervalIntegrable _ _)]
  have e0 : ks H k 0 = -ks H k H := by
    unfold ks; rw [← Real.sinh_neg]; congr 1; ring
  rw [e0]; ring

lemma kc_pos (hH : 0 < H) : 0 < ∫ y in (0:ℝ)..H, kc H k y * kc H k y := by
  have c := kc_c H k
  refine intervalIntegral.intervalIntegral_pos_of_pos ((c.mul c).intervalIntegrable _ _) (fun y => ?_) hH
  exact mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
lemma ks_pos (hk : 0 < k) (hH : 0 < H) : 0 < ∫ y in (0:ℝ)..H, ks H k y * ks H k y := by
  have c := ks_c H k
  refine intervalIntegral.integral_pos hH (c.mul c).continuousOn (fun y _ => mul_self_nonneg _)
    ⟨H, right_mem_Icc.mpr hH.le, ?_⟩
  have : 0 < ks H k H := Real.sinh_pos_iff.mpr (by nlinarith [mul_pos hk hH])
  positivity

/-- **Inf–sup inequality for `k > 0`**: every continuous `g` is the divergence of a field with
energy at most `‖g‖²/s`, `s = ½(1 - kH/sinh kH)`. -/
lemma infsup_pos (hk : 0 < k) (hH : 0 < H) {g : ℝ → ℝ} (cg : Continuous g) :
    ∃ W : Pair H, (∀ y, dv k W y = g y) ∧ en k W W ≤ (∫ y in (0:ℝ)..H, g y ^ 2) / sinf (k * H) := by
  have cc := kc_c H k
  have cs := ks_c H k
  have hx : 0 < k * H := mul_pos hk hH
  have s0 := sinf_pos hx
  have s1 := sinf_le hx
  have p0 : 1 / 2 ≤ ssup (k * H) := by
    have : 0 < k * H / Real.sinh (k * H) := div_pos hx (Real.sinh_pos_iff.mpr hx)
    unfold ssup; linarith
  have p1 : 0 < ssup (k * H) := by linarith
  set C := ∫ y in (0:ℝ)..H, kc H k y * kc H k y with hC
  set S := ∫ y in (0:ℝ)..H, ks H k y * ks H k y with hS
  have C0 : 0 < C := kc_pos hH
  have S0 : 0 < S := ks_pos hk hH
  have O : ∫ y in (0:ℝ)..H, kc H k y * ks H k y = 0 := cs_orth hk
  set α := (∫ y in (0:ℝ)..H, kc H k y * g y) / C with hα
  set γ := (∫ y in (0:ℝ)..H, ks H k y * g y) / S with hγ
  have eα : ∫ y in (0:ℝ)..H, kc H k y * g y = α * C := by rw [hα]; field_simp
  have eγ : ∫ y in (0:ℝ)..H, ks H k y * g y = γ * S := by rw [hγ]; field_simp
  set f : ℝ → ℝ := fun y => g y - α * kc H k y - γ * ks H k y with hf
  have cf : Continuous f := by simp only [hf]; fun_prop
  have fc : ∫ y in (0:ℝ)..H, kc H k y * f y = 0 := by
    have : ∫ y in (0:ℝ)..H, kc H k y * f y
        = ∫ y in (0:ℝ)..H, (kc H k y * g y - α * (kc H k y * kc H k y) - γ * (kc H k y * ks H k y)) :=
      intervalIntegral.integral_congr (fun y _ => by simp only [hf]; ring)
    rw [this, int_sub' (by fun_prop) (by fun_prop), int_sub' (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, O, eα, ← hC]; ring
  have fs : ∫ y in (0:ℝ)..H, ks H k y * f y = 0 := by
    have : ∫ y in (0:ℝ)..H, ks H k y * f y
        = ∫ y in (0:ℝ)..H, (ks H k y * g y - α * (kc H k y * ks H k y) - γ * (ks H k y * ks H k y)) :=
      intervalIntegral.integral_congr (fun y _ => by simp only [hf]; ring)
    rw [this, int_sub' (by fun_prop) (by fun_prop), int_sub' (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, O, eγ, ← hS]; ring
  -- orthogonality to the exponentials
  have o1 : ∫ y in (0:ℝ)..H, Real.exp (k * y) * f y = 0 := by
    have : ∫ y in (0:ℝ)..H, Real.exp (k * y) * f y
        = ∫ y in (0:ℝ)..H, (Real.exp (k * (H / 2)) * (kc H k y * f y) + Real.exp (k * (H / 2)) * (ks H k y * f y)) := by
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      have e : Real.exp (k * y) = Real.exp (k * (H / 2)) * (kc H k y + ks H k y) := by
        unfold kc ks; rw [Real.cosh_add_sinh, ← Real.exp_add]; congr 1; ring
      show Real.exp (k * y) * f y = _
      rw [e]; ring
    rw [this, int_add' (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, fc, fs]; ring
  have o2 : ∫ y in (0:ℝ)..H, Real.exp (-(k * y)) * f y = 0 := by
    have : ∫ y in (0:ℝ)..H, Real.exp (-(k * y)) * f y
        = ∫ y in (0:ℝ)..H, (Real.exp (-(k * (H / 2))) * (kc H k y * f y) - Real.exp (-(k * (H / 2))) * (ks H k y * f y)) := by
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      have e : Real.exp (-(k * y)) = Real.exp (-(k * (H / 2))) * (kc H k y - ks H k y) := by
        unfold kc ks; rw [Real.cosh_sub_sinh, ← Real.exp_add]; congr 1; ring
      show Real.exp (-(k * y)) * f y = _
      rw [e]; ring
    rw [this, int_sub' (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, fc, fs]; ring
  obtain ⟨V, hV, eV⟩ := potential_field hk cf o1 o2
  -- `‖g‖²` splits
  have G : ∫ y in (0:ℝ)..H, g y ^ 2 = (∫ y in (0:ℝ)..H, f y ^ 2) + α ^ 2 * C + γ ^ 2 * S := by
    have : ∫ y in (0:ℝ)..H, g y ^ 2 = ∫ y in (0:ℝ)..H, (f y ^ 2 + α ^ 2 * (kc H k y * kc H k y)
        + γ ^ 2 * (ks H k y * ks H k y) + (2 * α) * (kc H k y * f y) + (2 * γ) * (ks H k y * f y)
        + (2 * α * γ) * (kc H k y * ks H k y)) :=
      intervalIntegral.integral_congr (fun y _ => by simp only [hf]; ring)
    rw [this, int_add' (by fun_prop) (by fun_prop), int_add' (by fun_prop) (by fun_prop),
      int_add' (by fun_prop) (by fun_prop), int_add' (by fun_prop) (by fun_prop),
      int_add' (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul]
    rw [O, fc, fs, ← hC, ← hS]; ring
  set Z := comb (α / sinf (k * H)) (Zc hk hH) (γ / ssup (k * H)) (Zs hk hH) with hZ
  refine ⟨comb 1 V 1 Z, fun y => ?_, ?_⟩
  · rw [dv_comb, hZ, dv_comb, hV, dv_Zc, dv_Zs]
    simp only [hf]; field_simp; ring
  · have cV : en k (Zc hk hH) V = 0 := by rw [en_Zc]; simp_rw [hV]; exact fc
    have sV : en k (Zs hk hH) V = 0 := by rw [en_Zs]; simp_rw [hV]; exact fs
    have cc' : en k (Zc hk hH) (Zc hk hH) = sinf (k * H) * C := by
      rw [en_Zc, hC, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun y _ => by simp only [dv_Zc]; ring)
    have ss' : en k (Zs hk hH) (Zs hk hH) = ssup (k * H) * S := by
      rw [en_Zs, hS, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun y _ => by simp only [dv_Zs]; ring)
    have cs' : en k (Zc hk hH) (Zs hk hH) = 0 := by
      have : en k (Zc hk hH) (Zs hk hH) = ssup (k * H) * ∫ y in (0:ℝ)..H, kc H k y * ks H k y := by
        rw [en_Zc, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun y _ => by simp only [dv_Zs]; ring)
      rw [this, O, mul_zero]
    have F0 : 0 ≤ ∫ y in (0:ℝ)..H, f y ^ 2 := intervalIntegral.integral_nonneg hH.le (fun _ _ => sq_nonneg _)
    have tot : en k (comb 1 V 1 Z) (comb 1 V 1 Z) = (∫ y in (0:ℝ)..H, f y ^ 2)
        + α ^ 2 * C / sinf (k * H) + γ ^ 2 * S / ssup (k * H) := by
      rw [hZ]
      simp only [en_comb, en_comb']
      rw [en_symm k V (Zc hk hH), en_symm k V (Zs hk hH), en_symm k (Zs hk hH) (Zc hk hH), cV, sV, cs',
        cc', ss', eV]
      field_simp; ring
    rw [tot, G, add_div, add_div]
    have q1 : (∫ y in (0:ℝ)..H, f y ^ 2) ≤ (∫ y in (0:ℝ)..H, f y ^ 2) / sinf (k * H) := by
      rw [le_div_iff₀ s0]; nlinarith
    have q2 : γ ^ 2 * S / ssup (k * H) ≤ γ ^ 2 * S / sinf (k * H) :=
      div_le_div_of_nonneg_left (by positivity) s0 (by linarith)
    linarith

/-- Admissible modes: `k = 0` with mean-free `g`, or `|k| H ≥ κ`. -/
lemma infsup {κ : ℝ} (hH : 0 < H) (hκ : 0 < κ) {g : ℝ → ℝ} (cg : Continuous g)
    (h : (k = 0 ∧ ∫ y in (0:ℝ)..H, g y = 0) ∨ κ ≤ |k| * H) :
    ∃ W : Pair H, (∀ y, dv k W y = g y) ∧
      √(en k W W) ≤ √(∫ y in (0:ℝ)..H, g y ^ 2) / √(sinf κ) := by
  have G0 : 0 ≤ ∫ y in (0:ℝ)..H, g y ^ 2 := intervalIntegral.integral_nonneg hH.le (fun _ _ => sq_nonneg _)
  have s0 := sinf_pos hκ
  suffices ∃ W : Pair H, (∀ y, dv k W y = g y) ∧ en k W W ≤ (∫ y in (0:ℝ)..H, g y ^ 2) / sinf κ by
    obtain ⟨W, a, b⟩ := this
    exact ⟨W, a, by rw [← Real.sqrt_div G0]; exact Real.sqrt_le_sqrt b⟩
  rcases h with ⟨rfl, h⟩ | h
  · refine ⟨⟨fun _ => 0, fun _ => 0, fun y => ∫ t in (0:ℝ)..y, g t, g, fun y => hasDerivAt_const y 0,
      fun y => (cg.integral_hasStrictDerivAt 0 y).hasDerivAt, continuous_const, cg, rfl, rfl, by simp, h⟩, ?_, ?_⟩
    · intro y; simp [dv]
    · have : ∀ W : Pair H, W.a' = (fun _ => 0) → W.b' = g → en 0 W W = ∫ y in (0:ℝ)..H, g y ^ 2 := by
        intro W h1 h2
        unfold en; rw [h1, h2]
        exact intervalIntegral.integral_congr (fun y _ => by ring)
      rw [this _ rfl rfl, le_div_iff₀ s0]
      nlinarith [sinf_le hκ]
  · have mono : ∀ x, κ ≤ x → (∫ y in (0:ℝ)..H, g y ^ 2) / sinf x ≤ (∫ y in (0:ℝ)..H, g y ^ 2) / sinf κ :=
      fun x hx => div_le_div_of_nonneg_left G0 s0 (sinf_mono hκ hx)
    rcases lt_trichotomy k 0 with hk | hk | hk
    · obtain ⟨W, a, b⟩ := infsup_pos (H := H) (neg_pos.mpr hk) hH cg
      rw [abs_of_neg hk] at h
      refine ⟨⟨fun y => -W.a y, fun y => -W.a' y, W.b, W.b', fun y => (W.da y).fun_neg, W.db, W.ca'.neg, W.cb',
        by simp [W.a0], by simp [W.a1], W.b0, W.b1⟩, fun y => ?_, ?_⟩
      · rw [← a y]; simp only [dv]; ring
      · refine le_trans (le_of_eq ?_) (b.trans (mono _ h))
        exact intervalIntegral.integral_congr (fun y _ => by simp only []; ring)
    · rw [hk, abs_zero, zero_mul] at h; linarith
    · obtain ⟨W, a, b⟩ := infsup_pos (H := H) hk hH cg
      rw [abs_of_pos hk] at h
      exact ⟨W, a, b.trans (mono _ h)⟩

/-! ### The functional `Y ↦ -∫ R·Y` -/

lemma pair_cs (hH : 0 ≤ H) {f1 f2 g1 g2 : ℝ → ℝ} (c1 : Continuous f1) (c2 : Continuous f2) (d1 : Continuous g1)
    (d2 : Continuous g2) : ∫ y in (0:ℝ)..H, (f1 y * g1 y + f2 y * g2 y)
      ≤ √(∫ y in (0:ℝ)..H, (f1 y ^ 2 + f2 y ^ 2)) * √(∫ y in (0:ℝ)..H, (g1 y ^ 2 + g2 y ^ 2)) := by
  refine quad_cs (intervalIntegral.integral_nonneg hH (fun _ _ => by positivity)) (fun t => ?_)
  have p : 0 ≤ ∫ y in (0:ℝ)..H, ((t * f1 y + g1 y) ^ 2 + (t * f2 y + g2 y) ^ 2) :=
    intervalIntegral.integral_nonneg hH (fun _ _ => by positivity)
  have e : ∫ y in (0:ℝ)..H, ((t * f1 y + g1 y) ^ 2 + (t * f2 y + g2 y) ^ 2)
      = ∫ y in (0:ℝ)..H, ((t * t) * (f1 y ^ 2 + f2 y ^ 2) + (2 * t) * (f1 y * g1 y + f2 y * g2 y)
        + (g1 y ^ 2 + g2 y ^ 2)) := intervalIntegral.integral_congr (fun y _ => by ring)
  rw [e, int_add' (by fun_prop) (by fun_prop), int_add' (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at p
  linarith

lemma grad_le_en (hH : 0 ≤ H) (Y : Pair H) :
    (∫ y in (0:ℝ)..H, Y.a' y ^ 2) + (∫ y in (0:ℝ)..H, Y.b' y ^ 2) ≤ en k Y Y := by
  have c1 := Y.ca'
  have c2 := Y.cb'
  rw [← int_add' (by fun_prop) (by fun_prop)]
  refine intervalIntegral.integral_mono_on hH ((by fun_prop : Continuous fun y => Y.a' y ^ 2 + Y.b' y ^ 2).intervalIntegrable _ _)
    ((en_cont k Y Y).intervalIntegrable _ _) (fun y _ => ?_)
  nlinarith [mul_nonneg (sq_nonneg k) (add_nonneg (mul_self_nonneg (Y.a y)) (mul_self_nonneg (Y.b y)))]

/-- Poincaré version: factor `(H/π)‖R‖`. -/
lemma func_poincare (hH : 0 < H) {R1 R2 : ℝ → ℝ} (c1 : Continuous R1) (c2 : Continuous R2) (Y : Pair H) :
    -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y)
      ≤ H / Real.pi * √(∫ y in (0:ℝ)..H, (R1 y ^ 2 + R2 y ^ 2)) * √(en k Y Y) := by
  have ca := Y.ca
  have cb := Y.cb
  have a := pair_cs hH.le c1.neg c2.neg ca cb
  have e1 : ∫ y in (0:ℝ)..H, (-R1 y * Y.a y + -R2 y * Y.b y) = -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr (fun y _ => by ring)
  have a' : -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y)
      ≤ √(∫ y in (0:ℝ)..H, (R1 y ^ 2 + R2 y ^ 2)) * √(∫ y in (0:ℝ)..H, (Y.a y ^ 2 + Y.b y ^ 2)) := by
    rw [← e1]; simpa only [Pi.neg_apply, neg_sq] using a
  have h0 : 0 ≤ H / Real.pi := by positivity
  have b : √(∫ y in (0:ℝ)..H, (Y.a y ^ 2 + Y.b y ^ 2)) ≤ H / Real.pi * √(en k Y Y) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (en_nonneg hH.le k Y), int_add' (by fun_prop) (by fun_prop)]
    have p1 := poincare hH Y.da Y.ca' Y.a0 Y.a1
    have p2 := poincare hH Y.db Y.cb' Y.b0 Y.b1
    have p3 := mul_le_mul_of_nonneg_left (grad_le_en (k := k) hH.le Y) (sq_nonneg (H / Real.pi))
    linarith
  refine a'.trans ((mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)).trans (le_of_eq (by ring)))

/-- Hardy version: factor `2‖d R‖`, `d` the distance to the nearer wall. -/
lemma func_hardy (hH : 0 < H) {R1 R2 : ℝ → ℝ} (c1 : Continuous R1) (c2 : Continuous R2) (Y : Pair H) :
    -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y)
      ≤ 2 * √(∫ y in (0:ℝ)..H, ((dist2 H y * R1 y) ^ 2 + (dist2 H y * R2 y) ^ 2)) * √(en k Y Y) := by
  have ca := Y.ca
  have cb := Y.cb
  have cd : Continuous (dist2 H) := by unfold dist2; fun_prop
  have key : ∀ ε ∈ Ioi (0:ℝ), -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y)
      ≤ √(∫ y in (0:ℝ)..H, (((max (dist2 H y) 0 + ε) * R1 y) ^ 2 + ((max (dist2 H y) 0 + ε) * R2 y) ^ 2))
        * (2 * √(en k Y Y)) := by
    intro ε hε
    have hε : 0 < ε := hε
    set δ : ℝ → ℝ := fun y => max (dist2 H y) 0 + ε with hδ
    have δ0 : ∀ y, 0 < δ y := fun y => by have := le_max_right (dist2 H y) 0; simp only [hδ]; linarith
    have cδ : Continuous δ := by simp only [hδ]; fun_prop
    have ga : Continuous fun y => Y.a y / δ y := ca.div cδ (fun y => (δ0 y).ne')
    have gb : Continuous fun y => Y.b y / δ y := cb.div cδ (fun y => (δ0 y).ne')
    have a := pair_cs hH.le (f1 := fun y => -(δ y * R1 y)) (f2 := fun y => -(δ y * R2 y)) (by fun_prop)
      (by fun_prop) ga gb
    have e1 : ∫ y in (0:ℝ)..H, (-(δ y * R1 y) * (Y.a y / δ y) + -(δ y * R2 y) * (Y.b y / δ y))
        = -∫ y in (0:ℝ)..H, (R1 y * Y.a y + R2 y * Y.b y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      have := (δ0 y).ne'
      show -(δ y * R1 y) * (Y.a y / δ y) + -(δ y * R2 y) * (Y.b y / δ y) = -(R1 y * Y.a y + R2 y * Y.b y)
      field_simp
      ring
    rw [e1] at a
    simp only [neg_sq] at a
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (en_nonneg hH.le k Y), int_add' (by fun_prop) (by fun_prop)]
    have p1 := hardy hH hε Y.da Y.ca' Y.a0 Y.a1
    have p2 := hardy hH hε Y.db Y.cb' Y.b0 Y.b1
    have p3 := grad_le_en (k := k) hH.le Y
    have q : ∀ f : ℝ → ℝ, ∫ y in (0:ℝ)..H, (f y / δ y) ^ 2 = ∫ y in (0:ℝ)..H, (f y / (dist2 H y + ε)) ^ 2 := by
      intro f
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hH.le] at hy
      have : max (dist2 H y) 0 = dist2 H y := max_eq_left (le_min hy.1 (by linarith [hy.2]))
      simp only [hδ, this]
    rw [q, q]; linarith
  have cont : Continuous fun ε : ℝ =>
      √(∫ y in (0:ℝ)..H, (((max (dist2 H y) 0 + ε) * R1 y) ^ 2 + ((max (dist2 H y) 0 + ε) * R2 y) ^ 2))
        * (2 * √(en k Y Y)) := by
    refine Continuous.mul (Real.continuous_sqrt.comp ?_) continuous_const
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 H
  have lim := ge_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  refine lim.trans (le_of_eq ?_)
  have : ∫ y in (0:ℝ)..H, (((max (dist2 H y) 0 + 0) * R1 y) ^ 2 + ((max (dist2 H y) 0 + 0) * R2 y) ^ 2)
      = ∫ y in (0:ℝ)..H, ((dist2 H y * R1 y) ^ 2 + (dist2 H y * R2 y) ^ 2) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hH.le] at hy
    have : max (dist2 H y) 0 = dist2 H y := max_eq_left (le_min hy.1 (by linarith [hy.2]))
    simp only [this, add_zero]
  rw [this]; ring

/-- Gradient-type part `R₁ = Φ'' - k²Φ`: factor `‖∇Φ‖`. -/
lemma func_grad (hH : 0 < H) {Φ Φ' Φ'' : ℝ → ℝ} (d1 : ∀ y, HasDerivAt Φ (Φ' y) y)
    (d2 : ∀ y, HasDerivAt Φ' (Φ'' y) y) (c2 : Continuous Φ'') (Y : Pair H) :
    -∫ y in (0:ℝ)..H, (Φ'' y - k ^ 2 * Φ y) * Y.a y
      ≤ √(∫ y in (0:ℝ)..H, (Φ' y ^ 2 + (k * Φ y) ^ 2)) * √(en k Y Y) := by
  have c0 : Continuous Φ := continuous_iff_continuousAt.mpr (fun y => (d1 y).continuousAt)
  have c1 : Continuous Φ' := continuous_iff_continuousAt.mpr (fun y => (d2 y).continuousAt)
  have ca := Y.ca
  have ca' := Y.ca'
  have cb := Y.cb
  have cb' := Y.cb'
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := H)
    (fun y _ => (d2 y).fun_mul (Y.da y))
    ((by fun_prop : Continuous fun y => Φ'' y * Y.a y + Φ' y * Y.a' y).intervalIntegrable _ _)
  rw [Y.a0, Y.a1, mul_zero, mul_zero, sub_zero] at i
  have e : -∫ y in (0:ℝ)..H, (Φ'' y - k ^ 2 * Φ y) * Y.a y
      = ∫ y in (0:ℝ)..H, (Φ' y * Y.a' y + (k * Φ y) * (k * Y.a y)) := by
    have : ∫ y in (0:ℝ)..H, (Φ' y * Y.a' y + (k * Φ y) * (k * Y.a y))
        = ∫ y in (0:ℝ)..H, ((Φ'' y * Y.a y + Φ' y * Y.a' y) - (Φ'' y - k ^ 2 * Φ y) * Y.a y) :=
      intervalIntegral.integral_congr (fun y _ => by ring)
    rw [this, int_sub' (by fun_prop) (by fun_prop), i, zero_sub]
  rw [e]
  refine (pair_cs hH.le c1 (by fun_prop) ca' (by fun_prop)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  refine intervalIntegral.integral_mono_on hH.le
    ((by fun_prop : Continuous fun y => Y.a' y ^ 2 + (k * Y.a y) ^ 2).intervalIntegrable _ _)
    ((en_cont k Y Y).intervalIntegrable _ _) (fun y _ => ?_)
  nlinarith [mul_self_nonneg (Y.b' y), mul_nonneg (sq_nonneg k) (mul_self_nonneg (Y.b y))]

end
end PNP
