import PnpProofs.ChannelPotential
import PnpProofs.StokesGrad

/-! # Theorem (2d): velocity bounds (b2du) and (b2simple) -/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section
namespace PNP

/-- Trained flow fields: smooth, periodic, no slip on the walls. -/
structure FlowTrial (L H : ℝ) (u v π : ℝ × ℝ → ℝ) : Prop where
  su : ContDiff ℝ 2 u
  sv : ContDiff ℝ 2 v
  sp : ContDiff ℝ 1 π
  pu : Per L u
  pv : Per L v
  pp : Per L π
  wu : Wall H u
  wv : Wall H v

/-- Momentum residual, eq. (redres). -/
def r1 (φθ uθ πθ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -dx πθ p + lap uθ p - lap φθ p
def r2 (vθ πθ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -dy πθ p + lap vθ p
/-- Divergence `D` of the trained velocity. -/
def DD (uθ vθ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dx uθ p + dy vθ p
/-- `ρ = min{(H/π)‖r‖, 2‖d r‖}`, `d` the distance to the nearer wall. -/
def rho (L H : ℝ) (φθ uθ vθ πθ : ℝ × ℝ → ℝ) : ℝ :=
  min (H / Real.pi * nrm2 L H (r1 φθ uθ πθ) (r2 vθ πθ))
    (2 * nrm2 L H (fun p => dist2 H p.2 * r1 φθ uθ πθ p) (fun p => dist2 H p.2 * r2 vθ πθ p))

section
variable {L H lam : ℝ} {ζ : ℝ → ℝ} {φθ φ uθ vθ πθ u v π : ℝ × ℝ → ℝ}

lemma nrmΩ_congr {f g : ℝ × ℝ → ℝ} (h : ∀ p ∈ cell L H, f p = g p) : nrmΩ L H f = nrmΩ L H g := by
  unfold nrmΩ; congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_mem] with p hp
  simp only [h p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩]

lemma nrm2_congr {f g f' g' : ℝ × ℝ → ℝ} (h : ∀ p ∈ cell L H, f p = f' p) (k : ∀ p ∈ cell L H, g p = g' p) :
    nrm2 L H f g = nrm2 L H f' g' := by unfold nrm2; rw [nrmΩ_congr h, nrmΩ_congr k]

/-- Exact force balance `-∂ₓπ + Δu = Δφ` in the cell. -/
lemma exact_x (hl : 0 < lam) (S : PotSol L H lam ζ φ) (F : FlowSol L H lam φ u v π) :
    ∀ p ∈ cell L H, -dx π p + lap u p = lap φ p := fun p hp => by
  have a := F.momx p.1 p.2 hp.2
  have b := S.eq p.1 p.2 hp.2
  rw [← b] at a
  have : 1 / lam ^ 2 * (lam ^ 2 * lap φ (p.1, p.2)) = lap φ (p.1, p.2) := by field_simp
  rw [this] at a; exact a

lemma nrmΩ_le_nrm2 (f g : ℝ × ℝ → ℝ) : nrmΩ L H f ≤ nrm2 L H f g :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (nrmΩ L H g)])

/-- Triangle inequality `‖(f + h, g)‖ ≤ ‖h‖ + ‖(f, g)‖`. -/
lemma nrm2_tri {f g h : ℝ × ℝ → ℝ} (cf : Continuous f) (ch : Continuous h) :
    nrm2 L H (fun p => f p + h p) g ≤ nrmΩ L H h + nrm2 L H f g := by
  have a := nrmΩ_add_le (L := L) (H := H) cf ch
  have b := nrmΩ_le_nrm2 (L := L) (H := H) f g
  have c := nrm2_sq L H f g
  have h0 := nrmΩ_nonneg (L := L) (H := H) h
  have f0 := nrmΩ_nonneg (L := L) (H := H) f
  have n0 : 0 ≤ nrm2 L H f g := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := pow_le_pow_left₀ (nrmΩ_nonneg (L := L) (H := H) (fun p => f p + h p)) a 2
  nlinarith [mul_le_mul_of_nonneg_left b h0]

/-- `stokes_grad` with data that are only given in the cell. -/
lemma stokes_cell (hL : 0 < L) (hH : 0 < H) {e1 e2 q Φ R1 R2 D : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 2 e1)
    (h2 : ContDiff ℝ 2 e2) (hq : ContDiff ℝ 1 q) (hΦ : ContDiff ℝ 2 Φ) (p1 : Per L e1) (p2 : Per L e2)
    (pq : Per L q) (pΦ : Per L Φ) (w1 : Wall H e1) (w2 : Wall H e2)
    (a1 : ∀ p ∈ cell L H, -dx q p + lap e1 p - lap Φ p = R1 p)
    (a2 : ∀ p ∈ cell L H, -dy q p + lap e2 p = R2 p)
    (a3 : ∀ p ∈ cell L H, dx e1 p + dy e2 p = D p) :
    grad2 L H e1 e2 ≤ min (H / Real.pi * nrm2 L H R1 R2)
        (2 * nrm2 L H (fun p => dist2 H p.2 * R1 p) (fun p => dist2 H p.2 * R2 p))
      + grad1 L H Φ + 2 / beta L H * nrmΩ L H D := by
  have G := stokes_grad hL hH h1 h2 hq hΦ p1 p2 pq pΦ w1 w2 rfl rfl rfl
  have m1 := nrm2_congr a1 a2
  have m2 := nrm2_congr (L := L) (H := H) (f := fun p => dist2 H p.2 * (-dx q p + lap e1 p - lap Φ p))
    (f' := fun p => dist2 H p.2 * R1 p) (g := fun p => dist2 H p.2 * (-dy q p + lap e2 p))
    (g' := fun p => dist2 H p.2 * R2 p) (fun p hp => congrArg (dist2 H p.2 * ·) (a1 p hp))
    (fun p hp => congrArg (dist2 H p.2 * ·) (a2 p hp))
  have m3 := nrmΩ_congr a3
  rwa [m1, m2, m3] at G

set_option maxHeartbeats 1000000 in
/-- **Eq. (b2du)**: velocity bound with `λ`-independent constants. -/
theorem b2du (hL : 0 < L) (hH : 0 < H) (hl : 0 < lam) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ)
    (U : FlowTrial L H uθ vθ πθ) (F : FlowSol L H lam φ u v π) :
    nrm2 L H (fun p => uθ p - u p) (fun p => vθ p - v p) ≤ nrmΩ L H (rPB lam φθ)
      + H / Real.pi * (rho L H φθ uθ vθ πθ + 2 / beta L H *
        (nrmΩ L H (DD uθ vθ) + nrmΩ L H (dx (rPB lam φθ)) + MM L H lam φθ * nrmΩ L H (rPB lam φθ))) := by
  have π0 := Real.pi_pos
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have ce2 : ContDiff ℝ 2 (fun p => φθ p - φ p) := t2.sub s2
  have ce1 : ContDiff ℝ 1 (fun p => φθ p - φ p) := ce2.of_le (by norm_num)
  have uu2 : ContDiff ℝ 2 (fun p => uθ p - u p) := U.su.sub F.su
  have uu1 : ContDiff ℝ 1 (fun p => uθ p - u p) := uu2.of_le (by norm_num)
  have vv2 : ContDiff ℝ 2 (fun p => vθ p - v p) := U.sv.sub F.sv
  have vv1 : ContDiff ℝ 1 (fun p => vθ p - v p) := vv2.of_le (by norm_num)
  have u1 : ContDiff ℝ 1 uθ := U.su.of_le (by norm_num)
  have v1 : ContDiff ℝ 1 vθ := U.sv.of_le (by norm_num)
  have u1' : ContDiff ℝ 1 u := F.su.of_le (by norm_num)
  have v1' : ContDiff ℝ 1 v := F.sv.of_le (by norm_num)
  have E2 : ContDiff ℝ 2 (fun p => (uθ p - u p) - (φθ p - φ p)) := uu2.sub ce2
  have E1 : ContDiff ℝ 1 (fun p => (uθ p - u p) - (φθ p - φ p)) := E2.of_le (by norm_num)
  have wE : Wall H (fun p => (uθ p - u p) - (φθ p - φ p)) := fun x => by
    simp [(U.wu x).1, (U.wu x).2, (F.wu x).1, (F.wu x).2, T.bot, T.top, S.bot, S.top]
  have wV : Wall H (fun p => vθ p - v p) := fun x => by
    simp [(U.wv x).1, (U.wv x).2, (F.wv x).1, (F.wv x).2]
  have z : grad1 L H (fun _ => 0) = 0 := by simp [grad1, nrm2, nrmΩ, dx, dy]
  -- the residuals agree in the cell
  have a1 : ∀ p ∈ cell L H, -dx (fun p => πθ p - π p) p + lap (fun p => (uθ p - u p) - (φθ p - φ p)) p
      - lap (fun _ => 0) p = r1 φθ uθ πθ p := fun p hp => by
    have := exact_x hl S F p hp
    rw [dx_sub U.sp F.sp, lap_sub uu2 ce2, lap_sub U.su F.su, lap_sub t2 s2]
    have z : lap (fun _ : ℝ × ℝ => (0:ℝ)) p = 0 := by simp [lap, dx, dy]
    rw [z]; unfold r1; linarith
  have a2 : ∀ p ∈ cell L H, -dy (fun p => πθ p - π p) p + lap (fun p => vθ p - v p) p = r2 vθ πθ p :=
    fun p hp => by
      have : -dy π p + lap v p = 0 := F.momy p.1 p.2 hp.2
      rw [dy_sub U.sp F.sp, lap_sub U.sv F.sv]; unfold r2; linarith
  have a3 : ∀ p ∈ cell L H, dx (fun p => (uθ p - u p) - (φθ p - φ p)) p + dy (fun p => vθ p - v p) p
      = DD uθ vθ p + -(dx (fun p => φθ p - φ p) p) := fun p hp => by
    have : dx u p + dy v p = 0 := F.div p.1 p.2 hp.2
    rw [dx_sub uu1 ce1, dx_sub u1 u1', dy_sub v1 v1']; unfold DD; linarith
  have G := stokes_cell (Φ := fun _ => 0) hL hH E2 vv2 (U.sp.sub F.sp) contDiff_const
    ((U.pu.sub F.pu).sub (T.per.sub S.per)) (U.pv.sub F.pv) (U.pp.sub F.pp) (fun _ _ => rfl) wE wV a1 a2 a3
  rw [z, add_zero] at G
  have cD : Continuous (DD uθ vθ) := (cont_dx u1).add (cont_dy v1)
  have d1 := nrmΩ_add_le (L := L) (H := H) cD (cont_dx ce1).neg
  have d2 : nrmΩ L H (fun p => DD uθ vθ p + -(dx (fun p => φθ p - φ p) p))
      ≤ nrmΩ L H (DD uθ vθ) + nrmΩ L H (dx (rPB lam φθ)) + MM L H lam φθ * nrmΩ L H (rPB lam φθ) := by
    have := b2dphi_2 hL hH T S
    have n := nrmΩ_neg (L := L) (H := H) (dx (fun p => φθ p - φ p))
    refine d1.trans ?_
    change nrmΩ L H (DD uθ vθ) + nrmΩ L H (fun p => -(dx (fun p => φθ p - φ p) p)) ≤ _
    rw [n]; linarith
  have b0 : 0 ≤ 2 / beta L H := by unfold beta; positivity
  have G' := G.trans (add_le_add_right (mul_le_mul_of_nonneg_left d2 b0) _)
  have P := poincareΩ hL hH E1 vv1 wE wV
  have Tr := nrm2_tri (L := L) (H := H) (f := fun p => (uθ p - u p) - (φθ p - φ p)) (g := fun p => vθ p - v p)
    E1.continuous ce1.continuous
  have e : (fun p => (uθ p - u p) - (φθ p - φ p) + (φθ p - φ p)) = fun p => uθ p - u p := funext fun p => by ring
  rw [e] at Tr
  have B := b2dphi_1 hL hH T S
  have Q := mul_le_mul_of_nonneg_left G' (show 0 ≤ H / Real.pi by positivity)
  exact Tr.trans (add_le_add B (P.trans Q))

set_option maxHeartbeats 1000000 in
/-- **Eq. (b2simple)**: velocity bound without `∂ₓ r_PB`. -/
theorem b2simple (hL : 0 < L) (hH : 0 < H) (hl : 0 < lam) (T : PotTrial L H ζ φθ) (S : PotSol L H lam ζ φ)
    (U : FlowTrial L H uθ vθ πθ) (F : FlowSol L H lam φ u v π) :
    nrm2 L H (fun p => uθ p - u p) (fun p => vθ p - v p) ≤
      H / Real.pi * (rho L H φθ uθ vθ πθ + 1 / (2 * lam) * nrmΩ L H (rPB lam φθ)
        + 2 / beta L H * nrmΩ L H (DD uθ vθ)) := by
  have π0 := Real.pi_pos
  have t2 : ContDiff ℝ 2 φθ := T.smooth.of_le (by norm_num)
  have s2 : ContDiff ℝ 2 φ := S.smooth.of_le (by norm_num)
  have ce2 : ContDiff ℝ 2 (fun p => φθ p - φ p) := t2.sub s2
  have uu2 : ContDiff ℝ 2 (fun p => uθ p - u p) := U.su.sub F.su
  have uu1 : ContDiff ℝ 1 (fun p => uθ p - u p) := uu2.of_le (by norm_num)
  have vv2 : ContDiff ℝ 2 (fun p => vθ p - v p) := U.sv.sub F.sv
  have vv1 : ContDiff ℝ 1 (fun p => vθ p - v p) := vv2.of_le (by norm_num)
  have u1 : ContDiff ℝ 1 uθ := U.su.of_le (by norm_num)
  have v1 : ContDiff ℝ 1 vθ := U.sv.of_le (by norm_num)
  have u1' : ContDiff ℝ 1 u := F.su.of_le (by norm_num)
  have v1' : ContDiff ℝ 1 v := F.sv.of_le (by norm_num)
  have wU : Wall H (fun p => uθ p - u p) := fun x => by
    simp [(U.wu x).1, (U.wu x).2, (F.wu x).1, (F.wu x).2]
  have wV : Wall H (fun p => vθ p - v p) := fun x => by
    simp [(U.wv x).1, (U.wv x).2, (F.wv x).1, (F.wv x).2]
  have a1 : ∀ p ∈ cell L H, -dx (fun p => πθ p - π p) p + lap (fun p => uθ p - u p) p
      - lap (fun p => φθ p - φ p) p = r1 φθ uθ πθ p := fun p hp => by
    have := exact_x hl S F p hp
    rw [dx_sub U.sp F.sp, lap_sub U.su F.su, lap_sub t2 s2]
    unfold r1; linarith
  have a2 : ∀ p ∈ cell L H, -dy (fun p => πθ p - π p) p + lap (fun p => vθ p - v p) p = r2 vθ πθ p :=
    fun p hp => by
      have : -dy π p + lap v p = 0 := F.momy p.1 p.2 hp.2
      rw [dy_sub U.sp F.sp, lap_sub U.sv F.sv]; unfold r2; linarith
  have a3 : ∀ p ∈ cell L H, dx (fun p => uθ p - u p) p + dy (fun p => vθ p - v p) p = DD uθ vθ p :=
    fun p hp => by
      have : dx u p + dy v p = 0 := F.div p.1 p.2 hp.2
      rw [dx_sub u1 u1', dy_sub v1 v1']; unfold DD; linarith
  have G := stokes_cell (Φ := fun p => φθ p - φ p) hL hH uu2 vv2 (U.sp.sub F.sp) ce2
    (U.pu.sub F.pu) (U.pv.sub F.pv) (U.pp.sub F.pp) (T.per.sub S.per) wU wV a1 a2 a3
  have gr : grad1 L H (fun p => φθ p - φ p) ≤ 1 / (2 * lam) * nrmΩ L H (rPB lam φθ) := by
    have := pot_grad hL hH hl T S
    unfold grad1 nrm2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have G' : grad2 L H (fun p => uθ p - u p) (fun p => vθ p - v p) ≤ rho L H φθ uθ vθ πθ
      + 1 / (2 * lam) * nrmΩ L H (rPB lam φθ) + 2 / beta L H * nrmΩ L H (DD uθ vθ) :=
    G.trans (add_le_add_left (add_le_add_right gr _) _)
  exact (poincareΩ hL hH uu1 vv1 wU wV).trans (mul_le_mul_of_nonneg_left G' (by positivity))

end
end PNP
