module

public import ClosingVerification.StripMark
public import ClosingVerification.NominalRows
public import ClosingVerification.SaddleCoordinates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The solved first link in the coordinates of the nominal rows. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripMark
open Angular Local Mixed Global Fold Fold.Nominal Fold.Nominal.Rows
open Fold.Nominal.RoundBox LinkRound
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (u : Solution a p C) (A : Plan a) (P Q : Global.Diff → ℝ)

def scaled (t : ℝ) (Q : Global.Diff → ℝ) (g : Global.Diff) (x : Ends) : Ends :=
  (Q g*x.1,t • x.2.1,t • x.2.2)

def sQ (z : Model) : Fold.Right := (z.1.2.1,z.1.2.2.2)
def sP (z : Model) : Fold.Left := (z.1.1,z.2)

namespace Solution

def scalar (g : Global.Diff) (x : Ends) :=
  1 - (u.dst g (scaled A.t Q g x)).1.2.2.1 / P g

def qStable (g : Global.Diff) (x : Ends) := sQ (u.src g (scaled A.t Q g x))
def pStable (g : Global.Diff) (x : Ends) := sP (u.dst g (scaled A.t Q g x))

def row (g : Global.Diff) : State where
  F := u.scalar A P Q g
  L := glue (s^4) fun j => recenter (s^4) A.v j (u.qStable A Q g)
  R := glue (s^4) fun j => recenter (s^4) A.v j (u.pStable A Q g)
  DL := fun j => u.qStable A Q g (base (s^4) j) - (Local.e,0)
  DR := fun j => u.pStable A Q g (base (s^4) j) - (1,0)

theorem row_scalar (g : Global.Diff) (x : ℝ) :
    (u.row A P Q g).F (x,0,0) = u.initial P Q g x := by
  simp [row,scalar,initial,scaled,zeroEnds]

theorem decode (g : Global.Diff) {x : Ends} {j : Fin 4} (hx : x ∈ box (s^4) j) :
    A.DL (u.row A P Q g) 0 j ((u.row A P Q g).L x) = u.qStable A Q g x ∧
    A.DR (u.row A P Q g) 0 j ((u.row A P Q g).R x) = u.pStable A Q g x := by
  have hr := pow_pos a.scale.pos 4
  simp only [Plan.DL,Plan.DR,row,
    (glue_local hr A.small hx (fun j => recenter (s^4) A.v j (u.qStable A Q g))).eq_of_nhds,
    (glue_local hr A.small hx (fun j => recenter (s^4) A.v j (u.pStable A Q g))).eq_of_nhds,
    Plan.radius,pow_zero,mul_one,recenter,smul_inv_smul₀ A.vpos.ne']
  constructor <;> abel

theorem q_zero (x : Ends) :
    u.qStable A Q (nominal a p) x =
      (a.r.σ • (A.t • x.2.2.1)+Local.e,a.r.lam • (A.t • x.2.2.2)) := by
  rw [qStable,u.src_zero]; rfl

theorem p_zero (x : Ends) :
    u.pStable A Q (nominal a p) x =
      (1+a.r.σ*(A.t*x.2.1.1),a.r.lam • (A.t • x.2.1.2)) := by
  rw [pStable,u.dst_zero]; rfl

theorem row_zero (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4) :
    u.row A P Q (nominal a p) = A.mark p.val := by
  have heq (X Y : State) (h : X.F = Y.F) (i : X.L = Y.L) (j : X.R = Y.R)
      (k : X.DL = Y.DL) (m : X.DR = Y.DR) : X = Y := by
    cases X; cases Y; simp_all
  apply heq
  · funext x
    rw [A.mark_scalar]
    simp only [row,scalar,u.dst_zero,scaled,hp,hq]
    have hs := a.scale.pos
    field_simp
    ring
  · funext x
    let j := tag (s^4) x.1
    change A.v⁻¹ • (u.qStable A Q (nominal a p) x -
      u.qStable A Q (nominal a p) (base (s^4) j)) = (A.mark p.val).L x
    rw [u.q_zero,u.q_zero,← A.mark_left p.val j x]
    simp [Plan.DL,Plan.mark,Plan.radius,RoundBox.base,inv_smul_smul₀ A.vpos.ne']
  · funext x
    let j := tag (s^4) x.1
    change A.v⁻¹ • (u.pStable A Q (nominal a p) x -
      u.pStable A Q (nominal a p) (base (s^4) j)) = (A.mark p.val).R x
    rw [u.p_zero,u.p_zero,← A.mark_right p.val j x]
    simp [Plan.DR,Plan.mark,Plan.radius,RoundBox.base,inv_smul_smul₀ A.vpos.ne']
  · funext j
    simp [row,u.q_zero,RoundBox.base,Plan.mark]
  · funext j
    simp [row,u.p_zero,RoundBox.base,Plan.mark]

#print axioms row_zero
#print axioms decode
end Solution


theorem scaled_regular {f : Global.Diff} (t : ℝ) (hcQ : ContinuousAt Q f) :
    Saddle.RegularAt f (scaled t Q) := by
  have h : ContDiff ℝ 2 (fun z : ℝ × Ends =>
      ((z.1*z.2.1,t • z.2.2.1,t • z.2.2.2) : Ends)) := by fun_prop
  exact ((Saddle.RegularAt.constant hcQ).pair (Saddle.RegularAt.const contDiff_id)).post h

namespace Solution

theorem scalar_regular (hp : P (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p)) :
    Saddle.RegularAt (nominal a p) (u.scalar A P Q) := by
  have h : ContinuousAt (fun g => (P g)⁻¹) (nominal a p) :=
    hcP.inv₀ (by rw [hp]; exact pow_ne_zero 4 a.scale.pos.ne')
  have he : ContDiff ℝ 2 (fun z : Model × ℝ => 1-z.1.1.2.2.1*z.2) := by fun_prop
  unfold scalar
  simp only [div_eq_mul_inv]
  exact ((u.dst_regular.comp (scaled_regular Q A.t hcQ)).pair (Saddle.RegularAt.constant h)).post he

theorem q_regular (hcQ : ContinuousAt Q (nominal a p)) :
    Saddle.RegularAt (nominal a p) (u.qStable A Q) :=
  (u.src_regular.comp (scaled_regular Q A.t hcQ)).post (g := sQ) (by unfold sQ; fun_prop)

theorem p_regular (hcQ : ContinuousAt Q (nominal a p)) :
    Saddle.RegularAt (nominal a p) (u.pStable A Q) :=
  (u.dst_regular.comp (scaled_regular Q A.t hcQ)).post (g := sP) (by unfold sP; fun_prop)

end Solution

theorem Covers.scaled_mark {u : Solution a p C} (hu : Covers a p C u)
    (hq : Q (nominal a p) = s^4) (hcQ : ContinuousAt Q (nominal a p)) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ j : Fin 4, ∀ x ∈ box (s^4) j,
      let X := scaled A.t Q g x
      ends (u.src g X) (u.dst g X) = X ∧ u.dst g X = physical C g (u.src g X) := by
  have h₁ : ∀ᶠ g in 𝓝 (nominal a p), ∀ j : Fin 4, ∀ x ∈ box (s^4) j,
      u.src g (scaled A.t Q g x) ∈ u.U := by
    apply eventually_all.mpr
    intro j
    apply (box_compact _ _).eventually_forall_of_forall_eventually
    intro x hx
    have h : u.src (nominal a p) (scaled A.t Q (nominal a p) x) ∈ u.U := by
      rw [u.src_zero]
      apply hu.1
      have he : pre a.r (scaled A.t Q (nominal a p) x) = readMark a.r (s^4) A.t x := by
        rw [scaled,hq]
        rfl
      rw [he]
      exact a.read_marker A.tpos.le A.tle
        (box_unit (pow_pos a.scale.pos 4) (by linarith [A.small]) j hx)
    exact ((u.src_regular.comp (scaled_regular Q A.t hcQ)) x).value (u.opens.mem_nhds h)
  filter_upwards [u.prescribe,h₁] with g hg hg' j x hx
  exact ⟨(hg _).1,(hg _).2 (hg' j x hx)⟩

#print axioms Covers.scaled_mark


section Jets
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Global.Diff} {F : Global.Diff → Ends → W} {v r η κ : ℝ}

def Jets (Y : Ends → W) (B : Ends →L[ℝ] W) (r η κ : ℝ) (j : Fin 4) : Prop :=
  ∀ x ∈ box r j, ContDiffAt ℝ 2 Y x ∧
    ‖fderiv ℝ Y x-B‖ ≤ η ∧ ‖second Y x‖ ≤ κ

private theorem jet_norm {G : Type} [NormedAddCommGroup G]
    (u : Global.Diff × Ends → G) {z : Global.Diff × Ends} (h : ContinuousAt u z) :
    ContinuousAt (fun y => ‖u y‖) z := h.norm

theorem affine_jets (h : Saddle.RegularAt f F) (B : Ends →L[ℝ] W) (c : W)
    (h₀ : ∀ x, F f x = B x + c) (r : ℝ) (he : 0 < η) (hk : 0 < κ) :
    ∀ᶠ g in 𝓝 f, ∀ j, Jets (F g) B r η κ j := by
  have hf : fderiv ℝ (F f) = fun _ => B := by
    rw [show F f = fun x => B x+c from funext h₀]
    exact funext fun y => ((B.hasFDerivAt (x := y)).add_const c).fderiv
  apply eventually_all.mpr
  intro j
  apply (box_compact r j).eventually_forall_of_forall_eventually
  intro x _
  have h₁ : ‖fderiv ℝ (F f) x - B‖ < η := by rw [hf]; simpa using he
  have h₂ : ‖fderiv ℝ (fderiv ℝ (F f)) x‖ < κ := by
    rw [hf]
    rw [(hasFDerivAt_const (𝕜 := ℝ) B x).fderiv]
    rwa [@norm_zero (Ends →L[ℝ] Ends →L[ℝ] W) _]
  have h₃ := jet_norm (G := Ends →L[ℝ] Ends →L[ℝ] W)
    (fun z => fderiv ℝ (fderiv ℝ (F z.1)) z.2) (h x).second
  exact (h x).smooth.and
    ((((h x).first.sub (continuousAt_const (y := B))).norm.eventually (eventually_le_nhds h₁)).and
      (h₃.eventually (eventually_le_nhds h₂)))

theorem Jets.remainder {Y : Ends → W} {B : Ends →L[ℝ] W} {j : Fin 4}
    (h : Jets Y B r η κ j) {x y : Ends} (hx : x ∈ box r j) (hy : y ∈ box r j) :
    dist (Y x - B x) (Y y - B y) ≤ η * dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have hd (x : Ends) (hx : x ∈ box r j) := ((h x hx).1.differentiableAt (by decide)).hasFDerivAt.sub
    B.hasFDerivAt
  exact (box_convex r j).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by rw [(hd x hx).fderiv]; exact (h x hx).2.1) hy hx

def StableJet (Y : Ends → W) (r v : ℝ) (j : Fin 4) : Prop :=
  ∀ x ∈ box r j, ContDiffAt ℝ 2 Y x ∧
    ‖fderiv ℝ Y x‖ ≤ v ∧ ‖second Y x‖ ≤ v

theorem stable_jets (h : Saddle.RegularAt f F) (B : Ends →L[ℝ] W) (c : W)
    (h₀ : ∀ x, F f x = B x+c) (r : ℝ) (hb : ‖B‖ < v) :
    ∀ᶠ g in 𝓝 f, ∀ j, StableJet (F g) r v j := by
  filter_upwards [affine_jets h B c h₀ r (sub_pos.mpr hb) ((norm_nonneg _).trans_lt hb)]
    with g hg j x hx
  obtain ⟨hs,hd,hh⟩ := hg j x hx
  exact ⟨hs,(norm_le_norm_sub_add _ B).trans (by linarith),hh⟩

theorem StableJet.lip {Y : Ends → W} {j : Fin 4}
    (h : StableJet Y r v j) (hv : 0 < v)
    {x y : Ends} (hx : x ∈ box r j) (hy : y ∈ box r j) :
    dist (recenter r v j Y x) (recenter r v j Y y) ≤ dist x y := by
  apply recenter_dist hv
  rw [dist_eq_norm,dist_eq_norm]
  exact (box_convex r j).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h x hx).1.differentiableAt (by decide))
    (fun x hx => (h x hx).2.1) hy hx

end Jets

def qLinear (A : Plan a) : Ends →L[ℝ] Fold.Right :=
  (Plan.fast Clock (a.r.σ*A.t) (a.r.lam*A.t)).comp
    ((ContinuousLinearMap.snd ℝ Fold.Left Fold.Right).comp (ContinuousLinearMap.snd ℝ ℝ
      (Fold.Left × Fold.Right)))

def pLinear (A : Plan a) : Ends →L[ℝ] Fold.Left :=
  (Plan.fast ℝ (a.r.σ*A.t) (a.r.lam*A.t)).comp
    ((ContinuousLinearMap.fst ℝ Fold.Left Fold.Right).comp (ContinuousLinearMap.snd ℝ ℝ
      (Fold.Left × Fold.Right)))


private theorem fast_max {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E × Angular.Y) :
    ‖Plan.fast E a b x‖ ≤ max a b * ‖x‖ := by
  change ‖(a • x.1,b • x.2)‖ ≤ _
  rw [Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos hb]
  have h : 0 ≤ max a b := ha.le.trans (le_max_left _ _)
  exact max_le
    (mul_le_mul (le_max_left _ _) (norm_fst_le _) (norm_nonneg _) h)
    (mul_le_mul (le_max_right _ _) (norm_snd_le _) (norm_nonneg _) h)

theorem linear_small (hσ : a.r.σ*A.t < A.v) (hl : a.r.lam*A.t < A.v) :
    ‖qLinear A‖ < A.v ∧ ‖pLinear A‖ < A.v := by
  have hs := mul_pos a.r.hσ A.tpos
  have hr := mul_pos a.r.hl A.tpos
  have h := hs.le.trans (le_max_left (a.r.σ*A.t) (a.r.lam*A.t))
  constructor
  · apply lt_of_le_of_lt _ (max_lt hσ hl)
    apply ContinuousLinearMap.opNorm_le_bound _ h
    intro x
    exact (fast_max hs hr x.2.2).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le x.2).trans (norm_snd_le x)) h)
  · apply lt_of_le_of_lt _ (max_lt hσ hl)
    apply ContinuousLinearMap.opNorm_le_bound _ h
    intro x
    exact (fast_max hs hr x.2.1).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le x.2).trans (norm_snd_le x)) h)

theorem Solution.stable (hcQ : ContinuousAt Q (nominal a p))
    (hσ : a.r.σ*A.t < A.v) (hl : a.r.lam*A.t < A.v) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ j,
      StableJet (u.qStable A Q g) (s^4) A.v j ∧
      StableJet (u.pStable A Q g) (s^4) A.v j := by
  obtain ⟨hL,hR⟩ := linear_small A hσ hl
  have h₁ (x : Ends) : u.qStable A Q (nominal a p) x = qLinear A x + (Local.e,0) := by
    rw [u.q_zero]
    change _ = ((a.r.σ*A.t) • x.2.2.1,(a.r.lam*A.t) • x.2.2.2) + _
    simp [smul_smul]
  have h₂ (x : Ends) : u.pStable A Q (nominal a p) x = pLinear A x + (1,0) := by
    rw [u.p_zero]
    change _ = ((a.r.σ*A.t) • x.2.1.1,(a.r.lam*A.t) • x.2.1.2) + _
    simp [smul_smul,mul_assoc,add_comm]
  filter_upwards [stable_jets (u.q_regular A Q hcQ) _ _ h₁ (s^4) hL,
    stable_jets (u.p_regular A Q hcQ) _ _ h₂ (s^4) hR] with g hg hh j
  exact ⟨hg j,hh j⟩

#print axioms Solution.stable


section Control
variable {Y : Ends → ℝ} {L : Ends → Fold.Right} {N : Ends → Fold.Left}
    {r η ε κ α v : ℝ} {j : Fin 4} {t : Tuning.Point}

theorem control_of_jets (he : ε ≤ η) (he' : ε ≤ 1/256) (hv : 0 < v)
    (hs : |1+t.2| ≤ 5/4) (hf : Jets Y (Plan.scalar0 t) r ε (κ*r^2) j)
    (hL : StableJet L r v j) (hN : StableJet N r v j) :
    Control Y (recenter r v j L) (recenter r v j N) r η κ j := by
  have hl (x : Ends) (hx : x ∈ box r j) :=
    recenter_jet (j := j) (r := r) (hL x hx).1 hv (hL x hx).2.2
  have hn (x : Ends) (hx : x ∈ box r j) :=
    recenter_jet (j := j) (r := r) (hN x hx).1 hv (hN x hx).2.2
  refine ⟨⟨recenter_base _ _ _ _,recenter_base _ _ _ _⟩,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    have h := hf.remainder hx hy
    have h₁ : Plan.scalar0 t x = Plan.scalar0 t y := congrArg (fun z => (1+t.2)*z) hxy
    rw [h₁,dist_sub_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right he dist_nonneg)
  · intro x hx y hy
    refine ⟨?_,hL.lip hv hx hy,hN.lip hv hx hy⟩
    have h := (hf.remainder hx hy).trans (mul_le_mul_of_nonneg_right he' dist_nonneg)
    have h₁ : dist (Plan.scalar0 t x) (Plan.scalar0 t y) ≤ 5/4*dist x.1 y.1 := by
      change dist ((1+t.2)*x.1) ((1+t.2)*y.1) ≤ _
      rw [Real.dist_eq,← mul_sub,abs_mul,← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right hs dist_nonneg
    rw [dist_eq_norm] at h h₁ ⊢
    exact (by
      rw [show Y x - Y y = (Plan.scalar0 t x - Plan.scalar0 t y) +
        ((Y x - Plan.scalar0 t x) - (Y y - Plan.scalar0 t y)) by ring]
      exact (norm_add_le _ _).trans (add_le_add h₁ h))
  · exact fun x hx => ⟨(hf x hx).1,(hl x hx).1,(hn x hx).1⟩
  · exact fun x hx => ⟨(hf x hx).2.2,(hl x hx).2,(hn x hx).2⟩

theorem slope_of_jets (hf : Jets Y (Plan.scalar0 t) r ε κ j)
    (ht : |t.2|+ε ≤ α) {x : ℝ} (hx : |x-Tuning.center r j| ≤ radius r j) :
    |deriv (slice Y 0) x - 1| ≤ α := by
  have hx' : (x,(0 : Fold.Left × Fold.Right)) ∈ box r j := ⟨hx,by simp⟩
  obtain ⟨h,h',_⟩ := hf _ hx'
  rw [(slice_deriv h).deriv]
  let B := fderiv ℝ Y (x,0) - Plan.scalar0 t
  have hb : ‖B (1,0)‖ ≤ ε := by
    refine (B.le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_zero,norm_one,max_eq_left zero_le_one,mul_one]
    exact h'
  change |fderiv ℝ Y (x,0) (1,0) - (1+t.2)*1| ≤ ε at hb
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hb,le_abs_self t.2,neg_le_abs t.2]

end Control


namespace Solution

/-- All four cells satisfy the required bounds in a common
perturbation neighborhood, for any fixed positive tolerances. -/
theorem row_control {η κ α : ℝ} (he : 0 < η) (hk : 0 < κ) (ha : 100*s^10 < α)
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p))
    (hσ : a.r.σ*A.t < A.v) (hl : a.r.lam*A.t < A.v) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ j : Fin 4, let X := u.row A P Q g
    Control X.F X.L X.R (s^4) η κ j ∧
      ∀ x, |x-Tuning.center (s^4) j| ≤ RoundBox.radius (s^4) j →
        |deriv (slice X.F 0) x - 1| ≤ α := by
  let ε := min η (min (1/256) (α-100*s^10))
  have hε : 0 < ε := lt_min he (lt_min (by norm_num) (sub_pos.mpr ha))
  have h₁ : ε ≤ η ∧ ε ≤ 1/256 ∧ ε ≤ α-100*s^10 := by
    simpa only [le_min_iff] using (show ε ≤ min η (min (1/256) (α-100*s^10)) from le_rfl)
  have hs := a.scale.pos
  have hζ : |p.val.2| ≤ 100*s^10 := abs_le.mpr ⟨p.property.1.2,p.property.2.2⟩
  have hζ' : |1+p.val.2| ≤ 5/4 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hζ,a.scale.tune]
  have hf (x : Ends) : u.scalar A P Q (nominal a p) x = Plan.scalar0 p.val x + p.val.1 := by
    exact congrArg (fun X : State => X.F x) (u.row_zero A P Q hp hq)
  have hh := affine_jets (u.scalar_regular A P Q hp hcP hcQ)
    _ _ hf (s^4) hε (by positivity : 0 < κ*(s^4)^2)
  filter_upwards [hh,u.stable A Q hcQ hσ hl] with g hg hv j
  have h := control_of_jets h₁.1 h₁.2.1 A.vpos hζ' (hg j) (hv j).1 (hv j).2
  refine ⟨?_,fun x hx => slope_of_jets (hg j) (by linarith [h₁.2.2]) hx⟩
  exact glue_control (F := fun _ => u.scalar A P Q g)
    (L := fun i => recenter (s^4) A.v i (u.qStable A Q g))
    (R := fun i => recenter (s^4) A.v i (u.pStable A Q g))
    (pow_pos hs _) A.small h

theorem row_start {Cstar : ℝ} (hc : 1 ≤ Cstar)
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p))
    (hσ : a.r.σ*A.t < A.v) (hl : a.r.lam*A.t < A.v) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ j : Fin 4, let X := u.row A P Q g
    Control X.F X.L X.R (s^4) ((s^4)^28) (Cstar/s^6) j ∧
      ∀ x, |x-Tuning.center (s^4) j| ≤ RoundBox.radius (s^4) j →
        |deriv (slice X.F 0) x - 1| ≤ Cstar*s^3 := by
  have hs := a.scale.pos
  have hC := zero_lt_one.trans_le hc
  refine u.row_control A P Q (by positivity) (by positivity) ?_ hp hq hcP hcQ hσ hl
  have hl' : s^3 ≤ 1 := by
    apply pow_le_one₀ hs.le
    by_contra! h
    linarith [one_le_pow₀ h.le (n := 4),A.small]
  have h₁ : s^7 ≤ s^4 := by
    rw [show (7:ℕ) = 4+3 by decide,pow_add]
    exact mul_le_of_le_one_right (by positivity) hl'
  have h₂ : 100*s^7 < Cstar := by linarith [A.small]
  rw [show s^10 = s^7*s^3 by ring,← mul_assoc]
  exact mul_lt_mul_of_pos_right h₂ (by positivity)

#print axioms row_control
#print axioms row_start
end Solution


/-- The strict stable derivative margins cost no hypothesis on the
family. An arbitrarily chosen admissible plan has room between its
initial stable radius and half the prescribed cell tolerance. -/
def strictPlan (A : Plan a) : Plan a :=
  { A with
    v := (A.v + A.κ/2)/2
    vpos := by linarith [A.vpos,A.vsmall]
    vsmall := by linarith [A.vsmall]
    sstart := by linarith [A.sstart,A.vsmall]
    lstart := by linarith [A.lstart,A.vsmall] }

theorem strict_rates (A : Plan a) :
    a.r.σ*(strictPlan A).t < (strictPlan A).v ∧
    a.r.lam*(strictPlan A).t < (strictPlan A).v := by
  change a.r.σ*A.t < (A.v + A.κ/2)/2 ∧ a.r.lam*A.t < (A.v + A.κ/2)/2
  constructor <;> linarith [A.sstart,A.lstart,A.vsmall]

theorem Solution.center_small {ε : ℝ} (he : 0 < ε)
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4)
    (hcQ : ContinuousAt Q (nominal a p)) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ j : Fin 4,
      ‖(u.row A P Q g).DL j‖ ≤ ε ∧ ‖(u.row A P Q g).DR j‖ ≤ ε := by
  apply eventually_all.mpr
  intro j
  let x := RoundBox.base (s^4) j
  have h : Tendsto (fun g : Global.Diff => (g,x))
      (𝓝 (nominal a p)) (𝓝 (nominal a p,x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hL : ContinuousAt (fun g => (u.row A P Q g).DL j) (nominal a p) :=
    (show ContinuousAt (fun g => u.qStable A Q g x) (nominal a p) from
      ((u.q_regular A Q hcQ) x).value.tendsto.comp h).sub continuousAt_const
  have hR : ContinuousAt (fun g => (u.row A P Q g).DR j) (nominal a p) :=
    (show ContinuousAt (fun g => u.pStable A Q g x) (nominal a p) from
      ((u.p_regular A Q hcQ) x).value.tendsto.comp h).sub continuousAt_const
  exact (hL.norm.eventually (eventually_le_nhds (by simp [u.row_zero A P Q hp hq,Plan.mark,he]))).and
    (hR.norm.eventually (eventually_le_nhds (by simp [u.row_zero A P Q hp hq,Plan.mark,he])))

#print axioms strict_rates
#print axioms Solution.center_small

end Closing.StripMark
