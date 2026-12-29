module

public import ClosingVerification.PerturbRowsLow
public import ClosingVerification.NominalRows
public import ClosingVerification.StripOrbit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Analytic propagation of the perturbed link. The two weak rates p and q
are distinct. Matching on a fixed domain precedes evaluating the sharper
curvature estimates at the attained inputs. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal
set_option maxHeartbeats 1500000
variable {r p q t η ε K M a : ℝ} {c : Cells} {j k : Fin 4} {z z' : Ends}

def curvature (r K M ε : ℝ) := 2*(K*r^2) + ε*1 + 4*(M+ε)

/-- K is expressed in the units used by RoundBox.Control. Thus the
actual scalar bound is K r². M bounds the physical low-map Hessian. -/
structure Config (r p q t η ε K M : ℝ) : Prop where
  pos : 0 < r
  small : 147456*r ≤ 1
  pmin : r/2 ≤ p
  qmin : r/2 ≤ q
  qmax : q ≤ 2*r
  fast : 0 ≤ t
  tsmall : 512*t ≤ r
  nonneg : 0 ≤ ε
  error : ε ≤ η
  sensitivity : η ≤ 1/256
  scalar : K*r^2 ≤ 1/10
  force : 147456*r*(M+ε*(1+1)) ≤ K*r^2
  margin : η + 2*span η ε ≤ r^2/2

namespace Config
variable (b : Config r p q t η ε K M)
include b
theorem ppos : 0 < p := (half_pos b.pos).trans_le b.pmin
theorem qpos : 0 < q := (half_pos b.pos).trans_le b.qmin
theorem tle : t ≤ q := by linarith [b.tsmall,b.qmin,b.fast]
theorem scaled : 256*t ≤ p := by linarith [b.tsmall,b.pmin]
theorem fast_nonneg : 0 ≤ η := b.nonneg.trans b.error
theorem narrow : r < 1/200 := by linarith [b.small]
theorem graph_bound (hcur : 0 ≤ curvature r K M ε) :
    1152*curvature r K M ε*q^2 + (6*q)^2 ≤ 6*q := by
  have h₀ : 1152*curvature r K M ε*q ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left b.qmax
      (show 0 ≤ 1152*curvature r K M ε by positivity)).trans
    unfold curvature
    linarith only [mul_le_mul_of_nonneg_right b.scalar b.pos.le,b.force,b.scalar,b.small,
      mul_nonneg b.pos.le b.nonneg,b.pos]
  linarith only [mul_le_mul_of_nonneg_right h₀ b.qpos.le,
    mul_le_mul_of_nonneg_right b.qmax b.qpos.le,mul_le_mul_of_nonneg_right b.small b.qpos.le,
    b.qpos]
end Config

/-- Preconditions at a single source interval, after enclosing the
matching solution. -/
structure Matched (c : Cells) (r p q t η ε K M : ℝ) (j : Fin 4) : Prop where
  cfg : Config r p q t η ε K M
  old : ∀ k, Control (c.F k) (c.L k) (c.R k) r η K k
  links : ∀ k, c.link k = RoundBox.box r k
  bounds : c.Bounds
  cell_dist : ∀ i, ∀ {x y : Arguments}, x ∈ c.cell i → y ∈ c.cell i →
    dist (c.C i x) (c.C i y) ≤ 6/5 * dist x.1 y.1 + ε*dist x y
  solved : ∀ z ∈ RoundBox.box r j, c.Solves (endData q t z) (c.solution (endData q t z))
  inside : ∀ z ∈ RoundBox.box r j, c.tube ∈ 𝓝 (c.graph (endData q t z))
  old_open : ∀ z ∈ RoundBox.box r j, ∀ k, RoundBox.box r k ∈ 𝓝 (child c q t k z)
  cell_jet : ∀ z ∈ RoundBox.box r j, ∀ i, LinkRound.Data.CellJet (c.C i)
    (c.rowInput i (c.graph (endData q t z))) M ε

namespace Matched
variable (h : Matched c r p q t η ε K M j)
include h

theorem child_mem (hz : z ∈ RoundBox.box r j) (k : Fin 4) : child c q t k z ∈ RoundBox.box r k :=
  mem_of_mem_nhds (h.old_open z hz k)

theorem child_dist (hz : z ∈ RoundBox.box r j) (hz' : z' ∈ RoundBox.box r j)
    (k : Fin 4) : dist (child c q t k z) (child c q t k z') ≤
      6 * dist (endData q t z) (endData q t z') := by
  have hi := h.solved _ hz
  have hj := h.solved _ hz'
  exact h.bounds.sublink hi.1 hj.1 hi.2 hj.2 k

theorem jets (hz : z ∈ RoundBox.box r j) :
    LinkRound.Data.Jets c (c.graph (endData q t z)) (K*r^2) 1 M ε := by
  have hs (k : Fin 4) := (h.old k).smooth _ (h.child_mem hz k)
  have hh (k : Fin 4) := (h.old k).second _ (h.child_mem hz k)
  exact ⟨h.cfg.nonneg,fun k => ⟨(hs k).1,(hh k).1⟩,
    fun k => ⟨(hs k).2.1,(hh k).2.1⟩,fun k => ⟨(hs k).2.2,(hh k).2.2⟩,h.cell_jet z hz⟩

theorem regular (hz : z ∈ RoundBox.box r j) : c.Regular (endData q t z) :=
  (h.jets hz).regular (h.solved _ hz) (h.inside _ hz)

theorem scalar_jet (hz : z ∈ RoundBox.box r j) :
    ContDiffAt ℝ 2 (c.scaled p q t) z ∧ ‖second (c.scaled p q t) z‖ ≤ K*r^2 :=
  ⟨h.bounds.smooth_scaled (h.regular hz) p,
    (h.jets hz).propagate h.bounds (h.solved _ hz) (h.inside _ hz)
      h.cfg.pos h.cfg.pmin h.cfg.fast h.cfg.tle h.cfg.qmax h.cfg.small h.cfg.force⟩

theorem old_dist (he : ∀ k, EndBound (c.F k) r η k) (k : Fin 4)
    {x y : Ends} (hx : x ∈ RoundBox.box r k) (hy : y ∈ RoundBox.box r k) :
    dist (c.F k x) (c.F k y) ≤ 13/10*dist x.1 y.1 + η*dist x y := by
  let u : Ends := (y.1,x.2)
  have hu : u ∈ RoundBox.box r k := ⟨hy.1,hx.2⟩
  have ha := ((h.old k).lip x hx u hu).1
  have hb := he k u hu y hy rfl
  have hd : dist x u = dist x.1 y.1 := by
    rw [Prod.dist_eq]
    change max (dist x.1 y.1) (dist x.2 x.2) = _
    rw [dist_self,max_eq_left dist_nonneg]
  have hv : dist u y ≤ dist x y := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist y.1 y.1) (dist x.2 y.2) ≤ _
    rw [dist_self,max_eq_right dist_nonneg]
    exact le_max_right _ _
  apply (dist_triangle _ (c.F k u) _).trans
  change dist (c.F k x) (c.F k u) ≤ 5/4*dist x.1 y.1+1/256*dist x u at ha
  rw [hd] at ha
  exact add_le_add (ha.trans (by linarith [dist_nonneg (x := x.1) (y := y.1)]))
    (hb.trans (mul_le_mul_of_nonneg_left hv h.cfg.fast_nonneg))

theorem end_step (he : ∀ k, EndBound (c.F k) r η k) (herr : ε ≤ η)
    (hz : z ∈ RoundBox.box r j) (hz' : z' ∈ RoundBox.box r j) (i : Fin 3) :
    let B := dist (endData q t z) (endData q t z')
    dist (child c q t i.succ z).1 (child c q t i.succ z').1 ≤
      2 * dist (child c q t i.castSucc z).1 (child c q t i.castSucc z').1 + 20*η*B := by
  let P := c.graph (endData q t z)
  let Q := c.graph (endData q t z')
  let x := cellArg c i P
  let y := cellArg c i Q
  let B := dist (endData q t z) (endData q t z')
  let a := child c q t i.castSucc z
  let b := child c q t i.castSucc z'
  have hp := h.solved _ hz
  have hq := h.solved _ hz'
  have hx : x ∈ c.cell i := hp.1.2 i
  have hy : y ∈ c.cell i := hq.1.2 i
  have hd : dist P Q ≤ 6*B := by
    rw [Prod.dist_eq]
    exact max_le (show B ≤ 6*B by linarith [show 0 ≤ B from dist_nonneg])
      (h.bounds.boundary hp.1 hq.1 hp.2 hq.2)
  have hxy : dist x y ≤ 2*(6*B) := (h.bounds.dist_input
    (show Q ∈ c.tube from hq.1) (show P ∈ c.tube from hp.1) i).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hs : dist x.1 y.1 ≤ 13/10*dist a.1 b.1 + η*(6*B) :=
    (h.old_dist he _ (h.child_mem hz _) (h.child_mem hz' _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.child_dist hz hz' _) h.cfg.fast_nonneg))
  have hf := h.cell_dist i hx hy
  have h₁ : c.C i x = c.solution (endData q t z) i := congrFun hp.2 i
  have h₂ : c.C i y = c.solution (endData q t z') i := congrFun hq.2 i
  rw [child_next,child_next,← h₁,← h₂]
  refine (le_max_left _ _).trans (hf.trans ?_)
  change _ ≤ 2 * dist a.1 b.1 + 20*η*B
  linarith only [hs,mul_le_mul herr hxy dist_nonneg h.cfg.fast_nonneg,
    dist_nonneg (x := a.1) (y := b.1),mul_nonneg h.cfg.fast_nonneg (show 0 ≤ B from dist_nonneg)]

theorem scaled_end (he : ∀ k, EndBound (c.F k) r η k) (herr : ε ≤ η)
    : EndBound (c.scaled p q t) r η j := by
  intro x hx y hy heq
  have ht := h.cfg.fast
  have ht' := h.cfg.scaled
  have hr := h.cfg.ppos
  let B := dist (endData q t x) (endData q t y)
  have hb : B ≤ t * dist x y := by
    unfold B
    rw [endData,endData,Prod.dist_eq]
    dsimp only
    rw [heq,dist_self,max_eq_right dist_nonneg]
    change dist (t • x.2) (t • y.2) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht
  have ha := h.end_step he herr hx hy 0
  have hc := h.end_step he herr hx hy 1
  have hd := h.end_step he herr hx hy 2
  let F := fun k => dist (child c q t k x).1 (child c q t k y).1
  change F 1 ≤ 2*F 0+20*η*B at ha
  change F 2 ≤ 2*F 1+20*η*B at hc
  change F 3 ≤ 2*F 2+20*η*B at hd
  have hz : F 0 = 0 := by unfold F; rw [child_first,child_first,heq,dist_self]
  have hf := h.old_dist he 3 (h.child_mem hx 3) (h.child_mem hy 3)
  let a := c.F 3 (child c q t 3 x)
  let b := c.F 3 (child c q t 3 y)
  have hv : dist a b ≤ 188*η*B := by
    change dist a b ≤ 13/10 * F 3 + _ at hf
    have hl : dist (child c q t 3 x) (child c q t 3 y) ≤ 6*B := h.child_dist hx hy 3
    linarith only [ha,hc,hd,hz,hf,mul_le_mul_of_nonneg_left hl h.cfg.fast_nonneg]
  change dist (1-(1-a)/p) (1-(1-b)/p) ≤ _
  rw [Real.dist_eq,show (1-(1-a)/p)-(1-(1-b)/p) = (a-b)/p by ring,
    abs_div,abs_of_pos hr,div_le_iff₀ hr,← Real.dist_eq]
  exact hv.trans ((mul_le_mul_of_nonneg_left hb (by have := h.cfg.fast_nonneg; positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg h.cfg.fast_nonneg
      (dist_nonneg (x := x) (y := y))), mul_nonneg (mul_nonneg h.cfg.fast_nonneg ht) (dist_nonneg (x := x) (y := y))]))

theorem graph_jet (hz : z ∈ RoundBox.box r j) :
    let x := endData q t z
    ContDiffAt ℝ 2 c.graph x ∧ ‖fderiv ℝ c.graph x‖ ≤ 6 ∧ ‖second c.graph x‖ ≤ 1152*curvature r K M ε := by
  let x := endData q t z
  let L := ContinuousLinearMap.inl ℝ Ends Internal
  have hs := h.regular hz
  obtain ⟨ha,hb⟩ := h.bounds.smooth_solution hs.solves hs.inside hs.matching
  have hg : ContDiffAt ℝ 2 c.graph x := contDiffAt_id.prodMk ha
  have h₁ := h.bounds.norm_graph hb
  have h₂ := (h.jets hz).residual_bound h.bounds (h.inside _ hz)
  have hm : 0 ≤ curvature r K M ε := le_trans (norm_nonneg (second c.residualMap _)) h₂
  have hl : ∀ᶠ u in 𝓝 (c.graph x), dist u (c.graph x) ≤
      32 * dist (c.residualMap u) (c.residualMap (c.graph x)) := by
    filter_upwards [hs.inside] with u hu using h.bounds.lower hs.solves hu
  have he : c.residualMap ∘ c.graph =ᶠ[𝓝 x] L := by
    filter_upwards [hb] with u hu
    change (u,c.solution u-c.H u (c.solution u)) = (u,0)
    rw [hu.2,sub_self]
  refine ⟨hg,h₁,(implicit_second hs.matching hg hl he).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 32))
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by positivity) (by unfold curvature at hm;linarith)).trans (by unfold curvature;linarith)

theorem child_jet (hz : z ∈ RoundBox.box r j) (k : Fin 4) :
    ContDiffAt ℝ 2 (child c q t k) z ∧ ‖fderiv ℝ (child c q t k) z‖ ≤ 6*q ∧
      ‖second (child c q t k) z‖ ≤ 1152*curvature r K M ε*q^2 := by
  let L : Ends →L[ℝ] Ends := endLinear q t
  let R : RoundBox.Joint →L[ℝ] Ends := argLinear k
  have hL : ‖L‖ ≤ q := by
    have hb := norm_endLinear (S := Left) (U := Right) q t
    rwa [abs_of_pos h.cfg.qpos,abs_of_nonneg h.cfg.fast,max_eq_left h.cfg.tle] at hb
  have hR : ‖R‖ ≤ 1 := norm_argLinear k
  obtain ⟨h₀,h₁,h₂⟩ := h.graph_jet hz
  have hs : ContDiffAt ℝ 2 c.graph (L z) := h₀
  have hh : ContDiffAt ℝ 2 (c.graph ∘ L) z := hs.comp z L.contDiff.contDiffAt
  have h₃ : ‖fderiv ℝ (c.graph ∘ L) z‖ ≤ 6*q := by
    rw [fderiv_comp z (hs.differentiableAt (by decide)) L.differentiableAt,L.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h₁ hL
      (norm_nonneg _) (by norm_num))
  have h₂' : 0 ≤ 1152*curvature r K M ε := (norm_nonneg (second c.graph _)).trans h₂
  have h₄ : ‖second (c.graph ∘ L) z‖ ≤ 1152*curvature r K M ε*q^2 := by
    have hb := norm_second_comp hs L.contDiff.contDiffAt
    rw [second_linear,norm_zero,mul_zero,zero_add,L.fderiv] at hb
    exact hb.trans (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hL 2)
      (by positivity) h₂')
  have he : child c q t k = R ∘ (c.graph ∘ L) := rfl
  rw [he]
  refine ⟨R.contDiff.contDiffAt.comp z hh,?_,?_⟩
  · rw [fderiv_comp z R.differentiableAt (hh.differentiableAt (by decide)),R.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hR).trans h₃)
  · have hb := norm_second_comp (f := R) R.contDiff.contDiffAt hh
    rw [second_linear,@norm_zero (RoundBox.Joint →L[ℝ] RoundBox.Joint →L[ℝ] Ends) _,zero_mul,add_zero,R.fderiv] at hb
    exact hb.trans ((mul_le_of_le_one_left (norm_nonneg (second (c.graph ∘ L) z)) hR).trans h₄)

theorem stable_jet {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hz : z ∈ RoundBox.box r j) (ha : 6*q ≤ a)
    (k : Fin 4) {f : Ends → W}
    (h₁ : ContDiffAt ℝ 2 f (child c q t k z))
    (h₂ : ‖second f (child c q t k z)‖ ≤ 1)
    (hl : ∀ x ∈ RoundBox.box r k, ∀ y ∈ RoundBox.box r k, dist (f x) (f y) ≤ dist x y) :
    let T := recenter r a j (f ∘ child c q t k)
    ContDiffAt ℝ 2 T z ∧ ‖second T z‖ ≤ 1 := by
  have hr := h.cfg.qpos
  obtain ⟨hs,hd,hh⟩ := h.child_jet hz k
  have hi : RoundBox.box r k ∈ 𝓝 (child c q t k z) := h.old_open _ hz k
  have hF : ‖fderiv ℝ f (child c q t k z)‖ ≤ 1 := by
    apply norm_fderiv_le_of_lip' ℝ zero_le_one
    filter_upwards [hi] with x hx
    rw [one_mul,← dist_eq_norm,← dist_eq_norm]
    exact hl x hx _ (mem_of_mem_nhds hi)
  apply recenter_jet (h₁.comp z hs) (by linarith)
  apply (norm_second_comp h₁ hs).trans
  have hv := mul_le_of_le_one_left (norm_nonneg (second (child c q t k) z)) hF
  have hu := mul_le_of_le_one_left (sq_nonneg ‖fderiv ℝ (child c q t k) z‖) h₂
  exact (add_le_add (hv.trans hh) (hu.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2))).trans
    ((h.cfg.graph_bound ((norm_nonneg (second c.residualMap _)).trans
      ((h.jets hz).residual_bound h.bounds (h.inside _ hz)))).trans ha)

theorem stable_lip {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hz : z ∈ RoundBox.box r j) (hz' : z' ∈ RoundBox.box r j) (ha : 6*q ≤ a)
    (k : Fin 4) {f : Ends → W}
    (hl : ∀ x ∈ RoundBox.box r k, ∀ y ∈ RoundBox.box r k, dist (f x) (f y) ≤ dist x y) :
    let T := recenter r a j (f ∘ child c q t k)
    dist (T z) (T z') ≤ dist z z' := by
  apply recenter_dist (by linarith [h.cfg.qpos])
  have hh := hl _ (h.child_mem hz k) _ (h.child_mem hz' k)
  exact (hh.trans (h.child_dist hz hz' k)).trans
    ((mul_le_mul_of_nonneg_left (endData_dist h.cfg.fast h.cfg.tle z z') (by norm_num : (0:ℝ) ≤ 6)).trans
      (by linarith only [mul_le_mul_of_nonneg_right ha (dist_nonneg (x := z) (y := z'))]))

def Trace (F : Ends → ℝ) (r γ : ℝ) (j : Fin 4) : Prop :=
  ∀ x, |x-Tuning.center r j| ≤ RoundBox.radius r j → |deriv (slice F 0) x-1| ≤ γ

theorem slope (hz : z ∈ RoundBox.box r j)
    (hb : Trace (c.scaled p q t) r (1/10) j) :
    ‖fderiv ℝ (c.scaled p q t) z (1,0)‖ ≤ 5/4 := by
  let f := c.scaled p q t
  let u : Ends := (z.1,0)
  have hu : u ∈ RoundBox.box r j := ⟨hz.1,by simp [u]⟩
  have hu' : ‖fderiv ℝ f u (1,0)‖ ≤ 11/10 := by
    have hs := hb z.1 hz.1
    rw [(slice_deriv (h.scalar_jet hu).1).deriv] at hs
    change |fderiv ℝ f u (1,0)-1| ≤ 1/10 at hs
    rw [Real.norm_eq_abs]
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  have hdiff (y : Ends) (hy : y ∈ RoundBox.box r j) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((h.scalar_jet hy).1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hD := (box_convex r j).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun y hy => (h.scalar_jet hy).2) hu hz
  have hd : ‖z-u‖ ≤ 1 := by
    change max ‖z.1-z.1‖ ‖z.2-0‖ ≤ _
    rw [sub_self,norm_zero,sub_zero,max_eq_right (norm_nonneg _)]
    exact hz.2
  have hd' : ‖fderiv ℝ f z - fderiv ℝ f u‖ ≤ 1/10 :=
    hD.trans ((mul_le_mul h.cfg.scalar hd (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hw : ‖((1,0) : Ends)‖ = 1 := by simp [Prod.norm_def]
  have hh := (fderiv ℝ f z - fderiv ℝ f u).le_opNorm ((1,0) : Ends)
  rw [hw,mul_one] at hh
  apply (norm_le_norm_sub_add _ (fderiv ℝ f u (1,0))).trans
  exact (add_le_add (hh.trans hd') hu').trans (by norm_num)

theorem scaled_lip (hz : z ∈ RoundBox.box r j) (hz' : z' ∈ RoundBox.box r j)
    (hb : Trace (c.scaled p q t) r (1/10) j) :
    dist (c.scaled p q t z) (c.scaled p q t z') ≤ 5/4*dist z.1 z'.1 + 1/256*dist z z' := by
  let f := c.scaled p q t
  let u : Ends := (z'.1,z.2)
  have hu : u ∈ RoundBox.box r j := ⟨hz'.1,hz.2⟩
  have he := h.scaled_end (fun k => (h.old k).sensitive) h.cfg.error
  have hv : dist u z' ≤ dist z z' := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist z'.1 z'.1) (dist z.2 z'.2) ≤ _
    rw [dist_self,max_eq_right dist_nonneg]
    exact le_max_right _ _
  have hh := (he u hu z' hz' rfl).trans
    (mul_le_mul h.cfg.sensitivity hv dist_nonneg (by norm_num))
  refine (dist_triangle _ (f u) _).trans (add_le_add ?_ hh)
  let S := Metric.closedBall (Tuning.center r j) (RoundBox.radius r j)
  have hmem (x : ℝ) (hx : x ∈ S) : (x,z.2) ∈ RoundBox.box r j := by
    exact ⟨by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hx,hz.2⟩
  have hd (x : ℝ) (hx : x ∈ S) := slice_deriv (h.scalar_jet (hmem x hx)).1
  have hs (x : ℝ) (hx : x ∈ S) : ‖deriv (slice f z.2) x‖ ≤ 5/4 := by
    rw [(hd x hx).deriv]
    exact h.slope (hmem x hx) hb
  have hx : z.1 ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hz.1
  have hy : z'.1 ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hz'.1
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hs hy hx

theorem propagate (ha : 6*q ≤ a)
    (hb : Trace (c.scaled p q t) r (1/10) j) :
    Control (c.scaled p q t) (recenter r a j (c.L 0 ∘ child c q t 0))
      (recenter r a j (c.R 3 ∘ child c q t 3)) r η K j := by
  have hl (x : Ends) (hx : x ∈ RoundBox.box r 0) (y : Ends) (hy : y ∈ RoundBox.box r 0) :=
    ((h.old 0).lip x hx y hy).2.1
  have hr (x : Ends) (hx : x ∈ RoundBox.box r 3) (y : Ends) (hy : y ∈ RoundBox.box r 3) :=
    ((h.old 3).lip x hx y hy).2.2
  have hL (x : Ends) (hx : x ∈ RoundBox.box r j) :=
    h.stable_jet hx ha 0 (f := c.L 0)
      ((h.old 0).smooth _ (h.child_mem hx 0)).2.1
      ((h.old 0).second _ (h.child_mem hx 0)).2.1 hl
  have hR (x : Ends) (hx : x ∈ RoundBox.box r j) :=
    h.stable_jet hx ha 3 (f := c.R 3)
      ((h.old 3).smooth _ (h.child_mem hx 3)).2.2
      ((h.old 3).second _ (h.child_mem hx 3)).2.2 hr
  refine ⟨⟨recenter_base _ _ _ _,recenter_base _ _ _ _⟩,
    h.scaled_end (fun k => (h.old k).sensitive) h.cfg.error,?_,?_,?_⟩
  · intro x hx y hy
    exact ⟨h.scaled_lip hx hy hb,h.stable_lip hx hy ha 0 (f := c.L 0) hl,
      h.stable_lip hx hy ha 3 (f := c.R 3) hr⟩
  · intro x hx
    exact ⟨(h.scalar_jet hx).1,(hL x hx).1,(hR x hx).1⟩
  · intro x hx
    exact ⟨(h.scalar_jet hx).2,(hL x hx).2,(hR x hx).2⟩
end Matched

#print axioms Matched.propagate
#print axioms Matched.stable_jet
#print axioms Matched.scalar_jet
#print axioms Matched.scaled_end
end Closing.Fold.Perturb

