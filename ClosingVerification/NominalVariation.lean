module

public import ClosingVerification.NominalDomain
public import ClosingVerification.LinkResidual

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Derivative variation in the translated comparison tube and propagation
of the quantitative bounds on the old links in sections 5–6. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Nominal.RoundBox
open LinkRound Tuning DigitsReal
open LinkRound.Data (arg_le central track nominal_arg passage)
set_option maxHeartbeats 1100000
variable {r ϱ η ε t M a K : ℝ} {D : Scalar} {P : Passages} {c : Cells} {j k : Fin 4}
  {i : Fin 3} {z z' : Ends} {w : Internal}

/-- Derivative of the comparison path before rescaling the scalar output. -/
def path (r : ℝ) (D : Scalar) (P : Passages) (x : ℝ) : Joint :=
  (central Left Right r x,track Left Right r D P x)

private theorem run_speed {x : ℝ} (h : Round r ϱ D P) (hx : x ∈ intervals r) (n : ℕ)
    (hn : n ≤ 4) : |deriv (run r D P n) x| ≤ (4:ℝ)^n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let k : Fin 4 := ⟨n,hn⟩
    obtain ⟨j,hj⟩ := h.inside hx k
    let v := run r D P n x
    have hu : |v| ≤ 2 := by
      have hc := center_abs h.small.rpos h.small.rbound j
      change |v - Tuning.center r j| ≤ 3*r at hj
      rw [abs_le] at hc hj ⊢
      constructor <;> linarith [h.small.rbound]
    have ha := h.alpha k
    have hg := (coefficients h.small h.box h.tangent k).2
    have hp := h.kick_value k hu
    have hgu : |γ r D k * v| ≤ 101*ϱ*2 := by
      rw [abs_mul]
      exact mul_le_mul hg hu (abs_nonneg _) ((abs_nonneg _).trans hg)
    have hb : |kick r D k v - Tuning.center r j| ≤ 4*r := by
      change |v-Tuning.center r j| ≤ 3*r at hj
      simp only [abs_le] at ha hg hp hgu hj ⊢
      constructor <;> linarith [h.small.ratio,h.small.rpos]
    obtain ⟨hf,_,hs⟩ := h.arc k j _ hb
    obtain ⟨hu',hγ⟩ := h.kick_deriv k hu
    have hprev := (h.near hx n (by omega)).2
    have hm := (hf.hasDerivAt.comp v hu').comp x hprev.hasDerivAt
    have hi : |deriv (P k) (kick r D k v)| ≤ 2 := by
      rw [abs_le] at hs ⊢
      constructor <;> linarith [h.small.bound]
    have hd : |1+deriv D (Tuning.chart r k v)| ≤ 2 := by
      rw [abs_le] at hγ hg ⊢
      constructor <;> linarith [h.small.bound]
    change |deriv (run r D P (k.val+1)) x| ≤ _
    rw [run_next r D P k,stage,show k.val = n from rfl,hm.deriv,abs_mul,abs_mul,pow_succ']
    exact mul_le_mul ((mul_le_mul hi hd (abs_nonneg _) (by norm_num)).trans (by norm_num))
      (ih (by omega)) (abs_nonneg _) (by norm_num)

theorem path_speed {x : ℝ} (h : Round r ϱ D P) (hx : x ∈ intervals r) :
    DifferentiableAt ℝ (path r D P) x ∧ ‖deriv (path r D P) x‖ ≤ 512*r := by
  let f := path r D P
  have ha := (LinkRound.Data.central_smooth r (S := Left) (U := Right)).differentiable
    (by decide) x
  have hb := LinkRound.Data.track_diff (S := Left) (U := Right) h hx
  have hd : DifferentiableAt ℝ f x := ha.prodMk hb
  have hp := h.small.rpos
  have h₀ : HasDerivAt (central Left Right r) (r,0,0) x := by
    have hh := ((hasDerivAt_id' x).const_mul r).prodMk
      (hasDerivAt_const x ((0,0) : Left × Right))
    simpa only [central,mul_one] using! hh
  have h₁ : ‖deriv (track Left Right r D P) x‖ ≤ 512*r := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hk := (h.near hx i.succ.val i.succ.isLt.le).2
    have hv := ((chart_deriv r i.succ _).comp x hk.hasDerivAt).prodMk
      (hasDerivAt_const x ((0,0) : Left × Right))
    have he := (hasDerivAt_pi.mp hb.hasDerivAt i).unique hv
    rw [he]
    change max ‖r*width i.succ*deriv (run r D P i.succ.val) x‖ ‖(0 : Left × Right)‖ ≤ _
    rw [norm_zero,max_le_iff,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hp (width_pos _))]
    have hn : |deriv (run r D P i.succ.val) x| ≤ 256 :=
      (run_speed h hx i.succ.val i.succ.isLt.le).trans
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) i.succ.isLt.le).trans (by norm_num))
    exact ⟨(mul_le_mul_of_nonneg_left hn (mul_pos hp (width_pos _)).le).trans (by
      linarith [mul_le_mul_of_nonneg_left (width_bounds i.succ).2 hp.le]),by positivity⟩
  refine ⟨hd,?_⟩
  rw [show deriv (path r D P) x = _ from hd.hasDerivAt.unique (h₀.prodMk hb.hasDerivAt)]
  refine max_le ?_ h₁
  have hr : r ≤ 512*r := by linarith
  change ‖((r,0,0) : Ends)‖ ≤ _
  simpa [Prod.norm_def,abs_of_pos hp,max_eq_left hp.le] using hr

private theorem shifted_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Joint → E} {x : ℝ} {v : ℝ → Joint}
    (hx : DifferentiableAt ℝ v x) (hv : ‖deriv v x‖ ≤ 512*r)
    (hf : ∀ p, dist p (v x) ≤ 32*ε → ContDiffAt ℝ 2 f p ∧ ‖second f p‖ ≤ 1)
    (u : Joint) (hu : ‖u‖ ≤ 32*ε) :
    ‖deriv (fun y => f (v y+u)) x - deriv (fun y => f (v y)) x‖ ≤ 32*ε * (512*r) := by
  let S := Metric.closedBall (v x) (32*ε)
  have h₁ : v x ∈ S := Metric.mem_closedBall_self ((norm_nonneg _).trans hu)
  have h₂ : v x+u ∈ S := by
    unfold S
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact hu
  have hg (p : Joint) (hp : p ∈ S) : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf p hp).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd := (convex_closedBall (v x) (32*ε)).norm_image_sub_le_of_norm_fderiv_le hg
    (fun p hp => (hf p hp).2) h₁ h₂
  rw [add_sub_cancel_left,one_mul] at hd
  have hl := ((hf _ h₂).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
    (hx.hasDerivAt.add_const u)
  have hr := ((hf _ h₁).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt
  change ‖deriv (f ∘ fun y => v y + u) x - deriv (f ∘ v) x‖ ≤ _
  rw [hl.deriv,hr.deriv]
  exact ((fderiv ℝ f (v x+u)-fderiv ℝ f (v x)).le_opNorm (deriv v x)).trans
    (mul_le_mul (hd.trans hu) hv (norm_nonneg _) ((norm_nonneg _).trans hu))

namespace Row
variable (h : Row c r ϱ η ε D P j) {p : Joint}
include h

theorem along_path (hz : z ∈ box r j) (hp : dist p (path r D P z.1) ≤ 32*ε) :
    c.tube ∈ 𝓝 p ∧ ContDiffAt ℝ 2 c.residualMap p ∧
      ContDiffAt ℝ 2 (Function.uncurry c.terminal) p := by
  let u : Ends := (z.1,0,0)
  have hu : u ∈ box r j := ⟨hz.1,by simp [u]⟩
  have he : point r D P 0 u = path r D P z.1 := by
    simp [point,path,centerPath,endData,central,u]
  apply h.tube_regular le_rfl h.round.small.rpos.le hu
  rw [he]
  exact hp.trans (by unfold span; linarith [h.fast_nonneg])

def errors (c : Cells) (r : ℝ) (P : Passages) (p : Joint) : Internal :=
  fun i => (c.C i-comparison r P i) (cellArg c i p)

theorem error_bound (hp : c.tube ∈ 𝓝 p) :
    DifferentiableAt ℝ (errors c r P) p ∧ ‖fderiv ℝ (errors c r P) p‖ ≤ ε*2 := by
  have hm : p ∈ c.tube := mem_of_mem_nhds hp
  have ho (k : Fin 4) : oldArg k p ∈ box r k := by
    rw [← h.links]
    exact hm.1 k
  have hc (i : Fin 3) : OnBranch r i j (cellArg c i p) := by
    have hx := hm.2 i
    rw [h.cells] at hx
    exact hx
  have hd (i : Fin 3) : DifferentiableAt ℝ (c.C i - comparison r P i) (cellArg c i p) :=
    (((h.pass i).smooth _ (hc i)).differentiableAt (by decide)).sub
      (comparison_smooth h.round _ (hc i))
  have hg (i : Fin 3) := (h.input_smooth ho i).differentiableAt (by decide)
  have he : DifferentiableAt ℝ (errors c r P) p :=
    differentiableAt_pi.mpr fun i => (hd i).comp p (hg i)
  have hε := h.error_nonneg
  refine ⟨he,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let L : Internal →L[ℝ] Ends := ContinuousLinearMap.proj i
  have heq : L ∘ errors c r P = (c.C i-comparison r P i) ∘ cellArg c i := rfl
  have hlin := L.hasFDerivAt.comp p he.hasFDerivAt
  rw [heq] at hlin
  have hj : ‖fderiv ℝ (c.C i-comparison r P i) (cellArg c i p)‖ ≤ ε := by
    rw [fderiv_sub (((h.pass i).smooth _ (hc i)).differentiableAt (by decide))
      (comparison_smooth h.round _ (hc i)),← dist_eq_norm]
    exact ((h.pass i).jets _ (hc i)).2.1.le
  change (‖(L.comp (fderiv ℝ (errors c r P) p)) v‖ ≤ _)
  rw [← hlin.fderiv]
  rw [fderiv_comp p (hd i) (hg i)]
  have hbound : ‖fderiv ℝ (cellArg c i) p‖ ≤ 2 := h.bounds.norm_input hp i
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hj hbound (norm_nonneg _) hε)) (norm_nonneg _))

theorem path_id (x : ℝ) (hx : path r D P x ∈ c.tube) :
    (c.residualMap (path r D P x)).2 = -errors c r P (path r D P x) ∧
    Function.uncurry c.terminal (path r D P x) = LinkRound.Data.predicted r D P x := by
  let X := LinkRound.Data.inputs r D P x
  have hr := h.round.small.rpos
  have ho (k : Fin 4) : c.scalar k (X k) = X k + D (X k) := by
    have hm := hx.1 k
    dsimp only [path] at hm
    rw [nominal_arg,h.links] at hm
    exact h.old k _ (box_mem hr hm)
  constructor
  · funext i
    have hw := width_pos i.castSucc
    have he : X i.succ = passage r P i (c.scalar i.castSucc (X i.castSucc)) := by
      rw [ho]
      unfold X LinkRound.Data.inputs passage
      rw [show i.succ.val = i.castSucc.val+1 from rfl,run_next r D P i.castSucc]
      simp only [Function.comp_apply,stage,kick]
      congr 2
      rw [add_sub_right_comm,Tuning.chart,add_sub_cancel_left,add_div]
      field_simp
    have hx' : (cellArg c i (path r D P x)).1 = c.scalar i.castSucc (X i.castSucc) := by
      dsimp only [cellArg,path,LinkRound.Data.input]
      rw [nominal_arg]
      rfl
    change (X i.succ,0,0)-c.C i (cellArg c i (path r D P x)) =
      - (c.C i (cellArg c i (path r D P x)) -
        (passage r P i (cellArg c i (path r D P x)).1,0,0))
    rw [hx',he,neg_sub]
  · change c.F 3 (arg (central Left Right r x) (track Left Right r D P x) 3) = _
    rw [nominal_arg]
    change c.scalar 3 (X 3) = _
    rw [ho,LinkRound.Data.predicted,
      show run r D P 4 = stage r D P 3 ∘ run r D P 3 from run_next r D P 3]
    simp only [Function.comp_apply,stage,h.round.last,id_eq,kick,X,
      LinkRound.Data.inputs,Tuning.chart,Tuning.center]
    norm_num [digit,width]
    field_simp
    ring

/-- The derivative in the comparison solution is small before the
normalization by r. Hessians are required only on the comparison tube. -/
theorem variation_bound (hz : z ∈ box r j) (hr : r ≤ 1/20000)
    (hK : ∀ p : Joint, dist p (path r D P z.1) ≤ 32*ε →
      ‖second c.residualMap p‖ ≤ 1 ∧ ‖second (Function.uncurry c.terminal) p‖ ≤ 1)
    (hw : ‖w‖ ≤ 32*ε) :
    ‖deriv (c.frozen r D P w) z.1‖ ≤ ε ∧ |deriv (c.discrepancy r D P w) z.1| ≤ ε := by
  let v := path r D P
  let x := z.1
  let u : Joint := (0,w)
  have hu : ‖u‖ ≤ 32*ε := by
    change max ‖(0 : Ends)‖ ‖w‖ ≤ _
    rw [norm_zero,max_eq_right (norm_nonneg _)]
    exact hw
  have hε := h.error_nonneg
  have hp := h.round.small.rpos
  have hz' : dist (v x) (v x) ≤ 32*ε := by rw [dist_self]; positivity
  have hw' : dist (v x + u) (v x) ≤ 32*ε := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hu
  have h0 := h.along_path hz hz'
  have h1 := h.along_path hz hw'
  obtain ⟨hx,hs⟩ := path_speed h.round (box_mem hp hz)
  have he : ∀ᶠ y in 𝓝 x, v y ∈ c.tube := hx.continuousAt.tendsto.eventually h0.1
  let R := c.residualMap
  let T := Function.uncurry c.terminal
  have hv : DifferentiableAt ℝ (fun y => v y + u) x := hx.add_const u
  have hR0 : DifferentiableAt ℝ (fun y => R (v y)) x :=
    (h0.2.1.differentiableAt (by decide)).comp x hx
  have hR1 : DifferentiableAt ℝ (R ∘ fun y => v y+u) x :=
    (h1.2.1.differentiableAt (by decide)).comp x hv
  have hT0 : DifferentiableAt ℝ (fun y => T (v y)) x :=
    (h0.2.2.differentiableAt (by decide)).comp x hx
  have hT1 : DifferentiableAt ℝ (T ∘ fun y => v y+u) x :=
    (h1.2.2.differentiableAt (by decide)).comp x hv
  constructor
  · have hd := shifted_diff (f := R) hx hs
      (fun p hq => ⟨(h.along_path hz hq).2.1,(hK p hq).1⟩) u hu
    have hbase : ‖(deriv (fun y => R (v y)) x).2‖ ≤ ε*2*(512*r) := by
      obtain ⟨he₀,he₁⟩ := h.error_bound h0.1
      have hh : HasDerivAt (fun y => (R (v y)).2)
          (-(fderiv ℝ (errors c r P) (v x) (deriv v x))) x := by
        apply (he₀.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).neg.congr_of_eventuallyEq
        filter_upwards [he] with y hy using (h.path_id y hy).1
      let L := ContinuousLinearMap.snd ℝ Ends Internal
      have hh' : HasDerivAt (fun y => (R (v y)).2) (deriv (fun y => R (v y)) x).2 x :=
        L.hasFDerivAt.comp_hasDerivAt x hR0.hasDerivAt
      rw [hh'.unique hh,norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul he₁ hs (norm_nonneg _)
        (by positivity))
    let L := ContinuousLinearMap.snd ℝ Ends Internal
    have hf : HasDerivAt (c.frozen r D P w) (-(deriv (fun y => R (v y+u)) x).2) x := by
      apply ((L.hasFDerivAt.comp_hasDerivAt x hR1.hasDerivAt).neg).congr_of_eventuallyEq
      exact Eventually.of_forall fun y => by
        change c.H (central Left Right r y) (track Left Right r D P y+w) -
          (track Left Right r D P y + w) =
          -((track Left Right r D P y+w) -
            c.H (central Left Right r y + 0) (track Left Right r D P y+w))
        rw [add_zero,neg_sub]
    rw [hf.deriv,norm_neg]
    refine (norm_le_norm_sub_add _ (deriv (fun y => R (v y)) x).2).trans ?_
    have hd' : ‖(deriv (fun y => R (v y+u)) x).2 - (deriv (fun y => R (v y)) x).2‖ ≤
        32*ε*(512*r) := (le_max_right _ _).trans hd
    linarith only [hbase,hd',mul_le_mul_of_nonneg_right hr hε,hε]
  · have hd := shifted_diff (f := T) hx hs
      (fun p hq => ⟨(h.along_path hz hq).2.2,(hK p hq).2⟩) u hu
    have hf : c.discrepancy r D P w =ᶠ[𝓝 x] ((T ∘ fun y => v y+u)-(fun y => T (v y))) := by
      filter_upwards [he] with y hy
      change c.terminal (central Left Right r y) (track Left Right r D P y+w) -
        LinkRound.Data.predicted r D P y =
        c.terminal (central Left Right r y + 0) (track Left Right r D P y+w) -
          Function.uncurry c.terminal (path r D P y)
      rw [add_zero,(h.path_id y hy).2]
    rw [hf.deriv_eq,(hT1.hasDerivAt.sub hT0.hasDerivAt).deriv,← Real.norm_eq_abs]
    exact hd.trans (by linarith only [mul_le_mul_of_nonneg_right hr hε,hε])

theorem solve_round (hz : z ∈ box r j) (hr : r ≤ 1/20000) (hs : 65*ε ≤ r*ϱ/8)
    (hK : ∀ p : Joint, dist p (path r D P z.1) ≤ 32*ε →
      ‖second c.residualMap p‖ ≤ 1 ∧ ‖second (Function.uncurry c.terminal) p‖ ≤ 1) :
    c.Certified r ϱ ε D P z.1 :=
  h.certified_of_variation hz hs fun _ hw => h.variation_bound hz hr hK hw
end Row

/-- Separation of the two prescribed fast ends. The parameter η is the
small end sensitivity and ε is the smaller cell error. -/
def EndBound (g : Ends → ℝ) (r η : ℝ) (j : Fin 4) : Prop :=
  ∀ x ∈ box r j, ∀ y ∈ box r j, x.1 = y.1 → dist (g x) (g y) ≤ η*dist x y

theorem EndBound.fast {g : Ends → ℝ} (he : EndBound g r η j) (hη : 0 ≤ η)
    (hz : z ∈ box r j) : dist (g z) (g (z.1,0,0)) ≤ η := by
  have hm : (z.1,(0,0)) ∈ box r j := ⟨hz.1,by simp⟩
  have hd : dist z (z.1,0,0) ≤ 1 := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    change dist z.2 0 ≤ 1
    rw [dist_zero_right]
    exact hz.2
  exact (he _ hz _ hm rfl).trans (mul_le_of_le_one_right hη hd)

def child (c : Cells) (r t : ℝ) (k : Fin 4) (x : Ends) : Ends :=
  oldArg k (c.graph (endData r t x))

theorem child_first (c : Cells) (r t : ℝ) (x : Ends) :
    (child c r t 0 x).1 = r*x.1 := rfl

theorem child_next (c : Cells) (r t : ℝ) (x : Ends) (i : Fin 3) :
    (child c r t i.succ x).1 = (c.solution (endData r t x) i).1 := by
  fin_cases i <;> rfl

namespace Row
variable (h : Row c r ϱ η ε D P j)
include h

theorem child_mem (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (k : Fin 4) :
    child c r t k z ∈ box r k := by
  rw [← h.links]
  exact ((h.encloses ht ht' hz).solve h.bounds).1.1 k

theorem child_dist (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (hz' : z' ∈ box r j)
    (k : Fin 4) : dist (child c r t k z) (child c r t k z') ≤
      6 * dist (endData r t z) (endData r t z') := by
  have hi := (h.encloses ht ht' hz).solve h.bounds
  have hj := (h.encloses ht ht' hz').solve h.bounds
  exact h.bounds.sublink hi.1 hj.1 hi.2 hj.2 k

theorem old_dist (he : ∀ k, EndBound (c.F k) r η k) (k : Fin 4)
    {x y : Ends} (hx : x ∈ box r k) (hy : y ∈ box r k) :
    dist (c.F k x) (c.F k y) ≤ 13/10*dist x.1 y.1 + η*dist x y := by
  let u : Ends := (y.1,x.2)
  have hu : u ∈ box r k := ⟨hy.1,hx.2⟩
  have ha := (h.lip k x hx u hu).1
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
    (hb.trans (mul_le_mul_of_nonneg_left hv h.fast_nonneg))

theorem cell_dist (i : Fin 3) {x y : Arguments} (hx : OnBranch r i j x)
    (hy : OnBranch r i j y) :
    dist (c.C i x) (c.C i y) ≤ 6/5 * dist x.1 y.1 + ε*dist x y := by
  let f := comparison r P i
  have hd (w : Arguments) (hw : OnBranch r i j w) : DifferentiableAt ℝ (c.C i) w :=
    ((h.pass i).smooth w hw).differentiableAt (by decide)
  have hf (w : Arguments) (hw : OnBranch r i j w) : DifferentiableAt ℝ f w :=
    comparison_smooth h.round w hw
  have hj (w : Arguments) (hw : OnBranch r i j w) : ‖fderiv ℝ (c.C i-f) w‖ ≤ ε := by
    rw [fderiv_sub (hd w hw) (hf w hw),← dist_eq_norm]
    exact ((h.pass i).jets w hw).2.1.le
  have hm := (branch_convex r i j).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hd w hw).sub (hf w hw)) hj
    (show y ∈ {w | OnBranch r i j w} from hy) hx
  have hl : dist (f x) (f y) ≤ 6/5 * dist x.1 y.1 := comparison_dist h.round hx hy
  rw [dist_eq_norm] at hl ⊢
  rw [dist_eq_norm x y]
  rw [show c.C i x - c.C i y = (f x-f y) + ((c.C i-f) x - (c.C i-f) y) by
    simp only [Pi.sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add hl hm)

theorem end_step (he : ∀ k, EndBound (c.F k) r η k) (herr : ε ≤ η)
    (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (hz' : z' ∈ box r j) (i : Fin 3) :
    let B := dist (endData r t z) (endData r t z')
    dist (child c r t i.succ z).1 (child c r t i.succ z').1 ≤
      2 * dist (child c r t i.castSucc z).1 (child c r t i.castSucc z').1 + 20*η*B := by
  let p := c.graph (endData r t z)
  let q := c.graph (endData r t z')
  let x := cellArg c i p
  let y := cellArg c i q
  let B := dist (endData r t z) (endData r t z')
  let a := child c r t i.castSucc z
  let b := child c r t i.castSucc z'
  have hp := (h.encloses ht ht' hz).solve h.bounds
  have hq := (h.encloses ht ht' hz').solve h.bounds
  have hx : OnBranch r i j x := by
    have hx := hp.1.2 i
    rw [h.cells] at hx
    exact hx
  have hy : OnBranch r i j y := by
    have hy := hq.1.2 i
    rw [h.cells] at hy
    exact hy
  have hd : dist p q ≤ 6*B := by
    rw [Prod.dist_eq]
    exact max_le (show B ≤ 6*B by linarith [show 0 ≤ B from dist_nonneg])
      (h.bounds.boundary hp.1 hq.1 hp.2 hq.2)
  have hxy : dist x y ≤ 2*(6*B) := (h.bounds.dist_input
    (show q ∈ c.tube from hq.1) (show p ∈ c.tube from hp.1) i).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hs : dist x.1 y.1 ≤ 13/10*dist a.1 b.1 + η*(6*B) :=
    (h.old_dist he _ (h.child_mem ht ht' hz _) (h.child_mem ht ht' hz' _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.child_dist ht ht' hz hz' _) h.fast_nonneg))
  have hf := h.cell_dist i hx hy
  have h₁ : c.C i x = c.solution (endData r t z) i := congrFun hp.2 i
  have h₂ : c.C i y = c.solution (endData r t z') i := congrFun hq.2 i
  rw [child_next,child_next,← h₁,← h₂]
  refine (le_max_left _ _).trans (hf.trans ?_)
  change _ ≤ 2 * dist a.1 b.1 + 20*η*B
  linarith only [hs,mul_le_mul herr hxy dist_nonneg h.fast_nonneg,
    dist_nonneg (x := a.1) (y := b.1),mul_nonneg h.fast_nonneg (show 0 ≤ B from dist_nonneg)]

theorem scaled_end (he : ∀ k, EndBound (c.F k) r η k) (herr : ε ≤ η)
    (ht : 0 ≤ t) (ht' : 256*t ≤ r) : EndBound (c.scaled r r t) r η j := by
  intro x hx y hy heq
  have hu : t ≤ r := by linarith
  have hr := h.round.small.rpos
  let B := dist (endData r t x) (endData r t y)
  have hb : B ≤ t * dist x y := by
    unfold B
    rw [endData,endData,Prod.dist_eq]
    dsimp only
    rw [heq,dist_self,max_eq_right dist_nonneg]
    change dist (t • x.2) (t • y.2) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht
  have ha := h.end_step he herr ht hu hx hy 0
  have hc := h.end_step he herr ht hu hx hy 1
  have hd := h.end_step he herr ht hu hx hy 2
  let F := fun k => dist (child c r t k x).1 (child c r t k y).1
  change F 1 ≤ 2*F 0+20*η*B at ha
  change F 2 ≤ 2*F 1+20*η*B at hc
  change F 3 ≤ 2*F 2+20*η*B at hd
  have hz : F 0 = 0 := by unfold F; rw [child_first,child_first,heq,dist_self]
  have hf := h.old_dist he 3 (h.child_mem ht hu hx 3) (h.child_mem ht hu hy 3)
  let a := c.F 3 (child c r t 3 x)
  let b := c.F 3 (child c r t 3 y)
  have hv : dist a b ≤ 188*η*B := by
    change dist a b ≤ 13/10 * F 3 + _ at hf
    have hl : dist (child c r t 3 x) (child c r t 3 y) ≤ 6*B := h.child_dist ht hu hx hy 3
    linarith only [ha,hc,hd,hz,hf,mul_le_mul_of_nonneg_left hl h.fast_nonneg]
  change dist (1-(1-a)/r) (1-(1-b)/r) ≤ _
  rw [Real.dist_eq,show (1-(1-a)/r)-(1-(1-b)/r) = (a-b)/r by ring,
    abs_div,abs_of_pos hr,div_le_iff₀ hr,← Real.dist_eq]
  exact hv.trans ((mul_le_mul_of_nonneg_left hb (by have := h.fast_nonneg; positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg h.fast_nonneg
      (dist_nonneg (x := x) (y := y))), mul_nonneg (mul_nonneg h.fast_nonneg ht) (dist_nonneg (x := x) (y := y))]))

end Row

/-- A scalar second derivative agrees in norm with its bilinear version. -/
private theorem scalar_hessian {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ‖second f x‖ ≤ |deriv (deriv f) x| := by
  have hh := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have he := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)
  have h₀ : deriv (deriv f) x = second f x 1 1 := by
    change fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 = _
    rw [he.fderiv]
    simp [second]
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h₁ : second f x v w = v • w • second f x 1 1 := by
    have e : second f x (v • (1:ℝ)) (w • (1:ℝ)) = v • w • second f x 1 1 := by
      rw [map_smul (second f x) v, map_smul (v • second f x 1) w]
      change w • v • second f x 1 1 = _
      exact smul_comm w v _
    simpa using e
  rw [h₁,← h₀,norm_smul,norm_smul,Real.norm_eq_abs (deriv (deriv f) x)]
  exact le_of_eq (by ring)

/-- Full first- and second-order data needed from the preceding link.
The end sensitivity is distinguished from its much larger total slope. -/
structure Control (F : Ends → ℝ) (L : Ends → Right) (R : Ends → Left)
    (r η K : ℝ) (j : Fin 4) : Prop where
  centered : L (base r j) = 0 ∧ R (base r j) = 0
  sensitive : EndBound F r η j
  lip : ∀ x ∈ box r j, ∀ y ∈ box r j,
    dist (F x) (F y) ≤ 5/4*dist x.1 y.1 + 1/256*dist x y ∧
    dist (L x) (L y) ≤ dist x y ∧ dist (R x) (R y) ≤ dist x y
  smooth : ∀ x ∈ box r j, ContDiffAt ℝ 2 F x ∧ ContDiffAt ℝ 2 L x ∧ ContDiffAt ℝ 2 R x
  second : ∀ x ∈ box r j, ‖LinkRound.second F x‖ ≤ K*r^2 ∧
    ‖LinkRound.second L x‖ ≤ 1 ∧ ‖LinkRound.second R x‖ ≤ 1

structure Sizes (r η ε K M : ℝ) : Prop where
  small : 147456*r ≤ 1
  sensitivity : η ≤ 1/256
  nonneg : 0 ≤ ε
  error : ε ≤ η
  forced : M*r + ε*(1+1) ≤ (M+2)*r
  curve : 147456*(M+2) ≤ K
  scalar : K*r^2 ≤ 1/10
  total : 2*(K*r^2) + ε*1 + 4*(M*r+ε) ≤ 1
  margin : η + 2*span η ε ≤ r^2/2

structure Curved (c : Cells) (r ϱ η ε K M : ℝ) (D : Scalar) (P : Passages) (j : Fin 4) : Prop where
  row : Row c r ϱ η ε D P j
  sizes : Sizes r η ε K M
  old : ∀ k, Control (c.F k) (c.L k) (c.R k) r η K k
  passage : ∀ i : Fin 3, ∀ y, |unchart r i y-Tuning.center r j| < 4*r →
    ContDiffAt ℝ 2 (LinkRound.Data.passage r P i) y ∧
    |deriv (deriv (LinkRound.Data.passage r P i)) y| ≤ M*r

namespace Curved
variable (g : Curved c r ϱ η ε K M D P j) {p : Joint}
include g

theorem cell_jet (i : Fin 3) {x : Arguments} (hx : OnBranch r i j x)
    (hi : |unchart r i x.1-Tuning.center r j| < 4*r) :
    LinkRound.Data.CellJet (c.C i) x (M*r) ε := by
  obtain ⟨hf,hk⟩ := g.passage i x.1 hi
  have hc := (g.row.pass i).smooth x hx
  have hj := (g.row.pass i).jets x hx
  have hs := (comparison_slope g.row.round (i := i) (j := j) (y := x.1) hx.1).2
  rw [Real.norm_eq_abs] at hs
  have hd : ContDiffAt ℝ 2 (comparison r P i) x :=
    (hf.comp x contDiffAt_fst).prodMk contDiffAt_const
  apply LinkRound.Data.CellJet.of_comparison hc hf g.row.error_nonneg
    (by linarith [g.row.error_small]) (by linarith) ((scalar_hessian hf).trans hk)
  · change ‖fderiv ℝ (c.C i-comparison r P i) x‖ ≤ _
    rw [fderiv_sub (hc.differentiableAt (by decide)) (hd.differentiableAt (by decide)),
      ← dist_eq_norm]
    exact hj.2.1.le
  · change ‖second (c.C i-comparison r P i) x‖ ≤ _
    rw [second_sub hc hd,← dist_eq_norm]
    exact hj.2.2.le

theorem jets (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) :
    LinkRound.Data.Jets c p (K*r^2) 1 (M*r) ε := by
  have ho := g.row.old_mem ht ht' hz hp
  have hs (k : Fin 4) := (g.old k).smooth _ (ho k)
  have hh (k : Fin 4) := (g.old k).second _ (ho k)
  refine ⟨g.row.error_nonneg,fun k => ⟨(hs k).1,(hh k).1⟩,
    fun k => ⟨(hs k).2.1,(hh k).2.1⟩,fun k => ⟨(hs k).2.2,(hh k).2.2⟩,?_⟩
  intro i
  have hc := mem_of_mem_nhds (g.row.cell_open ht ht' hz hp i)
  rw [g.row.cells] at hc
  exact g.cell_jet i hc (g.row.transfer_margin hz i (g.row.cell_input ht ht' hz hp i))

theorem tube_curvature (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) :
    ‖second c.residualMap p‖ ≤ 1 ∧ ‖second (Function.uncurry c.terminal) p‖ ≤ 1 := by
  have hj := g.jets ht ht' hz hp
  have hm := (g.row.tube_regular ht ht' hz hp).1
  exact ⟨(hj.residual_bound g.row.bounds hm).trans g.sizes.total,
    hj.terminal_bound.2.trans (by linarith [g.sizes.scalar])⟩

theorem certified (hz : z ∈ box r j) (hs : 65*ε ≤ r*ϱ/8) :
    c.Certified r ϱ ε D P z.1 := by
  have hr := g.row.round.small.rpos
  refine g.row.solve_round hz (by linarith [g.sizes.small]) hs ?_
  intro p hp
  let u : Ends := (z.1,0,0)
  have hu : u ∈ box r j := ⟨hz.1,by simp [u]⟩
  apply g.tube_curvature le_rfl hr.le hu
  rw [show point r D P 0 u = path r D P z.1 by
    simp [point,path,centerPath,endData,central,u]]
  exact hp.trans (by unfold span; linarith [g.row.fast_nonneg])

theorem graph_dist (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    dist (c.graph (endData r t z)) (point r D P t z) ≤ span η ε := by
  rw [LinkRound.Data.graph,point,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact (g.row.regular_full ht ht' hz).2

theorem scalar_jet (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    ContDiffAt ℝ 2 (c.scaled r r t) z ∧ ‖second (c.scaled r r t) z‖ ≤ K*r^2 := by
  have hj := g.jets ht ht' hz (g.graph_dist ht ht' hz)
  have hs := (g.row.regular_full ht ht' hz).1
  exact ⟨g.row.bounds.smooth_scaled hs r,
    hj.tuning g.row.bounds hs.solves hs.inside g.row.round.small.rpos ht ht'
      g.sizes.small g.sizes.forced g.sizes.curve⟩

end Curved

/- Recentering at the prescribed scalar midpoint. -/
section Stable
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
def recenter (r a : ℝ) (j : Fin 4) (f : Ends → W) (x : Ends) :=
  a⁻¹ • (f x - f (base r j))

theorem recenter_base (r a : ℝ) (j : Fin 4) (f : Ends → W) :
    recenter r a j f (base r j) = 0 := by simp [recenter]

theorem recenter_dist {f : Ends → W} (ha : 0 < a)
    (hd : dist (f z) (f z') ≤ a*dist z z') :
    dist (recenter r a j f z) (recenter r a j f z') ≤ dist z z' := by
  rw [recenter,recenter,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← dist_eq_norm]
  exact (inv_mul_le_iff₀ ha).mpr hd

theorem recenter_jet {f : Ends → W} (hs : ContDiffAt ℝ 2 f z) (ha : 0 < a)
    (hd : ‖second f z‖ ≤ a) :
    ContDiffAt ℝ 2 (recenter r a j f) z ∧ ‖second (recenter r a j f) z‖ ≤ 1 := by
  let L : W →L[ℝ] W := a⁻¹ • ContinuousLinearMap.id ℝ W
  let g : Ends → W := fun _ => f (base r j)
  have hg : ContDiffAt ℝ 2 g z := contDiffAt_const
  have he : second g z = 0 := by simp [second,g]
  have hL : ‖L‖ ≤ a⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖a⁻¹ • u‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a⁻¹)]
  change ContDiffAt ℝ 2 (L ∘ (f-g)) z ∧ ‖second (L ∘ (f-g)) z‖ ≤ 1
  refine ⟨L.contDiff.contDiffAt.comp z (hs.sub hg),?_⟩
  have hb := norm_second_comp (f := L) (g := f-g) L.contDiff.contDiffAt (hs.sub hg)
  rw [second_linear,second_sub hs hg,he,sub_zero,@norm_zero (W →L[ℝ] W →L[ℝ] W) _,zero_mul,add_zero,L.fderiv] at hb
  exact hb.trans ((mul_le_mul hL hd (norm_nonneg (second f z)) (by positivity)).trans_eq
    (inv_mul_cancel₀ ha.ne'))
end Stable

namespace Curved
variable (g : Curved c r ϱ η ε K M D P j)
include g

theorem graph_jet (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    let x := endData r t z
    ContDiffAt ℝ 2 c.graph x ∧ ‖fderiv ℝ c.graph x‖ ≤ 6 ∧ ‖second c.graph x‖ ≤ 1152 := by
  let x := endData r t z
  let L := ContinuousLinearMap.inl ℝ Ends Internal
  have hs := (g.row.regular_full ht ht' hz).1
  obtain ⟨ha,hb⟩ := g.row.bounds.smooth_solution hs.solves hs.inside hs.matching
  have hg : ContDiffAt ℝ 2 c.graph x := contDiffAt_id.prodMk ha
  have h₁ := g.row.bounds.norm_graph hb
  have h₂ := (g.tube_curvature ht ht' hz (g.graph_dist ht ht' hz)).1
  have hl : ∀ᶠ u in 𝓝 (c.graph x), dist u (c.graph x) ≤
      32 * dist (c.residualMap u) (c.residualMap (c.graph x)) := by
    filter_upwards [hs.inside] with u hu using g.row.bounds.lower hs.solves hu
  have he : c.residualMap ∘ c.graph =ᶠ[𝓝 x] L := by
    filter_upwards [hb] with u hu
    change (u,c.solution u-c.H u (c.solution u)) = (u,0)
    rw [hu.2,sub_self]
  refine ⟨hg,h₁,(implicit_second hs.matching hg hl he).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 32))
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by positivity) (by positivity)).trans (by norm_num)

theorem child_jet (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (k : Fin 4) :
    ContDiffAt ℝ 2 (child c r t k) z ∧ ‖fderiv ℝ (child c r t k) z‖ ≤ 6*r ∧
      ‖second (child c r t k) z‖ ≤ 1152*r^2 := by
  let L : Ends →L[ℝ] Ends := endLinear r t
  let R : Joint →L[ℝ] Ends := argLinear k
  have hL : ‖L‖ ≤ r := by
    have hb := norm_endLinear (S := Left) (U := Right) r t
    rwa [abs_of_nonneg (ht.trans ht'),abs_of_nonneg ht,max_eq_left ht'] at hb
  have hR : ‖R‖ ≤ 1 := norm_argLinear k
  obtain ⟨h₀,h₁,h₂⟩ := g.graph_jet ht ht' hz
  have hs : ContDiffAt ℝ 2 c.graph (L z) := h₀
  have hh : ContDiffAt ℝ 2 (c.graph ∘ L) z := hs.comp z L.contDiff.contDiffAt
  have h₃ : ‖fderiv ℝ (c.graph ∘ L) z‖ ≤ 6*r := by
    rw [fderiv_comp z (hs.differentiableAt (by decide)) L.differentiableAt,L.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h₁ hL
      (norm_nonneg _) (by norm_num))
  have h₄ : ‖second (c.graph ∘ L) z‖ ≤ 1152*r^2 := by
    have hb := norm_second_comp hs L.contDiff.contDiffAt
    rw [second_linear,norm_zero,mul_zero,zero_add,L.fderiv] at hb
    exact hb.trans (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hL 2)
      (by positivity) (by norm_num))
  have he : child c r t k = R ∘ (c.graph ∘ L) := rfl
  rw [he]
  refine ⟨R.contDiff.contDiffAt.comp z hh,?_,?_⟩
  · rw [fderiv_comp z R.differentiableAt (hh.differentiableAt (by decide)),R.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hR).trans h₃)
  · have hb := norm_second_comp (f := R) R.contDiff.contDiffAt hh
    rw [second_linear,@norm_zero (Joint →L[ℝ] Joint →L[ℝ] Ends) _,zero_mul,add_zero,R.fderiv] at hb
    exact hb.trans ((mul_le_of_le_one_left (norm_nonneg (second (c.graph ∘ L) z)) hR).trans h₄)

theorem stable_jet {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (ha : 6*r ≤ a)
    (k : Fin 4) {f : Ends → W}
    (h₁ : ContDiffAt ℝ 2 f (child c r t k z))
    (h₂ : ‖second f (child c r t k z)‖ ≤ 1)
    (hl : ∀ x ∈ box r k, ∀ y ∈ box r k, dist (f x) (f y) ≤ dist x y) :
    let T := recenter r a j (f ∘ child c r t k)
    ContDiffAt ℝ 2 T z ∧ ‖second T z‖ ≤ 1 := by
  have hr := g.row.round.small.rpos
  obtain ⟨hs,hd,hh⟩ := g.child_jet ht ht' hz k
  have hi : box r k ∈ 𝓝 (child c r t k z) := g.row.old_open ht ht' hz (g.graph_dist ht ht' hz) k
  have hF : ‖fderiv ℝ f (child c r t k z)‖ ≤ 1 := by
    apply norm_fderiv_le_of_lip' ℝ zero_le_one
    filter_upwards [hi] with x hx
    rw [one_mul,← dist_eq_norm,← dist_eq_norm]
    exact hl x hx _ (mem_of_mem_nhds hi)
  apply recenter_jet (h₁.comp z hs) (by linarith)
  apply (norm_second_comp h₁ hs).trans
  have hv := mul_le_of_le_one_left (norm_nonneg (second (child c r t k) z)) hF
  have hu := mul_le_of_le_one_left (sq_nonneg ‖fderiv ℝ (child c r t k) z‖) h₂
  exact (add_le_add (hv.trans hh) (hu.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2))).trans
    (by linarith only [mul_le_mul_of_nonneg_right g.sizes.small hr.le,ha,hr])

theorem stable_lip {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (hz' : z' ∈ box r j) (ha : 6*r ≤ a)
    (k : Fin 4) {f : Ends → W}
    (hl : ∀ x ∈ box r k, ∀ y ∈ box r k, dist (f x) (f y) ≤ dist x y) :
    let T := recenter r a j (f ∘ child c r t k)
    dist (T z) (T z') ≤ dist z z' := by
  apply recenter_dist (by linarith [g.row.round.small.rpos])
  have hh := hl _ (g.row.child_mem ht ht' hz k) _ (g.row.child_mem ht ht' hz' k)
  exact (hh.trans (g.row.child_dist ht ht' hz hz' k)).trans
    ((mul_le_mul_of_nonneg_left (endData_dist ht ht' z z') (by norm_num : (0:ℝ) ≤ 6)).trans
      (by linarith only [mul_le_mul_of_nonneg_right ha (dist_nonneg (x := z) (y := z'))]))

end Curved

theorem box_convex (r : ℝ) (j : Fin 4) : Convex ℝ (box r j) := by
  have he : box r j = Metric.closedBall (Tuning.center r j) (radius r j) ×ˢ
      (Metric.closedBall (0 : Left × Right) 1) := by
    ext z
    simp [box,Metric.mem_closedBall,Real.dist_eq]
  rw [he]
  exact (convex_closedBall _ _).prod (convex_closedBall _ _)

def slice (f : Ends → ℝ) (v : Left × Right) (x : ℝ) : ℝ := f (x,v)

theorem slice_deriv {f : Ends → ℝ} {x : ℝ} {v : Left × Right}
    (hf : ContDiffAt ℝ 2 f (x,v)) :
    HasDerivAt (slice f v) (fderiv ℝ f (x,v) (1,0)) x :=
  (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v))

/-- The tuned scalar displacement is specified locally along the interval.
An equality on a neighborhood gives the right jet also at either endpoint. -/
def Tuned (f : Ends → ℝ) (r ϱ : ℝ) (j : Fin 4) : Prop :=
  ∃ E : Scalar, jet E ∈ Tuning.box (1000*ϱ) (100*ϱ) ∧ Tangent r ϱ E ∧
    ∀ x, |x-Tuning.center r j| ≤ radius r j →
      E =ᶠ[𝓝 x] fun y => slice f 0 y - y

namespace Curved
variable (g : Curved c r ϱ η ε K M D P j)
include g

theorem slope (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hb : Tuned (c.scaled r r t) r ϱ j) :
    ‖fderiv ℝ (c.scaled r r t) z (1,0)‖ ≤ 5/4 := by
  let f := c.scaled r r t
  let u : Ends := (z.1,0)
  have hu : u ∈ box r j := ⟨hz.1,by simp [u]⟩
  obtain ⟨E,hb,he,hq⟩ := hb
  have h₁ := (he z.1 (box_mem g.row.round.small.rpos hz)).2
  have h₂ : |deriv E 0| ≤ 100*ϱ := abs_le.mpr ⟨hb.1.2,hb.2.2⟩
  have hu' : ‖fderiv ℝ f u (1,0)‖ ≤ 11/10 := by
    have h₃ := slice_deriv (g.scalar_jet ht ht' hu).1
    have he' : deriv E z.1 = fderiv ℝ f u (1,0)-1 :=
      (hq _ hz.1).deriv_eq.trans (h₃.sub (hasDerivAt_id' z.1)).deriv
    rw [he'] at h₁
    change |fderiv ℝ f u (1,0)-1-deriv E 0| ≤ ϱ at h₁
    rw [Real.norm_eq_abs]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [g.row.round.small.bound]
  have hdiff (y : Ends) (hy : y ∈ box r j) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((g.scalar_jet ht ht' hy).1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hD := (box_convex r j).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun y hy => (g.scalar_jet ht ht' hy).2) hu hz
  have hd : ‖z-u‖ ≤ 1 := by
    change max ‖z.1-z.1‖ ‖z.2-0‖ ≤ _
    rw [sub_self,norm_zero,sub_zero,max_eq_right (norm_nonneg _)]
    exact hz.2
  have hd' : ‖fderiv ℝ f z - fderiv ℝ f u‖ ≤ 1/10 :=
    hD.trans ((mul_le_mul g.sizes.scalar hd (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hw : ‖((1,0) : Ends)‖ = 1 := by simp [Prod.norm_def]
  have hh := (fderiv ℝ f z - fderiv ℝ f u).le_opNorm ((1,0) : Ends)
  rw [hw,mul_one] at hh
  apply (norm_le_norm_sub_add _ (fderiv ℝ f u (1,0))).trans
  exact (add_le_add (hh.trans hd') hu').trans (by norm_num)

theorem scaled_lip (ht : 0 ≤ t) (ht' : 256*t ≤ r) (hz : z ∈ box r j) (hz' : z' ∈ box r j)
    (hb : Tuned (c.scaled r r t) r ϱ j) :
    dist (c.scaled r r t z) (c.scaled r r t z') ≤ 5/4*dist z.1 z'.1 + 1/256*dist z z' := by
  let f := c.scaled r r t
  let u : Ends := (z'.1,z.2)
  have hu : u ∈ box r j := ⟨hz'.1,hz.2⟩
  have ht₁ : t ≤ r := by linarith
  have he := g.row.scaled_end (fun k => (g.old k).sensitive) g.sizes.error ht ht'
  have hv : dist u z' ≤ dist z z' := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist z'.1 z'.1) (dist z.2 z'.2) ≤ _
    rw [dist_self,max_eq_right dist_nonneg]
    exact le_max_right _ _
  have hh := (he u hu z' hz' rfl).trans
    (mul_le_mul g.sizes.sensitivity hv dist_nonneg (by norm_num))
  refine (dist_triangle _ (f u) _).trans (add_le_add ?_ hh)
  let S := Metric.closedBall (Tuning.center r j) (radius r j)
  have hmem (x : ℝ) (hx : x ∈ S) : (x,z.2) ∈ box r j := by
    exact ⟨by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hx,hz.2⟩
  have hd (x : ℝ) (hx : x ∈ S) := slice_deriv (g.scalar_jet ht ht₁ (hmem x hx)).1
  have hs (x : ℝ) (hx : x ∈ S) : ‖deriv (slice f z.2) x‖ ≤ 5/4 := by
    rw [(hd x hx).deriv]
    exact g.slope ht ht₁ (hmem x hx) hb
  have hx : z.1 ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hz.1
  have hy : z'.1 ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hz'.1
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hs hy hx

theorem propagate (ht : 0 ≤ t) (ht' : 256*t ≤ r) (ha : 6*r ≤ a)
    (hb : Tuned (c.scaled r r t) r ϱ j) :
    Control (c.scaled r r t) (recenter r a j (c.L 0 ∘ child c r t 0))
      (recenter r a j (c.R 3 ∘ child c r t 3)) r η K j := by
  have hu : t ≤ r := by linarith
  have hl (x : Ends) (hx : x ∈ box r 0) (y : Ends) (hy : y ∈ box r 0) :=
    ((g.old 0).lip x hx y hy).2.1
  have hr (x : Ends) (hx : x ∈ box r 3) (y : Ends) (hy : y ∈ box r 3) :=
    ((g.old 3).lip x hx y hy).2.2
  have hL (x : Ends) (hx : x ∈ box r j) :=
    g.stable_jet ht hu hx ha 0 (f := c.L 0)
      ((g.old 0).smooth _ (g.row.child_mem ht hu hx 0)).2.1
      ((g.old 0).second _ (g.row.child_mem ht hu hx 0)).2.1 hl
  have hR (x : Ends) (hx : x ∈ box r j) :=
    g.stable_jet ht hu hx ha 3 (f := c.R 3)
      ((g.old 3).smooth _ (g.row.child_mem ht hu hx 3)).2.2
      ((g.old 3).second _ (g.row.child_mem ht hu hx 3)).2.2 hr
  refine ⟨⟨recenter_base _ _ _ _,recenter_base _ _ _ _⟩,
    g.row.scaled_end (fun k => (g.old k).sensitive) g.sizes.error ht ht',?_,?_,?_⟩
  · intro x hx y hy
    exact ⟨g.scaled_lip ht ht' hx hy hb,g.stable_lip ht hu hx hy ha 0 (f := c.L 0) hl,
      g.stable_lip ht hu hx hy ha 3 (f := c.R 3) hr⟩
  · intro x hx
    exact ⟨(g.scalar_jet ht hu hx).1,(hL x hx).1,(hR x hx).1⟩
  · intro x hx
    exact ⟨(g.scalar_jet ht hu hx).2,(hL x hx).2,(hR x hx).2⟩
end Curved
#print axioms Curved.propagate

section Physical
open scoped ContDiff
variable {Δ C : ℝ} {d : Switch.Data Δ} {A : Arcs d}

def Bend (r M : ℝ) (P : Passages) : Prop :=
  ∀ (i : Fin 3) (j : Fin 4) y, |unchart r i y-Tuning.center r j| < 4*r →
    ContDiffAt ℝ 2 (passage r P i) y ∧ |deriv (deriv (passage r P i)) y| ≤ M*r

theorem bend_of_arcs (h : PassageBounds A C r) (hC : 0 < C)
    (hs : ∀ u, |u| ≤ 8*r → ∀ i j, ContDiffAt ℝ 2 (A i j).h u) :
    Bend r (2*C) (passages A r) := by
  intro i j y hy
  refine ⟨?_,h.second_physical hC i j y hy⟩
  let w := unchart r i y
  have h₀ : ContDiffAt ℝ 2 (coordOf r j) w := by unfold coordOf; fun_prop
  have h₁ := hs _ (coordOf_bound h.pos h.small hy.le) i j
  have h₂ : ContDiffAt ℝ 2 (localMap (A i j) r) w :=
    contDiffAt_id.add (contDiffAt_const.mul (h₁.comp w h₀))
  have h₃ : ContDiffAt ℝ 2 (passages A r i.castSucc) w :=
    h₂.congr_of_eventuallyEq (passages_local A i h.pos h.small hy.le)
  have h₄ : ContDiffAt ℝ 2 (unchart r i) y := by unfold unchart; fun_prop
  have h₅ : ContDiff ℝ 2 (Tuning.chart r i.succ) := by unfold Tuning.chart; fun_prop
  exact h₅.contDiffAt.comp y (h₃.comp y h₄)

theorem bends (A : Arcs d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, Bend (s^4) M (passages A (s^4)) := by
  obtain ⟨C,hC,hp⟩ := passages_small A
  have h₀ : ∀ᶠ u : ℝ in 𝓝 0, ∀ i j, ContDiffAt ℝ 2 (A i j).h u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((A i j).smooth_zero.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp h₀
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, 8*s^4 < δ :=
    (show Continuous (fun s : ℝ => 8*s^4) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hp,h₁.filter_mono nhdsWithin_le_nhds] with s hs ht
  apply bend_of_arcs hs hC
  intro u hu
  exact hlocal (by rw [dist_zero_right,Real.norm_eq_abs];exact hu.trans_lt ht)

theorem assemble (h : Round r ϱ D P) (hr : r < 1/200) (hs : Sizes r η ε K M)
    (hb : Bend r M P)
    (hl : ∀ k, c.link k = box r k) (hc : ∀ i, c.cell i = {w | OnBranch r i j w})
    (hd : ∀ k, ∀ y ∈ intervals r, c.scalar k y = y + D y)
    (hold : ∀ k, Control (c.F k) (c.L k) (c.R k) r η K k)
    (hp : ∀ i, CellEstimate r ε P i j (c.C i)) :
    Curved c r ϱ η ε K M D P j := by
  have hη := hs.nonneg.trans hs.error
  exact ⟨⟨h,hr,hη,hs.nonneg,hs.error.trans hs.sensitivity,hs.margin,hl,hc,hd,
    fun k => (hold k).lip,fun k => (hold k).centered,fun k => (hold k).smooth,
    fun k _ hz => (hold k).sensitive.fast hη hz,hp⟩,hs,hold,fun i => hb i j⟩

end Physical
#print axioms bends
#print axioms assemble

/-- The nominal tolerances for a fixed scalar curvature coefficient. -/
theorem sizes_small {K M : ℝ} (hK : 147456*(M+2) ≤ K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Sizes (s^4) ((s^4)^28) ((s^4)^32) K M ∧
      65*(s^4)^32 ≤ s^4*s^10/8 := by
  have hs : ∀ᶠ s : ℝ in 𝓝 0, 147456*s^4 < 1 :=
    (show Continuous (fun s : ℝ => 147456*s^4) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have hf : ∀ᶠ s : ℝ in 𝓝 0, K*(s^4)^2 < 1/10 :=
    (show Continuous (fun s : ℝ => K*(s^4)^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have hg : ∀ᶠ s : ℝ in 𝓝 0, 2*(K*(s^4)^2) + (s^4)^32*1 + 4*(M*s^4+(s^4)^32) < 1 :=
    (show Continuous (fun s : ℝ => 2*(K*(s^4)^2) + (s^4)^32*1 + 4*(M*s^4+(s^4)^32)) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [(hs.and (hf.and hg)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with s h hs₀ hs₁
  have hp : 0 < s := hs₀
  have h₁ : s ≤ 1 := (show s < 1 from hs₁).le
  have hr : 0 ≤ s^4 := by positivity
  have h : 147456*s^4 < 1 ∧ K*(s^4)^2 < 1/10 ∧
      2*(K*(s^4)^2) + (s^4)^32*1 + 4*(M*s^4+(s^4)^32) < 1 := h
  have hr₁ : s^4 ≤ 1 := pow_le_one₀ hp.le h₁
  have he : (s^4)^32 ≤ (s^4)^28 := pow_le_pow_of_le_one hr hr₁ (by decide)
  have hη : (s^4)^28 ≤ s^4 := pow_le_of_le_one hr hr₁ (by decide)
  refine ⟨⟨h.1.le,by linarith [h.1],by positivity,he,
    by linarith only [he,hη],hK,h.2.1.le,h.2.2.le,?_⟩,?_⟩
  · have h₃ : (s^4)^28 ≤ (s^4)^3 := pow_le_pow_of_le_one hr hr₁ (by decide)
    unfold span
    linarith only [h₃,he,mul_le_mul_of_nonneg_right h.1.le (sq_nonneg (s^4)),
      sq_nonneg (s^4)]
  · have hu : (s^4)^32 ≤ s^18 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hp.le h₁ (by decide)
    linarith only [hu,mul_le_mul_of_nonneg_right h.1.le (show 0 ≤ s^14 by positivity),
      show 0 ≤ s^14 by positivity]

/-- Choose the curvature coefficient before the base rate. The chamber
and cell controls remain the only inputs when the old link data are fixed. -/
theorem nominal_setup {Δ : ℝ} {d : Switch.Data Δ} (A : Arcs d) :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      Bend (s^4) M (passages A (s^4)) ∧
      Sizes (s^4) ((s^4)^28) ((s^4)^32) K M ∧
      65*(s^4)^32 ≤ s^4*s^10/8 ∧
      (∀ D : Scalar, OldBounds K s D → Round (s^4) (s^10) D (passages A (s^4))) ∧
      ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i j, SolvesCells d A s ((s^4)^32) κ i j := by
  obtain ⟨M,hM,hb⟩ := bends A
  let K := 147456*(M+2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,hc⟩ := setup A K hK.le
  refine ⟨M,K,hM,hK,?_⟩
  filter_upwards [hb,sizes_small (K := K) (M := M) le_rfl,hc,self_mem_nhdsWithin]
    with s h₁ h₂ h₃ hs
  have hp : 0 < s := hs
  exact ⟨h₁,h₂.1,h₂.2,h₃.2.1,h₃.2.2 _ (by positivity)⟩

#print axioms nominal_setup

/-- The four newly matched branches determine one locally smooth displacement. -/
def update (b : Fin 4 → Cells) (r x : ℝ) := (b (tag r x)).next r x

variable {b : Fin 4 → Cells}

theorem update_local (hr : 0 < r) (hr' : r < 1/200) {x : ℝ}
    (hx : |x-Tuning.center r j| ≤ radius r j) :
    update b r =ᶠ[𝓝 x] (b j).next r := by
  have hd : |x-Tuning.center r j| < 5*r := hx.trans_lt ((radius_le hr _).trans_lt (by linarith))
  have he : ∀ᶠ y in 𝓝 x, |y-Tuning.center r j| < 5*r :=
    (continuous_id'.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hd)
  filter_upwards [he] with y hy
  rw [update,tag_eq hr' hy]

theorem intervals_box (hr : 0 < r) {x : ℝ} (hx : x ∈ intervals r) :
    ∃ j : Fin 4, (x,0,0) ∈ box r j := by
  obtain ⟨j,w,hw,rfl⟩ := hx
  refine ⟨j,?_,by simp⟩
  change |Tuning.center r j+r*width j*w-Tuning.center r j| ≤ radius r j
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (mul_pos hr (width_pos j))]
  exact mul_le_mul_of_nonneg_left hw (mul_pos hr (width_pos j)).le

theorem update_comparison (g : ∀ k, Curved (b k) r ϱ η ε K M D P k)
    (hε : 65*ε ≤ r*ϱ/8) : Tuning.Comparison r ϱ D (update b r) := by
  have h := (g 0).row.round
  apply comparison_from_chain h.small h.box h.tangent
  intro x hx
  obtain ⟨j,hj⟩ := intervals_box h.small.rpos hx
  have he : update b r =ᶠ[𝓝 x] (b j).next r :=
    update_local h.small.rpos (g j).row.small hj.1
  exact ⟨_,_,((g j).certified hj hε).chain hx he⟩

theorem slice_next (c : Cells) (r t x : ℝ) : slice (c.scaled r r t) 0 x - x = c.next r x := by
  simp [slice,LinkRound.Data.scaled,LinkRound.Data.next,central,endData]

theorem update_control (g : ∀ k, Curved (b k) r ϱ η ε K M D P k)
    (hε : 65*ε ≤ r*ϱ/8) (ht : 0 ≤ t) (ht' : 256*t ≤ r) (ha : 6*r ≤ a)
    (hb : jet (update b r) ∈ parameterBox ϱ) (j : Fin 4) :
    let c := b j
    Control (c.scaled r r t) (recenter r a j (c.L 0 ∘ child c r t 0))
      (recenter r a j (c.R 3 ∘ child c r t 3)) r η K j := by
  have h := (g 0).row.round
  have hd := (parameter_step h.small.rpos h.small.rbound h.small.pos h.box h.tangent
    (update_comparison g hε)).1
  refine (g j).propagate ht ht' ha ⟨update b r,hb,hd,?_⟩
  intro x hx
  exact (update_local (b := b) h.small.rpos (g j).row.small hx).trans
    (Eventually.of_forall fun y => (slice_next (b j) r t y).symm)

#print axioms update_control

/-- Restriction to the central scalar line does not increase the Hessian.
The displacement is obtained by subtracting the scalar identity. -/
theorem control_slice {f : Ends → ℝ} {x A : ℝ}
    (hf : ContDiffAt ℝ 2 f (x,0,0)) (hb : ‖second f (x,0,0)‖ ≤ A) :
    let E := fun y => slice f 0 y - y
    ContDiffAt ℝ 2 E x ∧ |deriv (deriv E) x| ≤ A := by
  let L := ContinuousLinearMap.inl ℝ ℝ (Left × Right)
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0 : Left × Right))‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  have ha : ContDiffAt ℝ 2 f (L x) := hf
  have hd : ContDiffAt ℝ 2 (slice f 0) x := ha.comp x L.contDiff.contDiffAt
  have hh : ‖second (slice f 0) x‖ ≤ A := (second_pre_linear L hl ha).trans hb
  refine ⟨hd.sub contDiffAt_id,?_⟩
  rw [deriv_deriv_displacement hd,← Real.norm_eq_abs]
  exact (norm_second (slice f 0) x 1 1).trans (by simpa only [norm_one,mul_one] using! hh)

theorem update_bounds {s : ℝ} (g : ∀ k, Curved (b k) (s^4) (s^10) η ε K M D P k)
    (hε : 65*ε ≤ s^4*s^10/8) (hb : jet (update b (s^4)) ∈ parameterBox (s^10)) :
    OldBounds K s (update b (s^4)) := by
  let r := s^4
  have h := (g 0).row.round
  have hd := (parameter_step h.small.rpos h.small.rbound h.small.pos h.box h.tangent
    (update_comparison g hε)).1
  refine ⟨hb,hd,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := intervals_box h.small.rpos hx
  let f := (b j).scaled r r 0
  have he : update b r =ᶠ[𝓝 x] fun y => slice f 0 y - y :=
    (update_local (b := b) h.small.rpos (g j).row.small hj.1).trans
      (Eventually.of_forall fun y => (slice_next (b j) r 0 y).symm)
  obtain ⟨hs,hk⟩ := (g j).scalar_jet le_rfl h.small.rpos.le hj
  obtain ⟨hu,hw⟩ := control_slice hs hk
  have hh : ContDiffAt ℝ 2 (update b r) x := hu.congr_of_eventuallyEq he
  refine ⟨hh.differentiableAt (by decide),?_,?_⟩
  · have hu' := (hh.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (hu'.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)).differentiableAt
  · exact le_trans (le_of_eq (congrArg (fun u : ℝ => |u|) he.deriv.deriv_eq)) hw

#print axioms update_bounds

section Glue
variable {W : Type}

/-- The scalar choice of branch is constant near each complete closed box. -/
def glue (r : ℝ) (f : Fin 4 → Ends → W) (z : Ends) := f (tag r z.1) z

theorem glue_local (hr : 0 < r) (hr' : r < 1/200)
    (hz : z ∈ box r j) (f : Fin 4 → Ends → W) :
    glue r f =ᶠ[𝓝 z] f j := by
  have hd : |z.1-Tuning.center r j| < 5*r :=
    hz.1.trans_lt ((radius_le hr _).trans_lt (by linarith))
  have he : ∀ᶠ y in 𝓝 z, |y.1-Tuning.center r j| < 5*r :=
    (continuous_fst.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hd)
  filter_upwards [he] with y hy
  rw [glue,tag_eq hr' hy]

variable [NormedAddCommGroup W]

theorem glue_dist (hr : 0 < r) (hr' : r < 1/200)
    (hz : z ∈ box r j) (hz' : z' ∈ box r j) (f : Fin 4 → Ends → W) :
    dist (glue r f z) (glue r f z') = dist (f j z) (f j z') := by
  rw [(glue_local hr hr' hz f).eq_of_nhds,(glue_local hr hr' hz' f).eq_of_nhds]

variable [NormedSpace ℝ W]

theorem glue_second (hr : 0 < r) (hr' : r < 1/200)
    (hz : z ∈ box r j) (f : Fin 4 → Ends → W) :
    second (glue r f) z = second (f j) z :=
  (glue_local hr hr' hz f).fderiv.fderiv_eq

theorem glue_control (hr : 0 < r) (hr' : r < 1/200)
    {F : Fin 4 → Ends → ℝ} {L : Fin 4 → Ends → Right} {R : Fin 4 → Ends → Left}
    (h : Control (F j) (L j) (R j) r η K j) :
    Control (glue r F) (glue r L) (glue r R) r η K j := by
  constructor
  · rw [(glue_local hr hr' (box_base hr j) L).eq_of_nhds,
      (glue_local hr hr' (box_base hr j) R).eq_of_nhds]
    exact h.centered
  · intro x hx y hy he
    rw [glue_dist hr hr' hx hy]
    exact h.sensitive x hx y hy he
  · intro x hx y hy
    rw [glue_dist hr hr' hx hy F,glue_dist hr hr' hx hy L,glue_dist hr hr' hx hy R]
    exact h.lip x hx y hy
  · intro x hx
    obtain ⟨ha,hb,hc⟩ := h.smooth x hx
    exact ⟨ha.congr_of_eventuallyEq (glue_local hr hr' hx F),
      hb.congr_of_eventuallyEq (glue_local hr hr' hx L),
      hc.congr_of_eventuallyEq (glue_local hr hr' hx R)⟩
  · intro x hx
    rw [glue_second hr hr' hx F,glue_second hr hr' hx L,glue_second hr hr' hx R]
    exact h.second x hx
end Glue

abbrev CellsAt := Fin 4 → Fin 3 → Arguments → Ends

def nextRows (b : Fin 4 → Cells) (r t a : ℝ) (C : CellsAt) (j : Fin 4) : Cells where
  link := box r
  cell := fun i => {w | OnBranch r i j w}
  F := fun _ => glue r fun k => (b k).scaled r r t
  L := fun _ => glue r fun k => recenter r a k ((b k).L 0 ∘ child (b k) r t 0)
  R := fun _ => glue r fun k => recenter r a k ((b k).R 3 ∘ child (b k) r t 3)
  C := C j

theorem nextRows_scalar (b : Fin 4 → Cells) (r t a : ℝ) (C : CellsAt) (j k : Fin 4) (x : ℝ) :
    (nextRows b r t a C j).scalar k x = x + update b r x := by
  have h := slice_next (b (tag r x)) r t x
  change slice ((b (tag r x)).scaled r r t) 0 x = x + (b (tag r x)).next r x
  rw [← h]
  ring

/-- The induction step through a complete matching round. The only scalar
selection hypothesis on the new displacement is that its jet remains in
the parameter rectangle. The new physical cell maps enter via their jets. -/
theorem iterate_rows {s : ℝ} (h : ∀ D : Scalar, OldBounds K s D →
      Round (s^4) (s^10) D P)
    (hbend : Bend (s^4) M P)
    (g : ∀ k, Curved (b k) (s^4) (s^10) η ε K M D P k)
    (hε : 65*ε ≤ s^4*s^10/8) (ht : 0 ≤ t) (ht' : 256*t ≤ s^4) (ha : 6*s^4 ≤ a)
    (hb : jet (update b (s^4)) ∈ parameterBox (s^10))
    {C : CellsAt} (hp : ∀ k i, CellEstimate (s^4) ε P i k (C k i)) (j : Fin 4) :
    Curved (nextRows b (s^4) t a C j) (s^4) (s^10) η ε K M (update b (s^4)) P j := by
  have hr := (g 0).row.small
  refine assemble (h _ (update_bounds g hε hb)) hr (g 0).sizes hbend
    (fun _ => rfl) (fun _ => rfl) (fun k x _ => nextRows_scalar b (s^4) t a C j k x) ?_ (hp j)
  intro k
  let F := fun i => (b i).scaled (s^4) (s^4) t
  let L := fun i => recenter (s^4) a i ((b i).L 0 ∘ child (b i) (s^4) t 0)
  let R := fun i => recenter (s^4) a i ((b i).R 3 ∘ child (b i) (s^4) t 3)
  exact glue_control (F := F) (L := L) (R := R) (g 0).row.round.small.rpos hr
    (update_control g hε ht ht' ha hb k)

#print axioms iterate_rows

#print axioms Curved.certified
#print axioms Curved.scalar_jet
#print axioms Curved.stable_jet

#print axioms Row.scaled_end

#print axioms Row.solve_round
#print axioms Row.variation_bound
#print axioms path_speed
end Closing.Fold.Nominal.RoundBox

