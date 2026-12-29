module

public import ClosingVerification.NominalRound
public import ClosingVerification.LinkScaled

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The enlarged old-link boxes of section 6. A single collection of
bounds on the old links and the three passage tables gives regularity
on the whole comparison tube, including nonzero prescribed ends. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Nominal
open LinkRound Tuning DigitsReal
open LinkRound.Data (arg_le central track nominal_arg passage)
set_option maxHeartbeats 1100000
namespace RoundBox
abbrev Internal := Inside Left Right
abbrev Joint := Ends × Internal
variable {r ϱ η ε t M : ℝ} {D : Scalar} {P : Passages} {c : Cells} {j k : Fin 4}
  {i : Fin 3} {z : Ends} {w : Internal}

def base (r : ℝ) (k : Fin 4) : Ends := (Tuning.center r k,0,0)
def radius (r : ℝ) (k : Fin 4) := r * width k * (21/10)
def box (r : ℝ) : Boxes Left Right := fun k =>
  {z | |z.1-Tuning.center r k| ≤ radius r k ∧ ‖z.2‖ ≤ 1}

theorem width_pos (k : Fin 4) : 0 < width k := by linarith [(width_bounds k).1]

theorem box_compact (r : ℝ) (k : Fin 4) : IsCompact (box r k) := by
  have he : box r k = Metric.closedBall (Tuning.center r k) (radius r k) ×ˢ
      (Metric.closedBall (0 : Left × Right) 1) := by
    ext z
    simp [box,Metric.mem_closedBall,Real.dist_eq]
  rw [he]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem box_base (hr : 0 < r) (k : Fin 4) : base r k ∈ box r k := by
  have hw := width_pos k
  simp only [base,box,mem_ofPred_eq,sub_self,abs_zero,radius]
  exact ⟨by positivity,by simp⟩

theorem radius_le (hr : 0 < r) (k : Fin 4) : radius r k ≤ 5/2*r := by
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left (width_bounds k).2 hr.le,hr]

theorem box_mem (hr : 0 < r) (hz : z ∈ box r k) : z.1 ∈ intervals r := by
  have hl := mul_pos hr (width_pos k)
  refine ⟨k,(z.1-Tuning.center r k)/(r*width k),?_,?_⟩
  · rw [abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm]
    exact hz.1
  · rw [mul_div_cancel₀ _ hl.ne',add_sub_cancel]

theorem box_unit (hr : 0 < r) (hs : r ≤ 1/10) (k : Fin 4) : box r k ⊆ unitEnds := by
  intro z hz
  have hc := center_abs hr hs k
  have hx := hz.1.trans (radius_le hr k)
  rw [abs_le] at hc hx
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,max_le_iff.mp hz.2⟩

theorem base_dist (hr : 0 < r) (hs : r ≤ 1/10) (hz : z ∈ box r k) :
    dist z (base r k) ≤ 1 := by
  rw [Prod.dist_eq,max_le_iff]
  change dist z.1 (Tuning.center r k) ≤ 1 ∧ dist z.2 0 ≤ 1
  rw [Real.dist_eq,dist_zero_right]
  exact ⟨hz.1.trans ((radius_le hr k).trans (by linarith)),hz.2⟩

def centerPath (r : ℝ) (D : Scalar) (P : Passages) := track Left Right r D P

def point (r : ℝ) (D : Scalar) (P : Passages) (t : ℝ) (z : Ends) : Joint :=
  (endData r t z,centerPath r D P z.1)

def oldArg (k : Fin 4) (p : Joint) := arg p.1 p.2 k
def cellArg (c : Cells) (i : Fin 3) (p : Joint) := c.input p.1 p.2 i
def span (η ε : ℝ) := 32*(ε+5/4*η)

theorem oldArg_smooth (k : Fin 4) : ContDiff ℝ 2 (oldArg k) := by
  unfold oldArg arg
  fin_cases k <;> simp <;> fun_prop

theorem oldArg_dist (k : Fin 4) (p q : Joint) : dist (oldArg k p) (oldArg k q) ≤ dist p q :=
  arg_le p.1 q.1 p.2 q.2 k

theorem outer_scalar (r t : ℝ) (D : Scalar) (P : Passages) (z : Ends) (k : Fin 4) :
    (oldArg k (point r D P t z)).1 = LinkRound.Data.inputs r D P z.1 k := by
  rw [← show (arg (central Left Right r z.1) (centerPath r D P z.1) k).1 =
    LinkRound.Data.inputs r D P z.1 k from congrArg Prod.fst (nominal_arg r D P z.1 k)]
  fin_cases k <;> rfl

theorem outer_fast (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (D : Scalar) (P : Passages) (k : Fin 4) :
    ‖(oldArg k (point r D P t z)).2‖ ≤ r := by
  have h : dist (endData r t z) (central Left Right r z.1) ≤ r := by
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨?_,?_⟩
    · change dist (r*z.1) (r*z.1) ≤ r
      rw [dist_self]
      exact ht.trans ht'
    change dist (t • z.2) (0 : Left × Right) ≤ r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hz.2).trans ht'
  have he := arg_le (endData r t z) (central Left Right r z.1)
    (track Left Right r D P z.1) (track Left Right r D P z.1) k
  rw [dist_self,max_eq_left dist_nonneg,nominal_arg,Prod.dist_eq] at he
  have hm := (le_max_right _ _).trans (he.trans h)
  change dist (oldArg k (point r D P t z)).2 0 ≤ r at hm
  rwa [dist_zero_right] at hm

structure Row (c : Cells) (r ϱ η ε : ℝ) (D : Scalar) (P : Passages) (j : Fin 4) : Prop where
  round : Round r ϱ D P
  small : r < 1/200
  fast_nonneg : 0 ≤ η
  error_nonneg : 0 ≤ ε
  error_small : ε ≤ 1/256
  margin : η + 2*span η ε ≤ r^2/2
  links : ∀ k, c.link k = box r k
  cells : ∀ i, c.cell i = {w | OnBranch r i j w}
  old : ∀ k, ∀ y ∈ intervals r, c.scalar k y = y + D y
  lip : ∀ k, ∀ u ∈ box r k, ∀ v ∈ box r k,
    dist (c.F k u) (c.F k v) ≤ 5/4*dist u.1 v.1 + 1/256*dist u v ∧
    dist (c.L k u) (c.L k v) ≤ dist u v ∧ dist (c.R k u) (c.R k v) ≤ dist u v
  centered : ∀ k, c.L k (base r k) = 0 ∧ c.R k (base r k) = 0
  smooth : ∀ k, ∀ u ∈ box r k,
    ContDiffAt ℝ 2 (c.F k) u ∧ ContDiffAt ℝ 2 (c.L k) u ∧ ContDiffAt ℝ 2 (c.R k) u
  fast : ∀ k, ∀ u ∈ box r k, dist (c.F k u) (c.scalar k u.1) ≤ η
  pass : ∀ i, CellEstimate r ε P i j (c.C i)

namespace Row
variable (h : Row c r ϱ η ε D P j) {p q : Joint}
include h

theorem bounds : c.Bounds := by
  refine ⟨?_,?_⟩
  · simpa only [h.links] using h.lip
  · intro i u hu v hv
    rw [h.cells i] at hu hv
    exact (h.pass i).pass h.round h.error_small hu hv

theorem span_pos : 0 ≤ span η ε := by
  unfold span
  linarith [h.fast_nonneg,h.error_nonneg]

theorem span_small : span η ε ≤ r/4 := by
  nlinarith [h.margin,h.fast_nonneg,h.small,h.round.small.rpos]

theorem stable (k : Fin 4) {u : Ends} (hu : u ∈ box r k) : ‖c.L k u‖ ≤ 1 ∧ ‖c.R k u‖ ≤ 1 := by
  have hd := base_dist h.round.small.rpos h.round.small.rbound hu
  obtain ⟨_,hl,hr⟩ := h.lip k u hu _ (box_base h.round.small.rpos k)
  rw [(h.centered k).1,dist_zero_right] at hl
  rw [(h.centered k).2,dist_zero_right] at hr
  exact ⟨hl.trans hd,hr.trans hd⟩

theorem scalar_center (hz : z ∈ box r j) (k : Fin 4) :
    |LinkRound.Data.inputs r D P z.1 k - Tuning.center r k| ≤ r*width k*(3/2) := by
  have hp := h.round.small.rpos
  obtain ⟨⟨e,he⟩,_⟩ := h.round.near (box_mem hp hz) k.val k.isLt.le
  have hk : (k.val : ℝ) ≤ 4 := by exact_mod_cast k.isLt.le
  have hm := mul_le_mul_of_nonneg_right hk hp.le
  have hc := center_abs hp h.round.small.rbound e
  rw [abs_le] at he hc
  have hu : |run r D P k.val z.1| ≤ 3/2 := abs_le.mpr
    ⟨by linarith [h.small],by linarith [h.small]⟩
  unfold LinkRound.Data.inputs Tuning.chart
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (mul_pos hp (width_pos k))]
  exact mul_le_mul_of_nonneg_left hu (mul_pos hp (width_pos k)).le

theorem old_open (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) (k : Fin 4) :
    box r k ∈ 𝓝 (oldArg k p) := by
  let v := oldArg k (point r D P t z)
  have hd : dist (oldArg k p) v ≤ span η ε := (oldArg_dist k _ _).trans hp
  have hr := h.round.small.rpos
  have hm : dist (oldArg k p).1 v.1 ≤ span η ε ∧ dist (oldArg k p).2 v.2 ≤ span η ε :=
    max_le_iff.mp hd
  have hs : |(oldArg k p).1-Tuning.center r k| < radius r k := by
    rw [← Real.dist_eq]
    refine (dist_triangle _ v.1 _).trans_lt ?_
    have hv : dist v.1 (Tuning.center r k) ≤ r*width k*(3/2) := by
      rw [Real.dist_eq,show v.1 = _ from outer_scalar r t D P z k]
      exact h.scalar_center hz k
    unfold radius
    linarith only [hm.1,hv,h.span_small,hr,mul_le_mul_of_nonneg_left (width_bounds k).1 hr.le]
  have hf : ‖(oldArg k p).2‖ < 1 := by
    have hv : ‖v.2‖ ≤ r := outer_fast ht ht' hz D P k
    exact (norm_le_norm_sub_add _ v.2).trans_lt (by
      rw [← dist_eq_norm]
      linarith only [hm.2,hv,h.span_small,h.small])
  have h₁ : Continuous (fun x : Ends => |x.1-Tuning.center r k|) := by fun_prop
  have h₂ : Continuous (fun x : Ends => ‖x.2‖) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds hs),
    h₂.continuousAt.eventually (gt_mem_nhds hf)] with x hx he using
      (show x ∈ box r k from ⟨hx.le,he.le⟩)

theorem old_mem (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) (k : Fin 4) :
    oldArg k p ∈ box r k := mem_of_mem_nhds (h.old_open ht ht' hz hp k)

theorem origin_mem (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) (k : Fin 4) :
    oldArg k (point r D P t z) ∈ box r k :=
  h.old_mem ht ht' hz (by rw [dist_self]; exact h.span_pos) k

theorem cell_input (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) (i : Fin 3) :
    dist (cellArg c i p).1 (c.scalar i.castSucc (LinkRound.Data.inputs r D P z.1 i.castSucc))
      ≤ η+2*span η ε := by
  let u := oldArg i.castSucc p
  let v := oldArg i.castSucc (point r D P t z)
  have hu := h.old_mem ht ht' hz hp i.castSucc
  have hv := h.origin_mem ht ht' hz i.castSucc
  have hd : dist u v ≤ span η ε := (oldArg_dist _ _ _).trans hp
  have hh : dist u.1 v.1 ≤ span η ε := (le_max_left _ _).trans hd
  refine (dist_triangle _ (c.F i.castSucc v) _).trans ?_
  have ht₁ := (h.lip _ u hu v hv).1
  have ht₂ := h.fast _ v hv
  rw [show v.1 = _ from outer_scalar r t D P z i.castSucc] at ht₂
  change dist (c.F i.castSucc u) _ + _ ≤ _
  linarith only [ht₁,ht₂,hd,hh,h.span_pos]

theorem transfer_margin (hz : z ∈ box r j) (i : Fin 3) {y : ℝ}
    (hy : dist y (c.scalar i.castSucc (LinkRound.Data.inputs r D P z.1 i.castSucc))
      ≤ η+2*span η ε) :
    |unchart r i y-Tuning.center r j| < 4*r := by
  have hr := h.round.small.rpos
  have hj := hz.1.trans (radius_le hr j)
  have hm := track_branch c h.round (box_mem hr hz) hj i h.old
  dsimp only [LinkRound.Data.input] at hm
  rw [nominal_arg] at hm
  let v := c.scalar i.castSucc (LinkRound.Data.inputs r D P z.1 i.castSucc)
  change |unchart r i v-Tuning.center r j| ≤ 31/10*r at hm
  have hL : 0 < r*width i.castSucc := mul_pos hr (width_pos _)
  have he : |unchart r i y-unchart r i v| ≤ r/2 := by
    unfold unchart
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL,div_le_iff₀ hL,← Real.dist_eq]
    exact hy.trans (h.margin.trans (by
      linarith only [mul_le_mul_of_nonneg_left (width_bounds i.castSucc).1 (sq_nonneg r)]))
  rw [abs_le] at he hm
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem cell_fast (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) (i : Fin 3) :
    ‖(cellArg c i p).2‖ ≤ 1 :=
  max_le (h.stable _ (h.old_mem ht ht' hz hp i.castSucc)).2
    (h.stable _ (h.old_mem ht ht' hz hp i.succ)).1

theorem cell_open (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) (i : Fin 3) :
    c.cell i ∈ 𝓝 (cellArg c i p) := by
  have ha := h.transfer_margin hz i (h.cell_input ht ht' hz hp i)
  have hb : ‖(cellArg c i p).2‖ < 8 := (h.cell_fast ht ht' hz hp i).trans_lt (by norm_num)
  have h₁ : Continuous (fun w : Arguments => |unchart r i w.1-Tuning.center r j|) :=
    by unfold unchart; fun_prop
  have h₂ : Continuous (fun w : Arguments => ‖w.2‖) := by fun_prop
  rw [h.cells]
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds ha),
    h₂.continuousAt.eventually (gt_mem_nhds hb)] with w hw he using
      (show OnBranch r i j w from ⟨hw.le,he.le⟩)

theorem input_smooth (ho : ∀ k, oldArg k p ∈ box r k) (i : Fin 3) :
    ContDiffAt ℝ 2 (cellArg c i) p := by
  have hf := h.smooth _ _ (ho i.castSucc)
  have hg := h.smooth _ _ (ho i.succ)
  exact (hf.1.comp p (oldArg_smooth _).contDiffAt).prodMk
    ((hf.2.2.comp p (oldArg_smooth _).contDiffAt).prodMk
      (hg.2.1.comp p (oldArg_smooth _).contDiffAt))

theorem tube_regular (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j)
    (hp : dist p (point r D P t z) ≤ span η ε) :
    c.tube ∈ 𝓝 p ∧ ContDiffAt ℝ 2 c.residualMap p ∧
      ContDiffAt ℝ 2 (Function.uncurry c.terminal) p := by
  have ho := h.old_mem ht ht' hz hp
  have hi := h.input_smooth ho
  have hc := h.cell_open ht ht' hz hp
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ k, oldArg k q ∈ c.link k := by
    refine eventually_all.mpr fun k => ?_
    rw [h.links]
    exact (oldArg_smooth k).continuous.continuousAt.tendsto.eventually
      (h.old_open ht ht' hz hp k)
  have h₂ : ∀ᶠ q in 𝓝 p, ∀ i, cellArg c i q ∈ c.cell i :=
    eventually_all.mpr fun i => (hi i).continuousAt.tendsto.eventually (hc i)
  have hh : ContDiffAt ℝ 2 (fun q : Joint => c.H q.1 q.2) p := by
    apply contDiffAt_pi.mpr
    intro i
    have hm := mem_of_mem_nhds (hc i)
    rw [h.cells] at hm
    exact ((h.pass i).smooth _ hm).comp p (hi i)
  exact ⟨h₁.and h₂,contDiffAt_fst.prodMk (contDiffAt_snd.sub hh),
    ((h.smooth _ _ (ho 3)).1).comp p (oldArg_smooth _).contDiffAt⟩

theorem comparison_data (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    c.Comparison (endData r t z) (LinkRound.Data.inputs r D P z.1) (passage r P) η ε ∧
    Metric.closedBall (centerPath r D P z.1) (span η ε) ⊆ c.domain (endData r t z) := by
  have hr := h.round.small.rpos
  let X := LinkRound.Data.inputs r D P z.1
  let p := point r D P t z
  have hp : dist p (point r D P t z) ≤ span η ε := by
    change dist p p ≤ _
    rw [dist_self]
    exact h.span_pos
  have hin (i : Fin 3) : OnBranch r i j (cellArg c i p) := by
    have hm := mem_of_mem_nhds (h.cell_open ht ht' hz hp i)
    rw [h.cells] at hm
    exact hm
  have h0 : LinkRound.Data.inputs r D P z.1 0 = (endData r t z).1 := by
    simp [LinkRound.Data.inputs,Tuning.chart,run,Tuning.center,digit,width,endData]
  refine ⟨⟨h0,LinkRound.Data.nominal_step h.round (box_mem hr hz) h.old,?_,?_,?_⟩,?_⟩
  · intro k
    have hh := h.fast _ _ (h.origin_mem ht ht' hz k)
    rw [outer_scalar] at hh
    exact hh
  · intro i
    let y : Arguments := (c.scalar i.castSucc (X i.castSucc),0,0)
    have hy : OnBranch r i j y :=
      ⟨(h.transfer_margin hz i (y := y.1) (by
        change dist y.1 y.1 ≤ _
        rw [dist_self]
        linarith [h.span_pos,h.fast_nonneg])).le,by simp [y]⟩
    have hm := comparison_dist h.round (hin i) hy
    unfold comparison at hm
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ)/5 ≤ 5/4) dist_nonneg)
  · intro i
    exact ((h.pass i).jets _ (hin i)).1.le
  · intro w hw
    have hd : dist (endData r t z,w) (point r D P t z) ≤ span η ε := by
      rw [point,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact Metric.mem_closedBall.mp hw
    have hmem := mem_of_mem_nhds (h.tube_regular ht ht' hz hd).1
    exact hmem

theorem encloses (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    c.Enclosure r t z := by
  obtain ⟨hc,hm⟩ := h.comparison_data ht ht' hz
  exact ⟨⟨D,P,ϱ,η,ε,h.round,box_mem h.round.small.rpos hz,h.old,h.fast_nonneg,h.error_nonneg,
    hc.ends,hc.slopes,hc.cells,hm⟩⟩

theorem regular_full (ht : 0 ≤ t) (ht' : t ≤ r) (hz : z ∈ box r j) :
    c.Regular (endData r t z) ∧ dist (c.solution (endData r t z)) (centerPath r D P z.1) ≤
      span η ε := by
  obtain ⟨hc,hm⟩ := h.comparison_data ht ht' hz
  obtain ⟨v,hw,hf,hd,_⟩ := LinkRound.Data.compose hc h.fast_nonneg h.error_nonneg h.bounds hm
    h.round.small.rpos
  have hs : c.Solves (endData r t z) v := ⟨hw,hf⟩
  have he : dist (endData r t z,v) (point r D P t z) ≤ span η ε := by
    rw [point,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact hd
  have hv := h.tube_regular ht ht' hz he
  have heq := h.bounds.solution_eq hs
  rw [← heq] at hs hv hd
  exact ⟨⟨hs,hv.1,hv.2.1,hv.2.2⟩,hd⟩

theorem regular_central (hz : z ∈ box r j) (hw : ‖w‖ ≤ 32*ε) :
    let p := (central Left Right r z.1,track Left Right r D P z.1 + w)
    c.tube ∈ 𝓝 p ∧ ContDiffAt ℝ 2 c.residualMap p ∧
      ContDiffAt ℝ 2 (Function.uncurry c.terminal) p := by
  let u : Ends := (z.1,0,0)
  have hu : u ∈ box r j := ⟨hz.1,by simp [u]⟩
  have he : endData r 0 u = central Left Right r z.1 := by simp [endData,central,u]
  apply h.tube_regular le_rfl h.round.small.rpos.le hu
  rw [point,he,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
  change ‖track Left Right r D P z.1 + w-track Left Right r D P z.1‖ ≤ _
  rw [add_sub_cancel_left,span]
  linarith [h.fast_nonneg]

theorem central_fast (hz : z ∈ box r j) (i : Fin 3) :
    ‖(c.input (central Left Right r z.1) (track Left Right r D P z.1) i).2‖ ≤ 8 := by
  let u : Ends := (z.1,0,0)
  have hu : u ∈ box r j := ⟨hz.1,by simp [u]⟩
  have he : endData r 0 u = central Left Right r z.1 := by simp [endData,central,u]
  rw [← he]
  exact (h.cell_fast le_rfl h.round.small.rpos.le hu
    (p := point r D P 0 u) (by rw [dist_self];exact h.span_pos) i).trans (by norm_num)

theorem certified_of_variation (hz : z ∈ box r j) (hs : 65*ε ≤ r*ϱ/8)
    (hvar : ∀ w : Internal, ‖w‖ ≤ 32*ε →
      ‖deriv (c.frozen r D P w) z.1‖ ≤ ε ∧ |deriv (c.discrepancy r D P w) z.1| ≤ ε) :
    c.Certified r ϱ ε D P z.1 := by
  have hr := h.round.small.rpos
  refine certified h.round (box_mem hr hz) (hz.1.trans (radius_le hr j))
    h.error_nonneg h.error_small hs h.old h.bounds.old h.pass ?_
    (h.central_fast hz) (fun _ hw => h.regular_central hz hw) hvar
  intro i w hw
  rw [h.cells] at hw
  exact hw

end Row
#print axioms Row.certified_of_variation
#print axioms Row.regular_full
#print axioms Row.encloses
#print axioms Row.bounds
end RoundBox
end Closing.Fold.Nominal
