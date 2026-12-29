module

public import ClosingVerification.PerturbRowsCells

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Enclose the perturbed comparison sequence in interval coordinates,
then solve the joint matching problem for every pair of fast ends. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal
open LinkRound.Data (nominal central arg_le)
set_option maxHeartbeats 1600000
variable {r s τ C H B p q t η ε K M a : ℝ} {i : Fin 3} {j k : Fin 4}
  {f : Perturb.Arcs} {c : Cells} {z : Ends} {v : RoundBox.Joint}

abbrev bset := RoundBox.box

def shift (c : Cells) (r : ℝ) (k : Fin 4) :=
  StripOrbit.displacement r (c.scalar k) k

def run (c : Cells) (r q : ℝ) (f : Perturb.Arcs) (j : Fin 4) (x : ℝ) : ℕ → ℝ
  | 0 => q/r*x
  | n+1 => if hn : n < 3 then
      let k := (⟨n,hn⟩ : Fin 3)
      let y := run c r q f j x n
      f k j (y+shift c r k.castSucc y)
    else 0

def path (c : Cells) (r q : ℝ) (f : Perturb.Arcs) (j : Fin 4) (x : ℝ) (k : Fin 4) :=
  Tuning.chart r k (run c r q f j x k.val)

def point (c : Cells) (r q t : ℝ) (f : Perturb.Arcs) (j : Fin 4) (z : Ends) : RoundBox.Joint :=
  (endData q t z,nominal Left Right (path c r q f j z.1))

def predicted (c : Cells) (r p q : ℝ) (f : Perturb.Arcs) (j : Fin 4) (x : ℝ) :=
  LinkRound.Data.normalize p (c.scalar 3 (path c r q f j x 3))

structure Region (s r q τ C H B M : ℝ) : Prop where
  s_pos : 0 < s
  shift : 0 ≤ C
  curve : 0 ≤ B
  close : |q/r-1| ≤ r
  length : 7*r + 7*C*s ≤ H*s
  small : H*s ≤ 1/4
  wide : H*s ≤ τ
  force : 2*B*s^2/r ≤ M

structure Source (c : Cells) (r p q t η ε K M s τ C H B : ℝ) (f : Perturb.Arcs) (j : Fin 4) : Prop where
  cfg : Config r p q t η ε K M
  region : Region s r q τ C H B M
  old : ∀ k, Control (c.F k) (c.L k) (c.R k) r η K k
  links : ∀ k, c.link k = bset r k
  cells : ∀ i, c.cell i = {w | Branch r τ i j w}
  pass : ∀ i, Estimate r τ ε f i j (c.C i)
  low : Low s τ C H B f
  improved : ∀ k w, |w| ≤ 21/10 → |shift c r k w| ≤ C*s

namespace Source
variable (h : Source c r p q t η ε K M s τ C H B f j)
include h
theorem bounds : c.Bounds := by
  constructor
  · intro k x hx y hy
    rw [h.links] at hx hy
    exact (h.old k).lip x hx y hy
  · intro i x hx y hy
    rw [h.cells] at hx hy
    exact (h.pass i).pass h.cfg.pos h.low (h.cfg.error.trans h.cfg.sensitivity) hx hy

theorem span_pos : 0 ≤ span η ε := by
  unfold span
  linarith [h.cfg.fast_nonneg,h.cfg.nonneg]

theorem span_small : span η ε ≤ r/4 := by
  nlinarith [h.cfg.margin,h.cfg.fast_nonneg,h.cfg.narrow,h.cfg.pos]

theorem stable (k : Fin 4) {x : Ends} (hx : x ∈ bset r k) :
    ‖c.L k x‖ ≤ 1 ∧ ‖c.R k x‖ ≤ 1 := by
  have hd := base_dist h.cfg.pos (by linarith [h.cfg.narrow]) hx
  obtain ⟨_,hl,hr⟩ := (h.old k).lip x hx _ (box_base h.cfg.pos k)
  rw [((h.old k).centered).1,dist_zero_right] at hl
  rw [((h.old k).centered).2,dist_zero_right] at hr
  exact ⟨hl.trans hd,hr.trans hd⟩

private theorem budget {n : ℕ} (hn : n ≤ 3) :
    6*r+2*(n:ℝ)*(C*s)+C*s ≤ H*s-r := by
  have hv : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [h.region.length,mul_le_mul_of_nonneg_right hv
    (mul_nonneg h.region.shift h.region.s_pos.le)]

private theorem center_size {x : ℝ} (hx : |x-digit j| ≤ H*s) : |x| ≤ 3/2 := by
  have hd : |digit j| ≤ 1 := DigitsReal.digit_abs j
  rw [abs_le] at hx hd ⊢
  constructor <;> linarith [h.region.small]

theorem run_bound (hz : z ∈ bset r j) (n : ℕ) (hn : n ≤ 3) :
    |run c r q f j z.1 n-digit j| ≤ 6*r+2*(n:ℝ)*(C*s) := by
  have hr := h.cfg.pos
  have hv := mul_nonneg h.region.shift h.region.s_pos.le
  induction n with
  | zero =>
    have hu := ((box_unit hr (by linarith [h.cfg.narrow]) j) hz).1
    have hq : |q/r*z.1-z.1| ≤ r*2 := by
      rw [← sub_one_mul,abs_mul]
      exact mul_le_mul h.region.close hu (abs_nonneg _) hr.le
    have hd : |Tuning.center r j-digit j| ≤ r := by
      have hy : |digit j| ≤ 1 := DigitsReal.digit_abs j
      rw [Tuning.center,← sub_one_mul,sub_right_comm,sub_self,zero_sub,abs_mul,abs_neg,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hy
    have hh := hz.1.trans (radius_le hr j)
    rw [run,Nat.cast_zero]
    simp only [abs_le] at hq hd hh ⊢
    constructor <;> linarith
  | succ n ih =>
    have hu := ih (by omega)
    have hb := h.budget (n := n) (by omega)
    let y := run c r q f j z.1 n
    let i : Fin 3 := ⟨n,by omega⟩
    have hy : |y-digit j| ≤ H*s := hu.trans (by linarith)
    have hm := h.improved i.castSucc y ((h.center_size hy).trans (by norm_num))
    have hw : |y+shift c r i.castSucc y-digit j| ≤ H*s := by
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans ((add_le_add hu hm).trans (by linarith))
    have hf := (h.low.tight i j _ hw).1
    rw [run,dite_eq_left (show n < 3 by omega),Nat.cast_succ]
    change |f i j (y+shift c r i.castSucc y)-digit j| ≤ _
    change |y-digit j| ≤ _ at hu
    rw [abs_le] at hf hm hu ⊢
    constructor <;> linarith

theorem scalar_center (hz : z ∈ bset r j) (k : Fin 4) :
    |path c r q f j z.1 k-Tuning.center r k| ≤ r*width k*(3/2) := by
  have hv := mul_nonneg h.region.shift h.region.s_pos.le
  have hn := h.run_bound hz k.val (by omega)
  have hx := h.center_size (hn.trans (by linarith [h.budget (n := k.val) (by omega),h.cfg.pos]))
  rw [path,Tuning.chart,add_sub_cancel_left,abs_mul,
    abs_of_pos (mul_pos h.cfg.pos (DigitsReal.width_pos k))]
  exact mul_le_mul_of_nonneg_left hx (mul_pos h.cfg.pos (DigitsReal.width_pos k)).le

theorem init (x : ℝ) : path c r q f j x 0 = q*x := by
  have hr := h.cfg.pos
  norm_num [path,Tuning.chart,run,Tuning.center,digit,width]
  field_simp

theorem before (i : Fin 3) (x : ℝ) :
    unchart r i (c.scalar i.castSucc (path c r q f j x i.castSucc)) =
      let y := run c r q f j x i.val
      y+shift c r i.castSucc y := by
  let y := run c r q f j x i.val
  have he : Tuning.chart r i.castSucc (y+shift c r i.castSucc y) =
      c.scalar i.castSucc (path c r q f j x i.castSucc) :=
    StripOrbit.cell_displacement h.cfg.pos (c.scalar i.castSucc) i.castSucc y
  rw [← he,unchart_chart h.cfg.pos]

theorem after (i : Fin 3) (x : ℝ) :
    path c r q f j x i.succ =
      physical r f i j (c.scalar i.castSucc (path c r q f j x i.castSucc)) := by
  unfold physical
  simp only [Function.comp_apply,h.before]
  change Tuning.chart r i.succ (run c r q f j x (i.val+1)) = _
  rw [run,dite_eq_left i.isLt]

theorem outer_scalar (z : Ends) (k : Fin 4) :
    (oldArg k (point c r q t f j z)).1 = path c r q f j z.1 k := by
  fin_cases k
  · exact (h.init z.1).symm
  all_goals rfl

theorem outer_fast (hz : z ∈ bset r j) (k : Fin 4) :
    ‖(oldArg k (point c r q t f j z)).2‖ ≤ r := by
  have h₁ : ‖t • z.2‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.cfg.fast]
    exact (mul_le_of_le_one_right h.cfg.fast hz.2).trans (by linarith [h.cfg.fast,h.cfg.tsmall])
  have h₂ : max ‖t • z.2.1‖ ‖t • z.2.2‖ ≤ r := h₁
  have hr := h.cfg.pos
  fin_cases k
  · exact max_le ((le_max_left _ _).trans h₂) (show ‖(0:Right)‖ ≤ r by rw [norm_zero];exact hr.le)
  · change ‖(0 : Left × Right)‖ ≤ r
    rw [norm_zero]; exact hr.le
  · change ‖(0 : Left × Right)‖ ≤ r
    rw [norm_zero]; exact hr.le
  · exact max_le (show ‖(0:Left)‖ ≤ r by rw [norm_zero];exact hr.le) ((le_max_right _ _).trans h₂)

theorem old_open (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) (k : Fin 4) :
    bset r k ∈ 𝓝 (oldArg k v) := by
  let V := oldArg k (point c r q t f j z)
  have hd : dist (oldArg k v) V ≤ span η ε := (oldArg_dist k _ _).trans hp
  have hr := h.cfg.pos
  have hm : dist (oldArg k v).1 V.1 ≤ span η ε ∧ dist (oldArg k v).2 V.2 ≤ span η ε :=
    max_le_iff.mp hd
  have hs : |(oldArg k v).1-Tuning.center r k| < RoundBox.radius r k := by
    rw [← Real.dist_eq]
    refine (dist_triangle _ V.1 _).trans_lt ?_
    have hv : dist V.1 (Tuning.center r k) ≤ r*width k*(3/2) := by
      rw [Real.dist_eq,show V.1 = _ from h.outer_scalar z k]
      exact h.scalar_center hz k
    unfold RoundBox.radius
    linarith only [hm.1,hv,h.span_small,hr,mul_le_mul_of_nonneg_left (Tuning.width_bounds k).1 hr.le]
  have hf : ‖(oldArg k v).2‖ < 1 := by
    have hv : ‖V.2‖ ≤ r := h.outer_fast hz k
    exact (norm_le_norm_sub_add _ V.2).trans_lt (by
      rw [← dist_eq_norm]
      linarith only [hm.2,hv,h.span_small,h.cfg.narrow])
  have h₁ : Continuous (fun x : Ends => |x.1-Tuning.center r k|) := by fun_prop
  have h₂ : Continuous (fun x : Ends => ‖x.2‖) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds hs),
    h₂.continuousAt.eventually (gt_mem_nhds hf)] with x hx he using
      (show x ∈ bset r k from ⟨hx.le,he.le⟩)

theorem old_mem (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) (k : Fin 4) :
    oldArg k v ∈ bset r k := mem_of_mem_nhds (h.old_open hz hp k)

theorem origin_mem (hz : z ∈ bset r j) (k : Fin 4) :
    oldArg k (point c r q t f j z) ∈ bset r k :=
  h.old_mem hz (by rw [dist_self]; exact h.span_pos) k

theorem cell_input (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) (i : Fin 3) :
    dist (cellArg c i v).1 (c.scalar i.castSucc (path c r q f j z.1 i.castSucc))
      ≤ η+2*span η ε := by
  let u := oldArg i.castSucc v
  let V := oldArg i.castSucc (point c r q t f j z)
  have hu := h.old_mem hz hp i.castSucc
  have hv := h.origin_mem hz i.castSucc
  have hd : dist u V ≤ span η ε := (oldArg_dist _ _ _).trans hp
  have hh : dist u.1 V.1 ≤ span η ε := (le_max_left _ _).trans hd
  refine (dist_triangle _ (c.F i.castSucc V) _).trans ?_
  have ht₁ := ((h.old i.castSucc).lip u hu V hv).1
  have ht₂ := (h.old i.castSucc).sensitive.fast h.cfg.fast_nonneg hv
  change dist (c.F i.castSucc V) (c.scalar i.castSucc V.1) ≤ η at ht₂
  rw [show V.1 = _ from h.outer_scalar z i.castSucc] at ht₂
  change dist (c.F i.castSucc u) _ + _ ≤ _
  linarith only [ht₁,ht₂,hd,hh,h.span_pos]

theorem transfer_margin (hz : z ∈ bset r j) (i : Fin 3) {y : ℝ}
    (hy : dist y (c.scalar i.castSucc (path c r q f j z.1 i.castSucc))
      ≤ η+2*span η ε) :
    |unchart r i y-digit j| < H*s := by
  have hr := h.cfg.pos
  let v := c.scalar i.castSucc (path c r q f j z.1 i.castSucc)
  have hL : 0 < r*width i.castSucc := mul_pos hr (DigitsReal.width_pos _)
  have he : |unchart r i y-unchart r i v| ≤ r/2 := by
    unfold unchart
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL,div_le_iff₀ hL,← Real.dist_eq]
    exact hy.trans (h.cfg.margin.trans (by
      linarith only [mul_le_mul_of_nonneg_left (Tuning.width_bounds i.castSucc).1 (sq_nonneg r)]))
  let w := run c r q f j z.1 i.val
  have hn := h.run_bound hz i.val (by omega)
  have hb := h.budget (n := i.val) (by omega)
  have hh := mul_nonneg h.region.shift h.region.s_pos.le
  have hu : |w| ≤ 3/2 := h.center_size (hn.trans (by linarith))
  have hs := h.improved i.castSucc w (hu.trans (by norm_num))
  have hv : |unchart r i v-digit j| ≤ H*s-r := by
    unfold v
    rw [h.before]
    change |w+shift c r i.castSucc w-digit j| ≤ _
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add hn hs).trans hb)
  rw [abs_le] at he hv
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem cell_fast (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) (i : Fin 3) :
    ‖(cellArg c i v).2‖ ≤ 1 :=
  max_le (h.stable _ (h.old_mem hz hp i.castSucc)).2
    (h.stable _ (h.old_mem hz hp i.succ)).1

theorem cell_open (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) (i : Fin 3) :
    c.cell i ∈ 𝓝 (cellArg c i v) := by
  have ha := (h.transfer_margin hz i (h.cell_input hz hp i)).trans_le h.region.wide
  have hb : ‖(cellArg c i v).2‖ < 8 := (h.cell_fast hz hp i).trans_lt (by norm_num)
  have h₁ : Continuous (fun w : Arguments => |unchart r i w.1-digit j|) :=
    by unfold unchart; fun_prop
  have h₂ : Continuous (fun w : Arguments => ‖w.2‖) := by fun_prop
  rw [h.cells]
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds ha),
    h₂.continuousAt.eventually (gt_mem_nhds hb)] with w hw he using
      (show Branch r τ i j w from ⟨hw.le,he.le⟩)

theorem input_smooth (ho : ∀ k, oldArg k v ∈ bset r k) (i : Fin 3) :
    ContDiffAt ℝ 2 (cellArg c i) v := by
  have hf := (h.old i.castSucc).smooth _ (ho i.castSucc)
  have hg := (h.old i.succ).smooth _ (ho i.succ)
  exact (hf.1.comp v (oldArg_smooth _).contDiffAt).prodMk
    ((hf.2.2.comp v (oldArg_smooth _).contDiffAt).prodMk
      (hg.2.1.comp v (oldArg_smooth _).contDiffAt))

theorem tube_regular (hz : z ∈ bset r j)
    (hp : dist v (point c r q t f j z) ≤ span η ε) :
    c.tube ∈ 𝓝 v := by
  have ho := h.old_mem hz hp
  have hi := h.input_smooth ho
  have hc := h.cell_open hz hp
  have h₁ : ∀ᶠ q in 𝓝 v, ∀ k, oldArg k q ∈ c.link k := by
    refine eventually_all.mpr fun k => ?_
    rw [h.links]
    exact (oldArg_smooth k).continuous.continuousAt.tendsto.eventually
      (h.old_open hz hp k)
  have h₂ : ∀ᶠ q in 𝓝 v, ∀ i, cellArg c i q ∈ c.cell i :=
    eventually_all.mpr fun i => (hi i).continuousAt.tendsto.eventually (hc i)
  exact h₁.and h₂

theorem comparison_data (hz : z ∈ bset r j) :
    c.Comparison (endData q t z) (path c r q f j z.1) (fun i => physical r f i j) η ε ∧
    Metric.closedBall (nominal Left Right (path c r q f j z.1)) (span η ε) ⊆
      c.domain (endData q t z) := by
  let X := path c r q f j z.1
  let v := point c r q t f j z
  have hp : dist v v ≤ span η ε := by rw [dist_self];exact h.span_pos
  have hin (i : Fin 3) : Branch r τ i j (cellArg c i v) := by
    have hm := mem_of_mem_nhds (h.cell_open hz hp i)
    rw [h.cells] at hm
    exact hm
  refine ⟨⟨h.init _,fun i => h.after i _,?_,?_,?_⟩,?_⟩
  · intro k
    have hh := (h.old k).sensitive.fast h.cfg.fast_nonneg (h.origin_mem hz k)
    rw [h.outer_scalar] at hh
    exact hh
  · intro i
    let y : Arguments := (c.scalar i.castSucc (X i.castSucc),0,0)
    have hy : Branch r τ i j y :=
      ⟨(h.transfer_margin hz i (y := y.1) (by
        change dist y.1 y.1 ≤ _
        rw [dist_self]
        linarith [h.span_pos,h.cfg.fast_nonneg])).le.trans h.region.wide,by simp [y]⟩
    have hm := comparison_dist h.cfg.pos h.low (hin i) hy
    unfold comparison at hm
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ)/5 ≤ 5/4) dist_nonneg)
  · intro i
    exact ((h.pass i).jets _ (hin i)).1.le
  · intro w hw
    have hd : dist (endData q t z,w) (point c r q t f j z) ≤ span η ε := by
      rw [point,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact Metric.mem_closedBall.mp hw
    have he := mem_of_mem_nhds (h.tube_regular hz hd)
    exact he

theorem solve (hz : z ∈ bset r j) :
    c.Solves (endData q t z) (c.solution (endData q t z)) ∧
    dist (c.graph (endData q t z)) (point c r q t f j z) ≤ span η ε ∧
    |c.scaled p q t z-predicted c r p q f j z.1| ≤ (64*ε+81*η)/p := by
  obtain ⟨hc,hm⟩ := h.comparison_data hz
  obtain ⟨w,hw,hf,hd,he,_⟩ := LinkRound.Data.compose hc h.cfg.fast_nonneg h.cfg.nonneg
    h.bounds hm h.cfg.ppos
  have hs : c.Solves (endData q t z) w := ⟨hw,hf⟩
  have heq := h.bounds.solution_eq hs
  rw [← heq] at hs hd he
  refine ⟨hs,?_,he⟩
  rw [LinkRound.Data.graph,point,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact hd

theorem matched : Matched c r p q t η ε K M j := by
  refine ⟨h.cfg,h.old,h.links,h.bounds,?_,fun z hz => (h.solve hz).1,
    fun z hz => h.tube_regular hz (h.solve hz).2.1,
    fun z hz => h.old_open hz (h.solve hz).2.1,?_⟩
  · intro i x y hx hy
    rw [h.cells] at hx hy
    exact (h.pass i).dist_cell h.cfg.pos h.low hx hy
  · intro z hz i
    have hd := (h.solve hz).2.1
    have hv := mem_of_mem_nhds (h.cell_open hz hd i)
    rw [h.cells] at hv
    exact (h.pass i).jet h.cfg.pos h.low h.cfg.nonneg
      (h.cfg.error.trans h.cfg.sensitivity) h.region.curve h.region.wide h.region.force hv
      (h.transfer_margin hz i (h.cell_input hz hd i))

#print axioms matched
#print axioms solve
#print axioms run_bound
end Source
end Closing.Fold.Perturb

