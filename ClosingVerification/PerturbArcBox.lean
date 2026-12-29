module

public import ClosingVerification.PerturbArcRead

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A single collection of scalar boxes, for all clock directions and
all perturbation jets of bounded norm. The radius and bound are chosen
before the scalar quotient and the number of iterates. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}

def diffW (g : Input → ℝ) (q : Input) := fderiv ℝ g q (0,0,1)
def cost (g : Input → ℝ) (q : Input) :=
  |g q| + ‖fderiv ℝ g q‖ + |diffW g q| + |diffW (diffW g) q|

theorem cost_nonneg (g : Input → ℝ) (q : Input) : 0 ≤ cost g q := by
  unfold cost
  positivity

theorem cost_continuous {g : Input → ℝ} {q : Input} (hg : ContDiffAt ℝ 2 g q) :
    ContinuousAt (cost g) q := by
  have hd := hg.fderiv_right (m := 1) (by norm_num)
  have ht : ContDiffAt ℝ 1 (diffW g) q := hd.clm_apply contDiffAt_const
  have hh := ht.fderiv_right (m := 0) (by norm_num)
  exact ((hg.continuousAt.abs.add hd.continuousAt.norm).add ht.continuousAt.abs).add
    (hh.continuousAt.clm_apply continuousAt_const).abs

def position (f : Input → Unknown) (q : Input) := (f q).1

def expense (i : Fin 3) (j : Fin 4) (R : Right) (f : Input → Unknown) (q : Input) :=
  cost (position f) q + cost (displacement i R f) q + |offset i j R f q| +
    ‖correction R q.1 (f q).2‖

structure Region (a : Arc d i j) (R : Right) (f : Input → Unknown) (q : Input) : Prop where
  smooth : ContDiffAt ℝ 2 f q
  pos : ContDiffAt ℝ 2 (position f) q
  shift : ContDiffAt ℝ 2 (displacement i R f) q
  solved : residual a R (q,f q) = 0
  oval : ((f q).1,a.h (f q).1) ∈ Oval.component d.τ (i,j)

theorem dx_smooth (i : Fin 3) : ContDiff ℝ 2 (fun q : ℝ × Angular.V => dx i q.1 q.2) := by
  unfold dx Local.X₀ Local.X₁ Quadrics.M₁
  fun_prop

theorem dy_smooth (i : Fin 3) : ContDiff ℝ 2 (fun q : ℝ × Angular.V => dy i q.1 q.2) := by
  unfold dy Local.Y₀ Local.Y₁ Quadrics.M₂
  fun_prop

theorem neighborhood (a : Arc d i j) (p : Param) {R : Right} {f : Input → Unknown}
    (hs : ContDiffAt ℝ ∞ f (source p)) (ht : (f (source p)).1 = 0)
    (he : ∀ᶠ q in 𝓝 (source p), residual a R (q,f q) = 0) :
    (∀ᶠ q in 𝓝 (source p), Region a R f q) ∧
    ContinuousAt (expense i j R f) (source p) := by
  have h₂ : ContDiffAt ℝ 2 f (source p) := hs.of_le (by simp)
  have hc : ContDiffAt ℝ 2 (fun q => correction R q.1 (f q).2) (source p) := by
    unfold correction
    fun_prop
  have hx : ContDiffAt ℝ 2 (position f) (source p) := h₂.fst
  have hq : ContDiffAt ℝ 2 (fun q : Input => q.2.1) (source p) := by fun_prop
  have hq' := hq.prodMk hc
  have hdx := (dx_smooth i).contDiffAt.comp (source p) hq'
  have hdy := (dy_smooth i).contDiffAt.comp (source p) hq'
  have hd : ContDiffAt ℝ 2 (displacement i R f) (source p) :=
    (contDiffAt_const.sub (hq.pow 4)).mul (hdy.sub hdx)
  have ho : ContDiffAt ℝ 2 (offset i j R f) (source p) :=
    (contDiffAt_const.add hx).sub (((contDiffAt_const.sub (hq.pow 4)).mul hq).mul hdx)
  have hv : Tendsto (position f) (𝓝 (source p)) (𝓝 0) := by
    rw [← ht]
    exact hx.continuousAt
  have hh := a.graph 0 ⟨neg_nonpos.mpr a.pos.le,a.pos.le⟩
  refine ⟨?_,(((cost_continuous hx).add (cost_continuous hd)).add ho.continuousAt.abs).add
    hc.continuousAt.norm⟩
  filter_upwards [h₂.eventually (by decide),hx.eventually (by decide),
    hd.eventually (by decide),he,hv.eventually hh] with q hq hq₁ hq₂ hq₃ hq₄
  exact ⟨hq,hq₁,hq₂,hq₃,hq₄⟩

def raw (p : Direction × Switch.Params) : Param := (p.1.val,p.2)

def Box (a : Arc d i j) (t C : ℝ) (p : Direction × Switch.Params) : Prop :=
  ∃ (R : Right) (f : Input → Unknown), ∀ q, dist q (source (raw p)) ≤ t →
    Region a R f q ∧ expense i j R f q ≤ C

theorem uniform_box (a : Arc d i j) (K : ℝ) :
    ∃ t C : ℝ, 0 < t ∧ 1 ≤ C ∧ ∀ z φ, ‖φ‖ ≤ K → Box a t C (z,φ) := by
  have hk : IsCompact (univ : Set Direction) := by
    rw [← range_eq_univ.mpr System.angles_surjective]
    exact isCompact_range System.angles_continuous
  have h₁ : Continuous (source ∘ raw) := by unfold source raw; fun_prop
  let V := (univ : Set Direction) ×ˢ Metric.closedBall (0:Switch.Params) K
  have hu : IsCompact V := hk.prod (isCompact_closedBall _ _)
  let P : ℝ → Direction × Switch.Params → Prop := fun t p =>
    ∃ (R : Right) (f : Input → Unknown), ∀ q, dist q (source (raw p)) ≤ t →
      Region a R f q ∧ t * expense i j R f q ≤ 1
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ V, P t p := by
    apply hu.eventually_forall_of_forall_eventually
    intro p _
    obtain ⟨R,f,_,hf,hs,he,_⟩ := local_solve a p.1 p.2
    obtain ⟨hr,hb⟩ := neighborhood a (raw p) hs (congrArg Prod.fst hf) he
    have hc : ∀ᶠ v : ℝ × Input in 𝓝 (0,source (raw p)),
        Region a R f v.2 ∧ v.1 * expense i j R f v.2 < 1 := by
      have h : ContinuousAt (fun v : ℝ × Input => v.1 * expense i j R f v.2)
          (0,source (raw p)) :=
        (continuousAt_fst : ContinuousAt Prod.fst ((0:ℝ),source (raw p))).mul
          (hb.comp (f := Prod.snd) (x := ((0:ℝ),source (raw p))) continuousAt_snd)
      exact ((continuousAt_snd : ContinuousAt Prod.snd ((0:ℝ),source (raw p))).eventually hr).and
        (h.eventually (gt_mem_nhds (by simp)))
    obtain ⟨r,hp,h⟩ := Metric.eventually_nhds_iff.mp hc
    have ht : ∀ᶠ v : ℝ × Direction × Switch.Params in 𝓝 (0,p),
        dist v.1 0 < r ∧ v.1 + dist (source (raw v.2)) (source (raw p)) < r := by
      refine Eventually.and ?_ ?_
      · exact (continuous_fst.dist continuous_const).continuousAt.eventually
          (gt_mem_nhds (by simpa using hp))
      · have ht : Continuous (fun v : ℝ × Direction × Switch.Params =>
            v.1 + dist (source (raw v.2)) (source (raw p))) :=
          continuous_fst.add ((h₁.comp continuous_snd).dist continuous_const)
        exact ht.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
    filter_upwards [ht] with v hv
    refine ⟨R,f,fun q hq => ?_⟩
    have hdist : dist (v.1,q) (0,source (raw p)) < r := by
      rw [Prod.dist_eq]
      exact max_lt hv.1 ((dist_triangle _ (source (raw v.2)) _).trans_lt
        ((add_le_add_left hq _).trans_lt hv.2))
    have hh := h hdist
    exact ⟨hh.1,hh.2.le⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (hpos.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,max 1 (1/t),ht,le_max_left _ _,fun z φ hφ => ?_⟩
  obtain ⟨R,f,hf⟩ := h (z,φ) ⟨mem_univ _,by simpa [Metric.mem_closedBall] using hφ⟩
  refine ⟨R,f,fun q hq => ⟨(hf q hq).1,le_trans ?_ (le_max_right _ _)⟩⟩
  rw [le_div_iff₀ ht,mul_comm]
  exact (hf q hq).2

theorem common_box (A : Arcs d) (K : ℝ) :
    ∃ t C : ℝ, 0 < t ∧ 1 ≤ C ∧ ∀ i j z φ, ‖φ‖ ≤ K → Box (A i j) t C (z,φ) := by
  choose r M hr hM hh using fun i j => uniform_box (A i j) K
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, t ≤ r i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_le_nhds (hr i j)
  have h' : ∀ᶠ C in atTop, ∀ i j, M i j ≤ C :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨C,hC,hC'⟩ := ((eventually_ge_atTop (1:ℝ)).and h').exists
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,C,ht,hC,fun i j z φ hφ => ?_⟩
  obtain ⟨R,f,hf⟩ := hh i j z φ hφ
  refine ⟨R,f,fun q hq => ?_⟩
  obtain ⟨he,hb⟩ := hf q (hq.trans (ht' i j))
  exact ⟨he,hb.trans (hC' i j)⟩

theorem input_derivative (i : Fin 3) (j : Fin 4) (p : Param) (s U w : ℝ) :
    HasDerivAt (input i j p s U) (0,0,1) w :=
  (hasDerivAt_const w p).prodMk ((hasDerivAt_const w s).prodMk
    (((hasDerivAt_id' w).sub_const (digit j)).sub_const _))

structure ScalarBounds (g : ℝ → ℝ) (x C : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 g x
  value : |g x| ≤ C
  slope : |deriv g x| ≤ C
  curve : |deriv (deriv g) x| ≤ C

theorem scalar_bounds {g : Input → ℝ} {v : ℝ → Input} {x C : ℝ}
    (hv : ContDiff ℝ 2 v) (hd : ∀ y, HasDerivAt v (0,0,1) y)
    (hg : ContDiffAt ℝ 2 g (v x)) (hc : cost g (v x) ≤ C) :
    ScalarBounds (g ∘ v) x C := by
  have h₁ : deriv (g ∘ v) =ᶠ[𝓝 x] diffW g ∘ v := by
    filter_upwards [hv.continuous.continuousAt.eventually (hg.eventually (by decide))]
      with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y (hd y)).deriv
  have h₂ : ContDiffAt ℝ 1 (diffW g) (v x) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd₂ : deriv (deriv (g ∘ v)) x = diffW (diffW g) (v x) := by
    rw [h₁.deriv_eq]
    exact ((h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hd x)).deriv
  have hp : 0 ≤ ‖fderiv ℝ g (v x)‖ := by positivity
  unfold cost at hc
  refine ⟨hg.comp x hv.contDiffAt,?_,?_,?_⟩
  · change |g (v x)| ≤ C
    linarith [abs_nonneg (diffW g (v x)),abs_nonneg (diffW (diffW g) (v x))]
  · rw [h₁.self_of_nhds,Function.comp_apply]
    linarith [abs_nonneg (g (v x)),abs_nonneg (diffW (diffW g) (v x))]
  · rw [hd₂]
    linarith [abs_nonneg (g (v x)),abs_nonneg (diffW g (v x))]

#print axioms common_box
#print axioms scalar_bounds
end Closing.PerturbArc

