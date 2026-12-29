module

public import ClosingVerification.PerturbArcNormal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Inverse estimate in the lifted comparison coordinates. We first
control the observation X₁ independently of the scalar quotient. The
loss s⁻⁴ appears only when X₀ + s⁴X₁ is substituted for X₁. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbImplicit
open Angular Fold.Nominal PerturbArc Module
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s t C : ℝ}

def X : Angular.V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := Local.X₀
    map_add' := fun x y => by simp [Local.X₀]; ring
    map_smul' := fun r x => by simp [Local.X₀]; ring }

def Xone : Angular.V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := Local.X₁
    map_add' := fun x y => by simp [Local.X₁,Quadrics.M₁]; ring
    map_smul' := fun r x => by simp [Local.X₁,Quadrics.M₁]; ring }

def tangent (d : Switch.Data Δ) (x : Angular.V) (k : Angular.V) : Prop :=
  k.1 = 0 ∧ k.2.1 = 0 ∧ d.B x k = 0 ∧ X k = 0 ∧ Xone k = 1

theorem path_tangent (a : Arc d i j) (z : Direction)
    (ht : t ∈ Icc (-a.size) a.size) : ∃ k, tangent d (nominal a z.val t) k := by
  let f := nominal a z.val
  let p : ℝ → Oval.Plane := fun u => (u,a.h u)
  have hp : DifferentiableAt ℝ p t := differentiableAt_id.prodMk (a.regular t ht)
  let g := Sample.path d.τ d.ρ i j z ∘ p
  let v := deriv g t
  have hg : HasDerivAt g v t :=
    ((Sample.smooth_path d.τ d.ρ i j z).differentiableAt.comp t hp).hasDerivAt
  have hf : HasDerivAt f (uAxis v) t :=
    (hasDerivAt_const _ (1:ℝ)).prodMk ((hasDerivAt_const _ z.val).prodMk hg)
  have he : HasDerivAt (fun _ : ℝ => (0:Y)) (d.B (f t) (uAxis v)) t := by
    apply ((d.system.derivative d.symm _).comp_hasDerivAt t hf).congr_of_eventuallyEq
    filter_upwards [a.graph _ ht] with u hu
    exact ((d.system.G_zero_iff _).mpr (Sample.on_ovals d.geom i j z _ hu)).symm
  have hx : X (uAxis v) = 0 := by
    have hh : HasDerivAt (fun _ : ℝ => DigitsReal.digit i.castSucc) (X (uAxis v)) t := by
      apply (X.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
      exact Eventually.of_forall (fun u => (Local.observations d.τ d.ρ i j z (p u)).1.symm)
    exact hh.unique (hasDerivAt_const _ _)
  let m := DigitsReal.width i.castSucc
  have hy : Xone (uAxis v) = m := by
    have hh : HasDerivAt (fun u : ℝ => m * (DigitsReal.digit j + u)) (Xone (uAxis v)) t := by
      apply (Xone.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
      exact Eventually.of_forall (fun u => (Local.observations d.τ d.ρ i j z (p u)).2.2.1.symm)
    simpa only [mul_one] using hh.unique (((hasDerivAt_id' t).const_add _).const_mul m)
  have hz := he.unique (hasDerivAt_const _ _)
  have hm : m ≠ 0 := by unfold m; linarith [(Tuning.width_bounds i.castSucc).1]
  refine ⟨m⁻¹ • uAxis v,?_,?_,?_,?_,?_⟩
  · exact smul_zero _
  · exact smul_zero _
  · rw [map_smul,hz,smul_zero]
  · rw [map_smul,hx,smul_zero]
  · rw [map_smul,hy,smul_eq_mul,inv_mul_cancel₀ hm]

def main (d : Switch.Data Δ) (x v : Angular.V) : ℝ × Clock × Y :=
  (v.1,v.2.1,d.B x v)

def readout (d : Switch.Data Δ) (x v : Angular.V) : ℝ × ℝ × Clock × Y :=
  (Xone v,main d x v)

theorem trivial_kernel (a : Arc d i j) (z : Direction) {v : Angular.V}
    (hv : readout d (nominal a z.val 0) v = 0) : v = 0 := by
  rw [nominal_zero] at hv
  have h₁ : Xone v = 0 := congrArg Prod.fst hv
  have h₂ : v.1 = 0 := congrArg (fun w => w.2.1) hv
  have h₃ : v.2.1 = 0 := congrArg (fun w => w.2.2.1) hv
  have h₄ : d.B (d.system.A i j z) v = 0 := congrArg (fun w => w.2.2.2) hv
  obtain ⟨k,hk⟩ := path_tangent a z (t := 0) ⟨neg_nonpos.mpr a.pos.le,a.pos.le⟩
  rw [nominal_zero] at hk
  have he : uAxis k.2.2 = k := Prod.ext hk.1.symm (Prod.ext hk.2.1.symm rfl)
  have hf : uAxis v.2.2 = v := Prod.ext h₂.symm (Prod.ext h₃.symm rfl)
  let J := (d.B (d.system.A i j z)).comp uAxis
  have hs : Function.Surjective J := Sample.contact_rank d.geom d.symm i j z
  have h₀ : k.2.2 ≠ 0 := by
    intro h
    have hu := hk.2.2.2.2
    rw [← he,h,map_zero,map_zero] at hu
    exact zero_ne_one hu
  have h₅ : J k.2.2 = 0 := by rw [LinearMap.comp_apply,he]; exact hk.2.2.1
  have h₆ : Submodule.span ℝ {k.2.2} = LinearMap.ker J := by
    refine Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr h₅)) ?_
    rw [finrank_span_singleton h₀]
    have hd := J.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hd
    simp only [finrank_pi,Fintype.card_fin] at hd
    omega
  have hm : v.2.2 ∈ Submodule.span ℝ {k.2.2} := by
    rw [h₆,LinearMap.mem_ker,LinearMap.comp_apply,hf]
    exact h₄
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hh : v = c • k := by
    calc
      v = uAxis v.2.2 := hf.symm
      _ = uAxis (c • k.2.2) := congrArg _ hc.symm
      _ = c • k := by rw [map_smul,he]
  rw [hh,map_smul,hk.2.2.2.2,smul_eq_mul,mul_one] at h₁
  rw [hh,h₁,zero_smul]

theorem main_sub (d : Switch.Data Δ) (x u v : Angular.V) (r : ℝ) :
    main d x (u-r • v) = main d x u - r • main d x v := by
  simp [main,map_sub,map_smul]

theorem raw_scale (d : Switch.Data Δ) (x v : Angular.V) (r : ℝ) :
    readout d x (r • v) = r • readout d x v := by
  simp [readout,main,map_smul]

theorem raw_lower (a : Arc d i j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Icc (-a.size) a.size ∧
      ∀ (z : Direction) (v : Angular.V), ‖v‖ ≤ C * ‖readout d (nominal a z.val t) v‖ := by
  let K := (univ : Set Direction) ×ˢ Metric.sphere (0:Angular.V) 1
  have hk : IsCompact K := by
    have hz : IsCompact (univ : Set Direction) := by
      rw [← range_eq_univ.mpr System.angles_surjective]
      exact isCompact_range System.angles_continuous
    exact hz.prod (isCompact_sphere _ _)
  let b := fun p : ℝ × Direction × Angular.V =>
    readout d (nominal a p.2.1.val p.1) p.2.2
  have hc (q : Direction × Angular.V) : ContinuousAt b (0,q) := by
    have hn : ContinuousAt (fun p : ℝ × Direction × Angular.V =>
        nominal a p.2.1.val p.1) (0,q) :=
      (nominal_smooth a q.1.val).continuousAt.comp
        (f := fun p : ℝ × Direction × Angular.V => (p.2.1.val,p.1))
        (x := (0,q)) (by fun_prop)
    have hp : ContinuousAt (fun p : ℝ × Direction × Angular.V => p.2.2) (0,q) := by fun_prop
    exact (Xone.continuous.continuousAt.comp hp).prodMk
      (hp.fst.prodMk (hp.snd.fst.prodMk ((d.system.polarCLM.continuous.continuousAt.comp hn).clm_apply hp)))
  have hl : ∀ᶠ m : ℝ in 𝓝 0, ∀ q ∈ K, m < ‖b (0,q)‖ := by
    apply hk.eventually_forall_of_forall_eventually
    intro q hq
    have hn : 0 < ‖b (0,q)‖ := norm_pos_iff.mpr (by
      intro h
      have he : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2
      rw [trivial_kernel a q.1 h,norm_zero] at he
      exact zero_ne_one he)
    have ht : ContinuousAt (fun p : ℝ × Direction × Angular.V => ‖b (0,p.2)‖) (0,q) :=
      ((hc q).comp (f := fun p : ℝ × Direction × Angular.V => (0,p.2))
        (x := (0,q)) (by fun_prop)).norm
    exact continuousAt_fst.tendsto.eventually_lt ht.tendsto hn
  have hp : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  obtain ⟨m,hm,hh⟩ := (hp.and (hl.filter_mono nhdsWithin_le_nhds)).exists
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ K, m < ‖b (t,q)‖ := by
    apply hk.eventually_forall_of_forall_eventually
    intro q hq
    exact (hc q).norm.eventually (lt_mem_nhds (hh q hq))
  refine ⟨max 1 (1/m),le_max_left _ _,?_⟩
  filter_upwards [ht,Icc_mem_nhds (neg_lt_zero.mpr a.pos) a.pos] with t h ht'
  refine ⟨ht',fun z v => ?_⟩
  have hC : 0 ≤ max 1 (1/m) := by positivity
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    positivity
  have h₀ := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Angular.V) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ h₀.ne']
  have h₁ := (h (z,‖v‖⁻¹ • v) ⟨mem_univ _,hu⟩).le
  change m ≤ ‖readout d (nominal a z.val t) (‖v‖⁻¹ • v)‖ at h₁
  rw [raw_scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),le_inv_mul_iff₀ h₀] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [one_div,le_inv_mul_iff₀ hm,mul_comm]
  exact h₁

#print axioms raw_lower
end Closing.PerturbImplicit

