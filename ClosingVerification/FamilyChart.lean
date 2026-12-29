module

public import ClosingVerification.ParametricChart

@[expose] public section
/-! A family of charts obtained directly from the spectral bounds and
the first and second derivatives of the one-step remainders. -/
noncomputable section
namespace Closing.Saddle
open Filter Set Topology Center
open scoped NNReal
set_option maxHeartbeats 1300000

variable {P E F : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : P}

theorem RegularAt.reindex {f : P → E → F} {j : P → P} (h : RegularAt p f)
    (hj : j =ᶠ[𝓝 p] id) : RegularAt p (fun q => f (j q)) := by
  intro x
  have hv : ∀ᶠ z : P × E in 𝓝 (p,x), j z.1 = z.1 := by
    have hh : Tendsto (@Prod.fst P E) (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
    exact hh.eventually (show ∀ᶠ q in 𝓝 p, j q = q from hj)
  refine ⟨?_,(h x).value.congr ?_,(h x).first.congr ?_,(h x).second.congr ?_⟩
  · filter_upwards [(h x).smooth,hv] with z hz he
    rw [he]; exact hz
  all_goals filter_upwards [hv] with z he; rw [he]

namespace GraphGrowth
section
variable {S U : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

def FamilyBounds (p : P) (m : E × F → S × U) (s : ℝ) (f : P → E × F → E × F) : Prop :=
  ∃ (a b : ℝ≥0) (ε : P → ℝ≥0) (G : P → S × U → S × U),
    (a:ℝ) < s ∧ (b:ℝ)*max s (s^2) < 1 ∧
    Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) ∧ ε p = 0 ∧
    ∀ᶠ q in 𝓝 p, Function.Semiconj m (f q) (G q) ∧ BoundsAt (G q) a b (ε q)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem FamilyBounds.sheet [CompleteSpace S] [CompleteSpace U]
    {m : E × F → S × U} {s : ℝ} {f : P → E × F → E × F}
    (h : FamilyBounds p m s f) (hm : ∀ x, ‖m x‖ = ‖x‖) :
    ∃ d : P → Sheet S U, (d p).fn = 0 ∧ RegularAt p (fun q => (d q).fn) ∧
    ∀ᶠ q in 𝓝 p, ∀ x, (m x).2 = (d q).fn (m x).1 ↔ OrbitGrowth s (f q) x := by
  obtain ⟨a,b,ε,G,ha,hb,he,h₀,hu⟩ := h
  obtain ⟨d,hz,hj,hg⟩ := block_family (T := G) (a.coe_nonneg.trans_lt ha) ha hb he h₀
    (hu.mono fun _ hq => hq.2)
  refine ⟨d,hz,hj,?_⟩
  filter_upwards [hu,hg] with q hq hg' x
  exact (hg' (m x)).trans (orbitGrowth_transport m hm hq.1 x)
end

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace L]
    [CompleteSpace T] [CompleteSpace Z]

theorem family_chart {w : Weights} {f : P → Space Y L T Z ≃ Space Y L T Z}
    (st : FamilyBounds p id w.st (fun q => ⇑(f q)))
    (un : FamilyBounds p (fun x => (x.2,x.1)) w.un (fun q => ⇑(f q).symm))
    (noL : FamilyBounds p (fun x => ((x.1.1,x.2),x.1.2)) w.noL (fun q => ⇑(f q).symm))
    (noZ : FamilyBounds p (fun x => ((x.1,x.2.1),x.2.2)) w.noZ (fun q => ⇑(f q)))
    (fast : FamilyBounds p (fun x => (x.2.2,x.1,x.2.1)) w.fast (fun q => ⇑(f q).symm)) :
    ∃ e : P → Space Y L T Z ≃ Space Y L T Z, e p = Equiv.refl _ ∧
      RegularAt p (fun q => ⇑(e q)) ∧ RegularAt p (fun q => ⇑(e q).symm) ∧
      (∀ q, ContDiff ℝ 2 (e q) ∧ ContDiff ℝ 2 (e q).symm ∧ e q 0 = 0) ∧
      ∀ᶠ q in 𝓝 p, Aligned w (f q) (e q) ∧ Invariant (conjugate (f q) (e q)) := by
  obtain ⟨a,ha,ca,ua⟩ := st.sheet (fun _ => rfl)
  obtain ⟨b,hb,cb,ub⟩ := un.sheet (by intro x; simp only [Prod.norm_def,max_comm,max_assoc])
  obtain ⟨c,hc,cc,uc⟩ := noL.sheet (by intro x; simp only [Prod.norm_def,max_comm,max_left_comm,max_assoc])
  obtain ⟨d,hd,cd,ud⟩ := noZ.sheet (by intro x; simp only [Prod.norm_def,max_assoc])
  obtain ⟨g,hg,cg,ug⟩ := fast.sheet (by intro x; simp only [Prod.norm_def,max_comm,max_assoc])
  classical
  obtain ⟨W,hW,hall⟩ := eventually_iff_exists_mem.mp (ua.and (ub.and (uc.and (ud.and ug))))
  let j := fun q => if q ∈ W then q else p
  have hj : j =ᶠ[𝓝 p] id := by
    filter_upwards [hW] with q hq
    exact ite_eq_left hq
  have hw (q : P) : j q ∈ W := by
    unfold j; split
    · assumption
    · exact mem_of_mem_nhds hW
  let D : ∀ q : P, Data w (f (j q)) := fun q =>
    let u := hall (j q) (hw q)
    ⟨a (j q),b (j q),c (j q),d (j q),g (j q),u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2⟩
  have hv : Five.Varies p (fun q => (D q).five) := by
    refine ⟨?_,ca.reindex hj,cb.reindex hj,cc.reindex hj,cd.reindex hj,
      (cg.reindex hj).post contDiff_snd⟩
    change (a (j p)).fn = 0 ∧ (b (j p)).fn = 0 ∧ (c (j p)).fn = 0 ∧
      (d (j p)).fn = 0 ∧ (fun z => ((g (j p)).fn z).2) = 0
    rw [show j p = p from hj.eq_of_nhds,hg]
    exact ⟨ha,hb,hc,hd,rfl⟩
  obtain ⟨e,h₀,he,hi,hf⟩ := hv.straighten
  refine ⟨e,h₀,he,hi,fun q => ⟨(hf q).1,(hf q).2.1,(hf q).2.2.1⟩,?_⟩
  filter_upwards [hj] with q hq
  have al : Aligned w (f (j q)) (e q) := by
    intro x
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hf q).2.2.2 x
    exact ⟨h₁.trans ((D q).un_iff x),h₂.trans ((D q).st_iff x),
      h₃.trans ((D q).noL_iff x),h₄.trans ((D q).noZ_iff x),h₅.trans ((D q).ray_iff x)⟩
  rw [show j q = q from hq] at al
  exact ⟨al,al.invariant⟩

#print axioms FamilyBounds.sheet
#print axioms family_chart
end GraphGrowth
end Closing.Saddle

