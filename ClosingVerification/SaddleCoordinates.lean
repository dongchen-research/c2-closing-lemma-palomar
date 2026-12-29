module

public import ClosingVerification.RegularFamily

@[expose] public section
/-! Transport of coordinate changes with both spatial jets under a
continuous change of the parameter, recentering and fixed regrouping. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Center
set_option maxHeartbeats 1050000

variable {P Q E F : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : P} {q : Q}

theorem RegularAt.along {f : P → E → F} (h : RegularAt p f) {j : Q → P}
    (hc : ContinuousAt j q) (he : j q = p) :
    RegularAt q (fun z => f (j z)) := by
  subst p
  intro x
  have ht : ContinuousAt (fun w : Q × E => (j w.1,w.2)) (q,x) :=
    (hc.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  have hv := (h x).value.tendsto.comp ht.tendsto
  have hd := (h x).first.tendsto.comp ht.tendsto
  have hs := (h x).second.tendsto.comp ht.tendsto
  exact ⟨ht.eventually (h x).smooth,hv,hd,hs⟩

theorem RegularAt.constant {c : P → F} (hc : ContinuousAt c p) :
    RegularAt p (fun q (_ : E) => c q) := by
  intro x
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,hc.comp continuousAt_fst,?_,?_⟩
  · apply (show ContinuousAt (fun _ : P × E => (0 : E →L[ℝ] F)) (p,x) from continuousAt_const).congr
    filter_upwards with z
    symm; exact (show HasFDerivAt (fun _ : E => c z.1) (0 : E →L[ℝ] F) z.2 from hasFDerivAt_const _ _).fderiv
  · have ht (q : P) : fderiv ℝ (fun _ : E => c q) = 0 := by ext; simp
    have hv : fderiv ℝ (0 : E → E →L[ℝ] F) = 0 := by ext; simp
    simp only [ht,hv,Pi.zero_apply]
    exact continuousAt_const

theorem RegularAt.linear {L : P → E →L[ℝ] F} (h : ContinuousAt L p) :
    RegularAt p (fun q => ⇑(L q)) := by
  intro x
  refine ⟨Eventually.of_forall fun z => (L z.1).contDiff.contDiffAt,
    (h.comp continuousAt_fst).clm_apply continuousAt_snd,?_,?_⟩
  · apply (show ContinuousAt (fun z : P × E => L z.1) (p,x) from h.comp continuousAt_fst).congr
    exact Eventually.of_forall fun z => (L z.1).fderiv.symm
  · have hl (q : P) : fderiv ℝ (L q) = Function.const E (L q) :=
      funext fun _ => (L q).fderiv
    simp only [hl,fderiv_const]
    exact continuousAt_const

theorem RegularAt.jet {f : P → E → F} (h : RegularAt p f) :
    ContinuousAt (fun q => fderiv ℝ (f q) 0) p :=
  (h 0).first.comp (f := fun q => (q,(0:E))) (continuousAt_id.prodMk_nhds continuousAt_const)

structure Coordinates (p : P) (e : P → E ≃ E) : Prop where
  base : e p = Equiv.refl _
  fwd : RegularAt p (fun q => ⇑(e q))
  bwd : RegularAt p (fun q => ⇑(e q).symm)

namespace Coordinates
variable {e a : P → E ≃ E}

theorem along (h : Coordinates p e) {j : Q → P} (hc : ContinuousAt j q) (he : j q = p) :
    Coordinates q (fun z => e (j z)) :=
  ⟨by rw [he,h.base],h.fwd.along hc he,h.bwd.along hc he⟩

theorem conjugate (h : Coordinates p e) {f : P → E → E} (hf : RegularAt p f) :
    RegularAt p (fun q x => e q (f q ((e q).symm x))) :=
  h.fwd.comp (hf.comp h.bwd)

theorem trans (h : Coordinates p e) (k : Coordinates p a) :
    Coordinates p (fun q => (e q).trans (a q)) :=
  ⟨by rw [h.base,k.base]; rfl,k.fwd.comp h.fwd,h.bwd.comp k.bwd⟩

def shift (c : E) : E ≃ E :=
  ⟨fun x => x - c,fun x => x + c,fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩

theorem recenter {c : P → E} (hc : ContinuousAt c p) (hz : c p = 0) :
    Coordinates p (fun q => shift (c q)) := by
  refine ⟨?_,(RegularAt.const contDiff_id).sub (RegularAt.constant hc),
    (RegularAt.const contDiff_id).add (RegularAt.constant hc)⟩
  ext x; simp [shift,hz]

def pull (J : F ≃L[ℝ] E) (g : E ≃ E) : F ≃ F :=
  (J.toEquiv.trans g).trans J.symm.toEquiv

theorem regroup (h : Coordinates p e) (J : F ≃L[ℝ] E) :
    Coordinates p (fun q => pull J (e q)) := by
  refine ⟨?_,(h.fwd.pre J.contDiff).post J.symm.contDiff,
    (h.bwd.pre J.contDiff).post J.symm.contDiff⟩
  ext x
  exact (show J.symm (e p (J x)) = x by rw [h.base]; exact J.symm_apply_apply x)

#print axioms conjugate
#print axioms recenter
#print axioms regroup
#print axioms along
end Coordinates
end Closing.Saddle
