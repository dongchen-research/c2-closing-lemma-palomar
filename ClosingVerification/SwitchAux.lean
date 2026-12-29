module

public import ClosingVerification.BoxOrbits

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Eliminating the auxiliary coordinates at the actual switch. The
same extended inverse computes both remaining equations, even if the
arrow is outside the neighborhood of the local inverse at zero. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripDomain
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global
open StripPeriodic Local.Split
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 90000
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}

abbrev Aux := (Clock × ℝ) × ℝ × Angular.Y
def extract (P Q : Model) : Aux := ((P.1.2.1,P.1.2.2.2 0),Q.1.1,Q.2)

def auxLinear (r : ℝ) (x : Angular.V) : Aux :=
  let t := Local.physical r x
  ((Local.flip t.2.1,t.2.2.2 0),-t.1,cons t.2.2.1 (tail t.2.2.2))
def auxBase : Aux := (((16:ℝ) • Local.e,0),-6,0)

def unpackP (r : ℝ) (x : Angular.V) (y : Aux) : ℝ × Clock × Angular.Y :=
  let t := Local.physical r x
  (t.2.2.1,y.1.1,cons y.1.2 (tail t.2.2.2))
def unpackQ (r : ℝ) (x : Angular.V) (y : Aux) : ℝ × ℝ × Angular.Y :=
  ((Local.physical r x).2.2.2 0,y.2)

namespace Extension
variable (e : Extension a p C)

def aux (g : Global.Diff) (x : Angular.V × Angular.Y) : Aux :=
  let z := e.u g (Solution.insert (s^4) x)
  extract (prep z) (e.read g z)

theorem aux_regular : Saddle.RegularAt (nominal a p) e.aux := by
  have hi : ContDiff ℝ 2 (Solution.insert (s^4)) :=
    (((smooth_physical _).comp contDiff_fst).prodMk contDiff_snd).of_le (by simp)
  have h := e.inverse.pre hi
  have hf : ContDiff ℝ 2 (fun x : Model × Model => extract x.1 x.2) := by
    unfold extract
    fun_prop
  exact ((h.post (prep_smooth.of_le (by simp))).pair (e.regular.comp h)).post hf

theorem aux_reference (x : Angular.V × Angular.Y) :
    e.aux (nominal a p) x = auxBase + auxLinear (s^4) x.1 := by
  simp only [aux,e.identity,id,e.reference,step_eq]
  simp only [extract,auxLinear,auxBase,Solution.insert,prep,Prod.mk_add_mk,add_zero,zero_add,sub_eq_add_neg,add_comm]

theorem insert_mixed {g : Global.Diff} {z : Model} (hz : prep z ∈ e.U) :
    Solution.insert (s^4) (StripGate.mixedInput C g (s^4) z,z.2) = replace e.read g z := by
  refine Prod.ext ?_ ?_
  · change Local.physical _ (Local.inverse _ (C.replace g z).1) = _
    rw [Local.physical_inverse (by linarith [a.scale.shift]) _,replace,e.agrees g z hz]
    rfl
  · rw [replace,pack_eq]; rfl

theorem aux_switch {g : Global.Diff} (hs : LeftInverse (e.u g) (replace e.read g))
    {z : Model} (hz : prep z ∈ e.U) :
    e.aux g (StripGate.mixedInput C g (s^4) z,z.2) = extract (prep z) (C.read g z) := by
  simp only [aux,e.insert_mixed hz,hs z,e.agrees g z hz]

end Extension

structure Match (e : Extension a p C) (g : Global.Diff) (P : VP) (Q : VQ)
    (X : Angular.V) (Y : Aux) : Prop where
  clock : X.1 = P.1.1
  plane : zRead X.2.1 = Q.1.1
  pData : P.2 = unpackP (s^4) X Y
  qData : Q.2 = unpackQ (s^4) X Y
  auxiliary : Y = e.aux g (X,P.1.2)
  remaining : Q.1.2 = e.full g (X,P.1.2)

theorem Extension.match_switch (e : Extension a p C) {g : Global.Diff}
    (hs : LeftInverse (e.u g) (replace e.read g)) {z : Model} (hz : prep z ∈ e.U) :
    Match e g (atP (prep z)) (atQ (C.read g z)) (StripGate.mixedInput C g (s^4) z)
      (extract (prep z) (C.read g z)) := by
  have hf := e.full_switch hs z hz
  have ha := e.aux_switch hs hz
  refine ⟨?_,?_,?_,?_,ha.symm,hf.symm⟩
  · change (Local.inverse _ (C.replace g z).1).1 = z.1.1
    rw [Frame.replace,pack_eq]; rfl
  · change zRead (Local.inverse _ (C.replace g z).1).2.1 = zRead (C.read g z).1.2.1
    rw [Frame.replace,pack_eq]; rfl
  · rw [unpackP,StripGate.mixedInput,Local.physical_inverse (by linarith [a.scale.shift]) _,
      Frame.replace,pack_eq]
    simp only [extract,prep,tail_cons,cons_tail]
    rfl
  · rw [unpackQ,StripGate.mixedInput,Local.physical_inverse (by linarith [a.scale.shift]) _,
      Frame.replace,pack_eq]
    rfl

#print axioms Extension.aux_regular
#print axioms Extension.aux_reference
#print axioms Extension.match_switch
end Closing.StripDomain
