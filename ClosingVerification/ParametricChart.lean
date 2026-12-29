module

public import ClosingVerification.RegularFamily
public import ClosingVerification.GraphGrowth
public import ClosingVerification.GraphJoint

@[expose] public section
/-! Continuity of the simultaneous chart and its inverse through two spatial derivatives. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Center
set_option maxHeartbeats 1300000
variable {Y L T Z P : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Five
variable {d : P → Five Y L T Z}

structure Varies (p : P) (d : P → Five Y L T Z) : Prop where
  zero : (d p).st.fn = 0 ∧ (d p).un.fn = 0 ∧ (d p).noL.fn = 0 ∧
    (d p).noZ.fn = 0 ∧ (d p).fast.fn = 0
  st : RegularAt p (fun q => (d q).st.fn)
  un : RegularAt p (fun q => (d q).un.fn)
  noL : RegularAt p (fun q => (d q).noL.fn)
  noZ : RegularAt p (fun q => (d q).noZ.fn)
  fast : RegularAt p (fun q => (d q).fast.fn)

theorem Varies.offset (h : Varies p d) :
    RegularAt p (fun q => (d q).offset) := by
  have r₁ : RegularAt p (fun q (x : Space Y L T Z) => ((d q).un.fn x.2).1) :=
    (h.un.pre (g := fun x : Space Y L T Z => x.2) contDiff_snd).post contDiff_fst
  have r₂ : RegularAt p (fun q (x : Space Y L T Z) => (d q).noL.fn (x.1.1,x.2)) :=
    h.noL.pre (contDiff_fst.fst.prodMk contDiff_snd)
  have r₃ : RegularAt p (fun q (x : Space Y L T Z) => ((d q).st.fn x.1).1) :=
    (h.st.pre (g := fun x : Space Y L T Z => x.1) contDiff_fst).post contDiff_fst
  have r₄ : RegularAt p (fun q (x : Space Y L T Z) => (d q).noZ.fn (x.1,x.2.1)) :=
    h.noZ.pre (contDiff_fst.prodMk contDiff_snd.fst)
  exact (r₁.pair r₂).pair (r₃.pair r₄)

theorem Varies.ray (h : Varies p d) :
    RegularAt p (fun q => (d q).ray) := by
  have hr := h.fast.pair (RegularAt.const (f := @id Z) contDiff_id)
  exact (h.un.comp hr).pair hr

theorem Varies.offset_zero (h : Varies p d) (x : Space Y L T Z) :
    (d p).offset x = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.zero
  unfold Five.offset
  rw [h₁,h₂,h₃,h₄]
  rfl

variable [CompleteSpace Y] [CompleteSpace L] [CompleteSpace T] [CompleteSpace Z]
theorem Varies.straighten (h : Varies p d) :
    ∃ e : P → Space Y L T Z ≃ Space Y L T Z, e p = Equiv.refl _ ∧
      RegularAt p (fun q => ⇑(e q)) ∧ RegularAt p (fun q => ⇑(e q).symm) ∧
      ∀ q, ContDiff ℝ 2 (e q) ∧ ContDiff ℝ 2 (e q).symm ∧
      e q 0 = 0 ∧ ∀ x,
      ((e q x).1 = 0 ↔ x.1 = (d q).un.fn x.2) ∧
      ((e q x).2 = 0 ↔ x.2 = (d q).st.fn x.1) ∧
      ((e q x).1.2 = 0 ↔ x.1.2 = (d q).noL.fn (x.1.1,x.2)) ∧
      ((e q x).2.2 = 0 ↔ x.2.2 = (d q).noZ.fn (x.1,x.2.1)) ∧
      ((e q x).1 = 0 ∧ (e q x).2.1 = 0 ↔ ∃ z, x = (d q).ray z) := by
  choose e he he' using fun q => (d q).straighten_with_data
  choose k r hk kl hr rl eq using he
  have k₀ : k p = Equiv.refl _ := by
    apply Equiv.ext
    intro x
    rw [hk,h.offset_zero,sub_zero]; rfl
  have r₀ : r p = Equiv.refl _ := by
    apply Equiv.ext
    intro z
    rw [hr,h.offset_zero]
    change z - 0 = z
    exact sub_zero z
  have kc : RegularAt p (fun q => ⇑(k q)) := by
    have ke : (fun q => ⇑(k q)) = (fun q x => x - (d q).offset x) := funext fun q => funext (hk q)
    rw [ke]
    exact (RegularAt.const contDiff_id).sub h.offset
  have rc : RegularAt p (fun q => ⇑(r q)) := by
    have re : (fun q => ⇑(r q)) = (fun q z => z - ((d q).offset ((d q).ray z)).2.2) :=
      funext fun q => funext (hr q)
    rw [re]
    exact (RegularAt.const contDiff_id).sub ((h.offset.comp h.ray).post contDiff_snd.snd)
  let χ (q : P) (w : Z) := (k q ((d q).ray ((r q).symm w))).2.1
  have hc : RegularAt p χ :=
    (kc.comp (h.ray.comp (rc.inverse r₀ rl))).post contDiff_snd.fst
  have h₀ : χ p = 0 := by
    funext x
    unfold χ
    rw [k₀]
    exact congrFun h.zero.2.2.2.2 _
  have e' : e = fun q => (k q).trans (shear (Y := Y) (L := L) (χ q)) := funext eq
  have u : RegularAt p (fun q (x : Space Y L T Z) => χ q x.2.2) :=
    hc.pre contDiff_snd.snd
  have i : RegularAt p (fun _ (x : Space Y L T Z) => x.1) := RegularAt.const contDiff_fst
  have j : RegularAt p (fun _ (x : Space Y L T Z) => x.2.1) := RegularAt.const contDiff_snd.fst
  have m : RegularAt p (fun _ (x : Space Y L T Z) => x.2.2) := RegularAt.const contDiff_snd.snd
  refine ⟨e,?_,?_,?_,he'⟩
  · rw [e']
    change (k p).trans (shear (χ p)) = _
    rw [k₀,h₀]
    apply Equiv.ext
    intro x
    change (x.1,x.2.1 - 0,x.2.2) = x
    rw [sub_zero]
  · rw [e']
    exact (i.pair ((j.sub u).pair m)).comp kc
  · rw [e']
    exact (kc.inverse k₀ kl).comp (i.pair ((j.add u).pair m))

#print axioms Varies.straighten
end Five
end Closing.Saddle

