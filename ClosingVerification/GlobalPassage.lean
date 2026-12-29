module

public import ClosingVerification.GlobalEndpoints

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A solved local passage gives a path for the same global map,
with its full elapsed time, including the mark and switch. -/
noncomputable section
namespace Closing.Fold
open Local Global

structure Walk (t : Stage) (n : ℕ) (x y : Global.M) : Prop where
  lands : t.map^[n] x = y
  steps : ∀ j < n, t.arrow (t.map^[j] x) (t.map^[j+1] x)

namespace Walk
variable {t : Stage} {x y z : Global.M} {n m : ℕ}

theorem single (h : t.arrow x y) : Walk t 1 x y := by
  have he : t.map x = y := by
    obtain ⟨i,p,hp,rfl,rfl⟩ := h
    exact t.chart_eq i p hp
  refine ⟨he,?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  change t.arrow x (t.map x)
  rw [he]
  exact h

theorem append (h : Walk t n x y) (k : Walk t m y z) : Walk t (n+m) x z := by
  have he (i : ℕ) : t.map^[n+i] x = t.map^[i] y := by
    rw [Nat.add_comm n i,Function.iterate_add_apply,h.lands]
  refine ⟨(he m).trans k.lands,?_⟩
  intro j hj
  by_cases h₀ : j < n
  · exact h.steps j h₀
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₀)
  rw [he,Nat.add_assoc,he]
  exact k.steps i (by omega)

theorem path (h : Walk t (Unfold.gap n) x y) : t.path n x y :=
  ⟨fun i => t.map^[i] x,rfl,h.lands,h.steps⟩
end Walk

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K) (p : Rect s)

namespace Family

abbrev f := model d a.r a.scale p

theorem one (i : Fin 4) {x : Model} (hx : Stay R (source i) x)
    (hy : Stay R (target i) ((a.f p).step i x)) :
    Walk (a.member p).stage 1 (chart (source i) x) (chart (target i) ((a.f p).step i x)) :=
  Walk.single (a.arrow p i x hx.bounded (row_core (a.f p) i hx.1 hy))

theorem sequence (q : Bool) (n : ℕ) (x : Model)
    (hi : Entry R q x) (ho : Exit R q ((loop a.r q)^[n] x)) :
    Stay R q x ∧ Stay R q ((loop a.r q)^[n] x) ∧
    Walk (a.member p).stage n (chart q x) (chart q ((loop a.r q)^[n] x)) := by
  induction n generalizing x with
  | zero => exact ⟨⟨hi,ho⟩,⟨hi,ho⟩,rfl,fun _ h => by omega⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ho ⊢
    obtain ⟨hy,hz,hw⟩ := ih _ (hi.next a.small a.fast) ho
    have hx : Stay R q x := ⟨hi,hy.2.prev a.small a.fast⟩
    have ha : Walk (a.member p).stage 1 (chart q x) (chart q (loop a.r q x)) := by
      cases q
      · exact a.one p 1 hx hy
      · exact a.one p 3 hx hy
    exact ⟨hx,hz,by simpa only [Nat.add_comm 1 n] using ha.append hw⟩

/-- n indexes a gap. Both saddle stays have length n+1. -/
def Passage (n : ℕ) (x y : Model) : Prop :=
  let u := (a.f p).step 0 x
  let v := (loop a.r false)^[n+1] u
  let w := (a.f p).step 2 v
  Stay R true x ∧ Entry R false u ∧ Exit R false v ∧ Entry R true w ∧ Exit R true y ∧
    (loop a.r true)^[n+1] w = y

theorem passage_path {n : ℕ} {x y : Model} (h : a.Passage p n x y) :
    (a.member p).stage.path n (chart true x) (chart true y) := by
  obtain ⟨hx,hu,hv,hw,hy,he⟩ := h
  obtain ⟨u,v,hP⟩ := a.sequence p false (n+1) _ hu hv
  rw [← he] at hy ⊢
  obtain ⟨w,_,hQ⟩ := a.sequence p true (n+1) _ hw hy
  have hm := a.one p 0 hx u
  have hs := a.one p 2 v w
  have h' := ((hm.append hP).append hs).append hQ
  rw [show 1 + (n+1) + 1 + (n+1) = Unfold.gap n by unfold Unfold.gap; omega] at h'
  exact h'.path
end Family
#print axioms Family.passage_path
end Closing.Fold
