module

public import ClosingVerification.GlobalPassage
public import ClosingVerification.FiberInterior

@[expose] public section
/-! In the nominal itinerary a mark is the only source from O between two
successive visits. This is a consequence of the labels of the two strips. -/
noncomputable section
namespace Closing.Fold.Exponent
open Local Local.Escape Global Filtration Set
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}

private theorem in_strip (m : Family d b R s σ l δ K) (p : Rect s)
    {q : Bool} {x : Model} (hx : Stay R q x) :
    (m.member p).regions.side (chart q x) = q := by
  exact Labels.band_eq ((m.member p).labels.inside q (cyl_spec.mpr hx.bounded.1))

private theorem sequence_strip (m : Family d b R s σ l δ K) (p : Rect s)
    (q : Bool) (n : ℕ) (x : Model)
    (hi : Entry R q x) (ho : Exit R q ((loop m.r q)^[n] x))
    (j : ℕ) (hj : j ≤ n) :
    (m.member p).regions.side ((m.member p).stage.map^[j] (chart q x)) = q := by
  induction n generalizing x j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact in_strip m p ⟨hi,ho⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ho
    obtain ⟨hy,_,_⟩ := m.sequence p q n _ (hi.next m.small m.fast) ho
    have hx : Stay R q x := ⟨hi,hy.2.prev m.small m.fast⟩
    cases j with
    | zero => exact in_strip m p hx
    | succ j =>
      have ha : Walk (m.member p).stage 1 (chart q x) (chart q (loop m.r q x)) := by
        cases q
        · exact m.one p 1 hx hy
        · exact m.one p 3 hx hy
      have hf : (m.member p).stage.map (chart q x) = chart q (loop m.r q x) := ha.lands
      rw [Function.iterate_succ_apply,hf]
      exact ih _ hy.1 ho j (by omega)

theorem passage_isolation {n i : ℕ} {x y : Model}
    (hp : m.Passage p n x y) (hi : 0 < i) (hj : i < Unfold.gap n) :
    (m.member p).stage.map^[i] (chart true x) ∉ (m.member p).regions.O := by
  intro hc
  obtain ⟨hx,hu,hv,hw,hy,he⟩ := hp
  obtain ⟨u,v,hP⟩ := m.sequence p false (n+1) _ hu hv
  rw [← he] at hy
  obtain ⟨w,_,_⟩ := m.sequence p true (n+1) _ hw hy
  have hm := m.one p 0 hx u
  have hs := m.one p 2 v w
  unfold Unfold.gap at hj
  by_cases hb : i ≤ n+2
  · have ht := (m.member p).marked _ hc
    have hf := sequence_strip m p false (n+1) _ hu hv (i-1) (by omega)
    have hz := hm.lands
    change (m.member p).stage.map^[1] (chart true x) =
       chart false ((m.f p).step 0 x) at hz
    rw [←hz,←Function.iterate_add_apply,Nat.sub_add_cancel hi,ht] at hf
    contradiction
  · have ht : (m.member p).regions.side
        ((m.member p).stage.map ((m.member p).stage.map^[i] (chart true x))) = false :=
      interior_subset (((m.member p).strict _).2.2.2.2 (subset_closure hc))
    have hf := sequence_strip m p true (n+1) _ hw hy (i+1-(1+(n+1)+1)) (by omega)
    have hz := ((hm.append hP).append hs).lands
    change (m.member p).stage.map^[1+(n+1)+1] (chart true x) =
       chart true ((m.f p).step 2 _) at hz
    rw [←hz,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : 1+(n+1)+1 ≤ i+1),
        Function.iterate_succ_apply',ht] at hf
    contradiction

#print axioms passage_isolation
end Closing.Fold.Exponent

