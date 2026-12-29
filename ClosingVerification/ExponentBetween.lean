module

public import ClosingVerification.ExponentRank

@[expose] public section
/-! The inverse return cones are nested along all positive returns to a set of
marked points.  We use the derivative of the same orbit in each chart. -/

noncomputable section
open Set
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular Nominal LinkRound Unfold
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K}

theorem between (u : Rows.Plan m) (p : Rect s) {A : Set M}
    (hA : A ⊆ (m.member p).regions.O) {x : M} (hx : x ∈ A)
    (hm : ∀ i : ℕ, (m.member p).stage.map^[i] x ∈ A →
      actual (m.member p).stage.map.homeo (m.member p).regions.O
        ((m.member p).stage.map^[i] x) ∈ taggedSet u p) :
    ∃ z : Ends, readAt u z = x ∧
      (∀ n : ℕ, (m.member p).stage.map^[n] x ∈ A →
        (m.member p).stage.map^[n] (readAt u z) ∈ readAt u '' unitEnds) ∧
      (∀ n : ℕ, (m.member p).stage.map^[n] x ∈ A →
        Function.Surjective (derivAt u p n z)) ∧
      (∀ n : ℕ, (m.member p).stage.map^[n] x ∈ A →
        ∀ v, Minus (derivAt u p n z v) →
          Minus v ∧ 2^n * ‖derivAt u p n z v‖ ≤ ‖v‖) ∧
      (∀ i : ℕ, (m.member p).stage.map^[i] x ∈ A →
        ∀ j : ℕ, (m.member p).stage.map^[j] x ∈ A → i ≤ j →
          ∀ v, Minus (derivAt u p j z v) → Minus (derivAt u p i z v)) := by
  let g := (m.member p).stage.map
  let O := (m.member p).regions.O
  have H := coord_data u p
  have marks : ∀ i : ℕ, g^[i] x ∈ A → g^[i] x ∈ readAt u '' unitEnds := by
    intro i hi
    obtain ⟨v,hv⟩ := hm i hi
    exact hv.2.1
  obtain ⟨z,hz,he⟩ := marks 0 hx
  change readAt u z = x at he
  have hop {i n : ℕ} (hi : g^[i] x ∈ A) {w y : Ends}
      (hw : w ∈ unitEnds) (hwi : g^[i] x = readAt u w)
      (hy : y ∈ unitEnds) (hwy : g^[n] (readAt u w) = readAt u y)
      (hn : readAt u y ∈ A) (v : Ends) (hv : Minus (derivAt u p n w v)) :
      Minus v ∧ 2^n * ‖derivAt u p n w v‖ ≤ ‖v‖ := by
    have ha : actual g.homeo O (readAt u w) ∈ taggedSet u p := by
      rw [← hwi]
      exact hm i hi
    obtain ⟨v₀,h₀⟩ := ha
    have htag : (actual g.homeo O (readAt u w)).2 (n : ℤ) = true := by
      rw [actual_label, position_forward]
      rw [hwy]
      exact hA hn
    have hR : Expand Minus n
        (reverseAt u p n (decode m.r (s^4) u.t (g^[n] (readAt u w)))) :=
      (h₀.2.2.2.1 n htag).2.2.1
    rw [hwy, H.decode y hy] at hR
    have h := hR (derivAt u p n w v) hv
    rw [H.left hw hy hwy v] at h
    exact h
  refine ⟨z,he,?_,?_,?_,?_⟩
  · rw [he]
    exact marks
  · intro n hn v
    obtain ⟨w,hw,hw'⟩ := marks n hn
    have h : g^[n] (readAt u z) = readAt u w := by rw [he,hw']
    exact ⟨_, H.right hz hw h v⟩
  · intro n hn v hv
    obtain ⟨w,hw,hw'⟩ := marks n hn
    exact hop (i := 0) (n := n) hx hz he.symm hw (by rw [he,hw'])
      (by rw [hw']; exact hn) v hv
  · intro i hi j hj hij v hv
    obtain ⟨a,ha,ha'⟩ := marks i hi
    obtain ⟨b,hb,hb'⟩ := marks j hj
    have h₁ : g^[i] (readAt u z) = readAt u a := by rw [he,ha']
    have h₂ : g^[j-i] (readAt u a) = readAt u b := by
      rw [ha',← Function.iterate_add_apply,Nat.sub_add_cancel hij,hb']
    have heq := coord_fderiv_add (r := m.r) (g := g)
      (pow_pos m.scale.pos 4).ne' u.tpos.ne' h₁ h₂
    rw [Nat.add_sub_of_le hij] at heq
    have h3 : derivAt u p j z v = derivAt u p (j-i) a (derivAt u p i z v) :=
      congrArg (fun T : Ends →L[ℝ] Ends => T v) heq
    rw [h3] at hv
    exact (hop hi ha ha'.symm hb h₂ (by rw [hb']; exact hj) _ hv).1

#print axioms between
end Closing.Fold.Exponent
