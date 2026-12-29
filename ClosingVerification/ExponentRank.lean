module

public import ClosingVerification.ExponentUniform
public import ClosingVerification.ExponentAmbient
public import ClosingVerification.ExponentIndex
public import ClosingVerification.ExponentWindowRun

@[expose] public section
/-! Compute both expansion ranks in the ambient tangent norm on the
product of spheres, using all integer times. -/
noncomputable section
open Set Topology Filter
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular Nominal LinkRound Unfold
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

open MeasureTheory
open scoped Closing.Mane

theorem index_ambient {r : Rates} {ρ t : ℝ} {g : Global.Diff} {z : Ends}
    {U : Set Ends} {P : ℕ → Prop} {d : ℕ}
    (hρ : ρ ≠ 0) (ht : t ≠ 0) (hU : IsCompact U) (hP : Nonlacunary P)
    (hk : ∀ n, P n → g^[n] (encode r ρ t z) ∈ encode r ρ t '' U)
    (h : Index P (fun n => fderiv ℝ (coord r ρ t g n) z) d) :
    ExpansionRank (ambient r ρ t g z) d := by
  obtain ⟨D,hD,hb⟩ := ambient_compare (r := r) hρ ht hU
  obtain ⟨C,hC,ha⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) g
  obtain ⟨⟨W,⟨q,hq,hw⟩,hr⟩,hs⟩ := h
  refine ⟨⟨W,?_,hr⟩,?_⟩
  · apply to_all_times (zero_le_one.trans hC) hD.le hq (fun _ _ => norm_nonneg _)
      (fun v n => (ha z v n).2) hP
    filter_upwards [hw] with n hn hp v hv
    exact (hn hp v hv).trans (hb g z v n (hk n hp)).1
  · intro V hv
    exact hs V (to_returns hD hv (L := fun n => fderiv ℝ (coord r ρ t g n) z)
      (P := P) (fun n hn v => (hb g z v n (hk n hn)).2))

theorem marked_signature {x : M}
    (ha : actual (m.member p).stage.map.homeo (m.member p).regions.O x ∈ taggedSet u p)
    (hF : Nonlacunary (fun n => (m.member p).stage.map^[n] x ∈ (m.member p).regions.O))
    (hR : Nonlacunary (fun n => (m.member p).stage.map.homeo.symm^[n] x ∈
      (m.member p).regions.O)) :
    ∃ z : Ends, readAt u z = x ∧
      ExpansionRank (ambient m.r (s^4) u.t (m.member p).stage.map z) 14 ∧
      ExpansionRank (ambient m.r (s^4) u.t (reverseDiff (m.member p).stage.map) z) 13 ∧
      ∃ v : Ends, v ≠ 0 ∧ ∀ w, AmbientZero m.r (s^4) u.t (m.member p).stage.map z w ↔
        w ≠ 0 ∧ ∃ a : ℝ, w = a • v := by
  let g := (m.member p).stage.map
  let T := actual g.homeo (m.member p).regions.O x
  have h1 : Nonlacunary (fun n : ℕ => T.2 n = true) := by
    simp only [T,actual_label,position_forward]; exact hF
  have h2 : Nonlacunary (fun n : ℕ => T.2 (-(n : ℤ)) = true) := by
    simp only [T,actual_label,position_backward]; exact hR
  obtain ⟨v,hc⟩ := ha
  have hr := (pow_pos m.scale.pos 4).ne'
  have ht := u.tpos.ne'
  obtain ⟨hu,hs⟩ := hc.index ⟨h1.frequent,h2.frequent⟩ (coord_data u p)
  obtain ⟨hv,hv'⟩ := Central.ambient_unique (g := g) hc hr ht compact_unit h1 h2
  let z := decode m.r (s^4) u.t x
  have hz : readAt u z = x := by
    obtain ⟨y,_,hy⟩ := hc.2.1
    change readAt u y = x at hy
    unfold z
    rw [←hy]
    exact congrArg (readAt u) (decode_encode hr ht y)
  refine ⟨z,hz,?_,?_,v,fun h => hv (by rw [h]; rfl),hv'⟩
  · apply index_ambient (z := z) hr ht compact_unit h1 _ hu
    intro n hn
    rw [show encode m.r (s^4) u.t z = x from hz]
    exact (hc.2.2.2.1 n hn).1
  · apply index_ambient (z := z) hr ht compact_unit h2 _ hs
    intro n hn
    rw [show encode m.r (s^4) u.t z = x from hz]
    exact (hc.2.2.2.2 n hn).1

#print axioms marked_signature
end Closing.Fold.Exponent
