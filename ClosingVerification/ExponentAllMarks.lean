module

public import ClosingVerification.ExponentLink
public import ClosingVerification.ExponentIsolation

@[expose] public section
/-! A visit to O in a complete nominal block must occur at a declared mark. -/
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
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

private theorem decomposition {a i n : ℕ} (ha : a ≤ i) (hi : i ≤ a + span (n+1)) :
    (∃ j < 4, a+j*returnTime n ≤ i ∧ i ≤ a+j*returnTime n + span n) ∨
    (∃ j < 3, a+j*returnTime n+span n < i ∧ i < a+(j+1)*returnTime n) := by
  rw [span] at hi
  unfold returnTime
  by_cases h₀ : i ≤ a + span n
  · exact .inl ⟨0,by decide,by omega,by omega⟩
  by_cases h₁ : i < a + (span n + gap n)
  · exact .inr ⟨0,by decide,by omega,by omega⟩
  by_cases h₂ : i ≤ a + (span n + gap n) + span n
  · exact .inl ⟨1,by decide,by omega,by omega⟩
  by_cases h₃ : i < a + 2 * (span n + gap n)
  · exact .inr ⟨1,by decide,by omega,by omega⟩
  by_cases h₄ : i ≤ a + 2 * (span n + gap n) + span n
  · exact .inl ⟨2,by decide,by omega,by omega⟩
  by_cases h₅ : i < a + 3 * (span n + gap n)
  · exact .inr ⟨2,by decide,by omega,by omega⟩
  exact .inl ⟨3,by decide,by omega,by omega⟩

include hb in
private theorem all_marks_aux (x : Global.M) (i : ℕ)
    (ho : (m.member p).stage.map^[i] x ∈ (m.member p).regions.O)
    (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j)
    (a : ℕ) (ha : (m.member p).stage.map^[a] x = encode m.r (s^4) u.t (point u hp n j z))
    (hl : a ≤ i) (hi : i ≤ a + span n) : i ∈ marks a n := by
  induction n generalizing a j z with
  | zero =>
    rw [span] at hi
    exact Finset.mem_singleton.mpr (by omega)
  | succ n ih =>
    let c := (u.system hp).level.child n j z
    let b := fun k : Fin 4 => a + k.val * returnTime n
    have hg (k : Fin 3) := (u.system hp).glue hb n j k (c k.castSucc) (c k.succ)
      (((u.system hp).level.solves n j z).joined k)
    have hc (k : Fin 4) : (m.member p).stage.map^[b k] x =
        encode m.r (s^4) u.t (point u hp n k (c k)) := by
      induction k using Fin.induction with
      | zero => simp only [b,Fin.val_zero,zero_mul,add_zero]; exact ha
      | succ k hk =>
        have he : b k.succ = gap n + (span n + b k.castSucc) := by
          simp only [b, Fin.val_succ,Fin.val_castSucc,Nat.succ_mul,returnTime]
          omega
        rw [he, Function.iterate_add_apply,Function.iterate_add_apply,hk,
          link_orbit u hp hb n _ (c k.castSucc)]
        exact (m.member p).stage.follow (m.passage_path p (hg k))
    rcases decomposition hl hi with ⟨k,hk,h₁,h₂⟩ | ⟨k,hk,h₁,h₂⟩
    · exact mem_marks_succ.mpr ⟨k,hk,ih _ (c ⟨k,hk⟩) _ (hc ⟨k,hk⟩) h₁ h₂⟩
    · let t : Fin 3 := ⟨k,hk⟩
      have he : b t.castSucc + span n < i := h₁
      have he' : i < b t.castSucc + span n + gap n := by
        rw [Nat.succ_mul,returnTime] at h₂
        simp only [b,t,Fin.val_castSucc,returnTime]
        omega
      have hcut : i = (i-(b t.castSucc+span n)) + (span n + b t.castSucc) := by omega
      rw [hcut,Function.iterate_add_apply,Function.iterate_add_apply,hc,
        link_orbit u hp hb n _ (c t.castSucc)] at ho
      exact (passage_isolation (hg t) (i := i - (b t.castSucc+span n))
        (by omega) (by omega) ho).elim

include hb in
theorem all_marks (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j)
    (i : ℕ) (hi : i ≤ span n)
    (ho : (m.member p).stage.map^[i] (encode m.r (s^4) u.t (point u hp n j z)) ∈
      (m.member p).regions.O) : i ∈ marks 0 n :=
  all_marks_aux u hp hb _ i ho n j z 0 rfl (Nat.zero_le _) (by simpa)

#print axioms all_marks
end Closing.Fold.Exponent

