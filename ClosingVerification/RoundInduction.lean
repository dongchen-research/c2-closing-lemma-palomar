module

public import ClosingVerification.ActualValues
public import ClosingVerification.StripMark

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! One step suffices even at the first failed depth. No link, switch
or derivative control on a subsequent level is assumed. -/
noncomputable section
namespace Closing.Fold
open Filter Topology Set Filtration Carry StripOrbit Global Local Mixed StripPeriodic
set_option maxHeartbeats 1550000
variable {Δ b R s σ l δ t A : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Family d b R s σ l δ K} {p : Rect s}
    {C : Frame (nominal a p)} {z : ClockSeed a p} {P Q : Global.Diff → ℝ}

section Abstract
variable {X : Type} {g : X → X} {D : Regions X} {root : X} {vs : List Visit}
    {u : Filtration.Readings X} {p' q' : ℝ} {seed : Switch.Seed} {F : ℝ → ℝ}

def Aligned (g : X → X) (D : Regions X) (root : X) (u : Filtration.Readings X)
    (s p q : ℝ) (i : ℕ) (f : ℝ → ℝ) : Prop :=
  0 < i → ∀ x v, Retained g D i root x v → ∀ y b,
    Gap g D i (g^[duration v] x) y → Retained g D i root y b →
    let w := leave u q (i+1) (g^[duration v] x)
    w ∈ Tuning.intervals (s^4) → |enter g u p (i+1) y - f w| ≤ s^4/1024

def Tested (d : Switch.Data Δ) (s A : ℝ) (seed : Switch.Seed) (i : ℕ)
    (f h : ℝ → ℝ) : Prop :=
  let x := Switch.atLevel s seed i 0
  let w := Window.centerD (displacement (s^4) f)
  let w' := displacement (s^4) h
  Nonempty (StripStep.Readings d.τ A s x w) ∧
  Nonempty (StripStep.Comparison d.response A s x w (Window.weightedD (Window.centerD w'))) ∧
  StripStep.EndData Δ w'

def RoundRule (d : Switch.Data Δ) (s A : ℝ) (seed : Switch.Seed)
    (g : X → X) (D : Regions X) (root : X) (vs : List Visit) (u : Filtration.Readings X)
    (p q : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ ok : ℕ → (ℝ → ℝ) → Prop, ok 0 F ∧
    ∀ i f, ok i f → Switch.magnitude s i seed ≤ 1 → 0 < (layer vs i).length →
      Window.SmallLinks (1/10000) (displacement (s^4) f) →
      Aligned g D root u s p q i f ∧ ∃ h, ok (i+1) h ∧ Tested d s A seed i f h

theorem RoundRule.iterate (r : RoundRule d s A seed g D root vs u p' q' F)
    (h₀ : ∀ y b, Retained g D 0 root y b → u.v y / q' ∈ Tuning.intervals (s^4) →
      |u.t (g y) - p'*(1-F (u.v y/q'))| ≤ p'*s^4/1024)
    (he : ∀ i, Switch.magnitude s i seed ≤ 1 → ∀ x v, Retained g D i root x v →
      StripOrbit.Estimates d g u t (s^4) p' q' (i+1) x v) :
    ∃ L, L 0 = F ∧ LinkBounds d t A s seed g D root vs u p' q' L := by
  classical
  obtain ⟨ok,hstart,hstep⟩ := r
  have hex (i : ℕ) (f : ℝ → ℝ) : ∃ h : ℝ → ℝ, ok i f → Switch.magnitude s i seed ≤ 1 →
      0 < (layer vs i).length → Window.SmallLinks (1/10000) (displacement (s^4) f) →
        ok (i+1) h ∧ Tested d s A seed i f h := by
    by_cases c : ok i f ∧ Switch.magnitude s i seed ≤ 1 ∧ 0 < (layer vs i).length ∧
        Window.SmallLinks (1/10000) (displacement (s^4) f)
    · obtain ⟨h,hh⟩ := (hstep i f c.1 c.2.1 c.2.2.1 c.2.2.2).2
      exact ⟨h,fun _ _ _ _ => hh⟩
    · exact ⟨f,fun w x y z => (c ⟨w,x,y,z⟩).elim⟩
  choose next hn using hex
  let L : ℕ → ℝ → ℝ := Nat.rec F next
  let w := fun i => displacement (s^4) (L i)
  have hOK (i : ℕ) (hi : StripStep.Ready s (1/10000) seed vs w i) : ok i (L i) := by
    induction i with
    | zero => exact hstart
    | succ i ih =>
      have hlen : 0 < (layer vs i).length :=
        hi.2.1.trans_le (by rw [layer]; exact List.length_filter_le _ _)
      have hprev : StripStep.Ready s (1/10000) seed vs w i :=
        ⟨fun j hj => hi.1 j (Nat.le_succ_of_le hj),hlen,fun j hj => hi.2.2 j (Nat.le_succ_of_le hj)⟩
      exact (hn i (L i) (ih hprev) (hprev.1 i le_rfl) hlen (hprev.2.2 i le_rfl)).1
  refine ⟨L,rfl,h₀,?_⟩
  intro i hi
  have ho := hOK i hi
  have hm := hi.1 i le_rfl
  have hs := hi.2.2 i le_rfl
  exact ⟨(hstep i (L i) ho hm hi.2.1 hs).1,he i hm,(hn i (L i) ho hm hi.2.1 hs).2⟩
end Abstract

def Rounds (a : Family d b R s σ l δ K) (p : Rect s) (C : Frame (nominal a p))
    (z : ClockSeed a p) (P Q : Global.Diff → ℝ) (A : ℝ) : Prop :=
  ∀ (u : StripMark.Solution a p C), StripMark.Covers a p C u →
  ∀ c : Verified a p C, ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
    ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    RoundRule d s A (c.recentered.seed (s^4) z.β z.θ z.ratio g)
      (g : M → M) (a.member p).regions root vs (readings C g) (P g) (Q g) (u.initial P Q g)

theorem bounds_of_rounds (hs : s ≤ 1/32) (v : Values a p C z P Q t)
    (h : Rounds a p C z P Q A) (c : Verified a p C) : ClockBounds a p t A c := by
  obtain ⟨u,hu⟩ := StripMark.solve a p C v.hp v.hq
  apply clock_bounds_of_links a hs z P Q (u.initial P Q) v.np v.nq v.cp v.cq
    (fun y _ => u.initial_nominal P Q v.np v.nq y)
    (fun y _ => u.initial_continuous P Q v.np v.cp v.cq y)
  filter_upwards [h u hu c,v.estimates c,hu.initial P Q v.np v.nq v.cp v.cq] with g hg he hi root hx vs ho
  exact ⟨readings C g,(hg root hx vs ho).iterate (hi root hx vs ho) (he root hx vs ho)⟩

#print axioms RoundRule.iterate
#print axioms bounds_of_rounds
end Closing.Fold
