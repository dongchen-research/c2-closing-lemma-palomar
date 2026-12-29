module

public import ClosingVerification.GeometryTheorem
public import Mathlib.Tactic.FunProp

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform switch test for the compact set of residual variables.
At h=1 and unit z the first two readings are consecutive digits.
The small parameter used below is uniform over the whole compact box. -/
noncomputable section
open Filter Set Topology
namespace Closing.Filtration
open Concrete Homogeneous

open DigitsReal (digit)
def tin (p : V) : ℝ := p.1 - (digit 1*p.2.2 0 + digit 2*p.2.2 1)
def vout (p : V) : ℝ := digit 1*p.1 + (digit 2-digit 1)*p.2.2 0 + (1-digit 1)*p.2.2 1

variable {Δ τ ρ : ℝ} {G : V → Out} {K : Set V}

theorem unit_readings (hg : Geometric Δ τ ρ G) (p : V) (hp : G p = 0)
    (hy : p.1 = 1) (hz : ‖p.2.1‖ = 1) : 1/10 ≤ tin p ∧ 1/10 ≤ vout p := by
  rcases p with ⟨y,z,w⟩
  change y = 1 at hy
  subst y
  obtain ⟨i,a,_,rfl⟩ := (hg.exact_fiber z hz w).mp hp
  have obs := hg.values z i a
  unfold tin vout
  dsimp only
  rw [mul_one,obs.1,obs.2]
  rcases i with ⟨d,e⟩
  fin_cases d <;> norm_num [Fin.succ, Fin.castSucc] <;> (try constructor) <;> linarith [DigitsReal.digit_one,DigitsReal.digit_two]

/-- The quadratic comparison is deliberately weakened, with strict
slack at the zero set. The second implication concerns two zero lengths. -/
def Pass (δ y z t v : ℝ) :=
  y^2 < 2*z^2+1/16 ∧ z^2 < 2*y^2+1/16 ∧
    (|y-1| ≤ δ → |z-1| ≤ δ → 3/32 < t ∧ 3/32 < v)

def Tolerance (G : V → Out) (K : Set V) (δ : ℝ) :=
  0 < δ ∧ δ ≤ 1/64 ∧ ∀ p ∈ K, ‖G p‖ ≤ δ →
    Pass δ p.1 ‖p.2.1‖ (tin p) (vout p)

theorem switch_tolerance (hg : Geometric Δ τ ρ G) (hc : Continuous G)
    (hk : IsCompact K) : ∃ δ, Tolerance G K δ := by
  let A := {q : ℝ × V |
    q.1 < ‖G q.2‖ ∨
    ((q.2.1^2 < 2*‖q.2.2.1‖^2+1/16 ∧ ‖q.2.2.1‖^2 < 2*q.2.1^2+1/16) ∧
    (q.1 < |q.2.1-1| ∨ q.1 < |‖q.2.2.1‖-1| ∨
      (3/32 < tin q.2 ∧ 3/32 < vout q.2)))}
  have ha : IsOpen A := by
    have ht : Continuous tin := by unfold tin; fun_prop
    have hv : Continuous vout := by unfold vout; fun_prop
    unfold A
    simp only [ofPred_or,ofPred_and]
    repeat' first | apply IsOpen.union | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop
  have hi : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨a,p⟩ ⟨ha',_⟩
    change a = 0 at ha'
    subst a
    by_cases hp : G p = 0
    · right
      obtain ⟨C,_,hb⟩ := hg.bounds
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hb p hp).1.2
      refine ⟨⟨?_,?_⟩,?_⟩
      · dsimp only; nlinarith [sq_nonneg p.1]
      · dsimp only; nlinarith [sq_nonneg p.1]
      · dsimp only
        by_cases hy : p.1 = 1
        · by_cases hz : ‖p.2.1‖ = 1
          · obtain ⟨ht,hv⟩ := unit_readings hg p hp hy hz
            exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
          exact Or.inr (Or.inl (abs_pos.mpr (sub_ne_zero.mpr hz)))
        exact Or.inl (abs_pos.mpr (sub_ne_zero.mpr hy))
    exact Or.inl (norm_pos_iff.mpr hp)
  obtain ⟨u,v,hu,_,hz,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hk ha hi
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, (δ ∈ u ∧ δ < 1/64) ∧ 0 < δ := by
    have hh : ∀ᶠ δ : ℝ in 𝓝 0, δ ∈ u ∧ δ < 1/64 :=
      (hu.eventually_mem (hz (mem_singleton _))).and (gt_mem_nhds (by norm_num))
    exact (hh.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin)
  obtain ⟨δ,⟨hu',hd⟩,hpos⟩ := hnear.exists
  refine ⟨δ,hpos,hd.le,?_⟩
  intro p hp hr
  have h := huv (show (δ,p) ∈ u ×ˢ v from ⟨hu',hv hp⟩)
  rcases h with (h|⟨⟨hl,hv'⟩,h⟩)
  · exact False.elim (not_lt.mpr hr h)
  refine ⟨hl,hv',fun h₁ h₂ => ?_⟩
  exact (h.resolve_left (not_lt.mpr h₁)).resolve_left (not_lt.mpr h₂)

#print axioms unit_readings
#print axioms switch_tolerance
end Closing.Filtration

