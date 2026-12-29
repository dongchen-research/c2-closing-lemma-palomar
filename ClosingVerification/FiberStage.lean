module

public import ClosingVerification.FiberSwitch
public import ClosingVerification.FiberBox

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Simultaneous exact chart equations and strict fiber trapping.
The minimum radius precedes the local parameter, rates and switch box.
The same shear supplies the chart identities and the estimates. -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global

theorem patched (s : Stage) (i : Fin 4) (p : Base) (hp : p ∈ (s.data.p i).K) :
    s.fibers p = (s.data.p i).φ p 1 := by
  have hf := patch_at s.data.p s.cuts s.data.disjoint i ((s.data.p i).inside hp)
  rw [((s.cuts i).cover _ hp).self_of_nhds] at hf
  exact hf

theorem assemble {R : ℝ} (hr : 0 < R) (s : Formulas)
    (hf : Fast s.rates) (A : Fin 4 → Set Model)
    (H : Base ≃ₘ[ℝ] Base) (hc : BaseSupport H)
    (C : Fin 4 → Collar) (S : Shear)
    (hd : ∀ i j, i ≠ j → Disjoint (C i).U (C j).U)
    (hi : ∀ i x, x ∈ A i → basePos (source i) x ∈ (C i).K)
    (hb : s.baseTable A H)
    (h : ∀ x ∈ A 2, S.g (basePos false x,1) (rawBlock false x) = Cutoff.finite s x)
    (hl : ∀ x ∈ (C 2).K, Lower R S x) :
    ∃ st : Stage, st.model = s ∧ st.A = A ∧ st.data.H = H ∧
      ∀ i x, x ∈ (C i).K → Preserves R (source i) (target i) (st.fibers x) := by
  let p := s.patches (C 0) (C 1) (C 3) (S.patch (C 2))
  have hU (i : Fin 4) : (p i).U = (C i).U := by fin_cases i <;> rfl
  have hK (i : Fin 4) : (p i).K = (C i).K := by fin_cases i <;> rfl
  have hdr : disjointRegions p := by
    intro i j hn
    rw [hU,hU]
    exact hd i j hn
  have hin : ∀ i x, x ∈ A i → basePos (source i) x ∈ (p i).K := by
    intro i x hx
    rw [hK]
    exact hi i x hx
  let st : Stage := ⟨s,A,H,hc,p,hdr,hin,hb,s.patch_equations A _ _ _ _
    (fun x hx => S.patch_eq _ _ x (h x hx))⟩
  refine ⟨st,rfl,rfl,rfl,?_⟩
  intro i x hx
  have hk : x ∈ (st.data.p i).K := (hK i).symm ▸ hx
  rw [patched st i x hk]
  fin_cases i
  · exact hf.mark hr s.r s.ξ s.ζ (C 0) x
  · exact hf.p hr (C 1) x
  · exact (hl _ hx).patch hr (C 2)
  · exact hf.q hr (C 3) x

theorem trapping_stage {B : Sample.Polar} {E : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B E)) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ s : Formulas, s.B = B → s.r ∈ Icc (0:ℝ) (1/2) →
      Fast s.rates → ∀ (A : Fin 4 → Set Model) (H : Base ≃ₘ[ℝ] Base), BaseSupport H →
      ∀ C : Fin 4 → Collar, ClockBound (C 2) M →
      (∀ i j, i ≠ j → Disjoint (C i).U (C j).U) →
      (∀ i x, x ∈ A i → basePos (source i) x ∈ (C i).K) →
      s.baseTable A H → IsCompact (A 2) →
      ∃ st : Stage, st.model = s ∧ st.A = A ∧ st.data.H = H ∧
        ∀ i x, x ∈ (C i).K → Preserves R (source i) (target i) (st.fibers x) := by
  obtain ⟨R₀,hR₀,he⟩ := escaping_sphere hg M
  refine ⟨R₀,hR₀,?_⟩
  intro R hR s hs hr hf A H hc C hu hd hi hb ha
  obtain ⟨S,he',hl⟩ := he R hR s hs hr (C 2) (A 2) ha (hi 2) hu
  exact assemble (zero_lt_one.trans_le (hR₀.trans hR)) s hf A H hc C S hd hi hb he' hl

#print axioms trapping_stage
end Closing.Local.Escape

