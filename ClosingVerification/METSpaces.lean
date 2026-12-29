module

public import ClosingVerification.METIntrinsic

@[expose] public section
/-! Intrinsic description of a Lyapunov space. A nonzero vector lies in
E(a) precisely when its forward and backward rates are a and -a.
The dimension is the multiplicity of a in the list of exponents. -/
noncomputable section
open Filter Function Topology
namespace Closing.MET
set_option maxHeartbeats 1200000
variable {d : ℕ} {U : Type} [AddCommGroup U] [Module ℝ U]

def level (b : Module.Basis (Fin d) ℝ U) (χ : Fin d → ℝ) (a : ℝ) :=
  Submodule.span ℝ (Set.range fun i : {j // χ j = a} => b i.val)

theorem level_dim (b : Module.Basis (Fin d) ℝ U) (χ : Fin d → ℝ) (a : ℝ) :
    Module.finrank ℝ (level b χ a) = (Finset.univ.filter fun j => χ j = a).card := by
  have h := b.linearIndependent.comp (fun i : {j // χ j = a} => i.val) Subtype.val_injective
  change LinearIndependent ℝ (fun i : {j // χ j = a} => b i.val) at h
  unfold level
  rw [finrank_span_eq_card h,Fintype.card_subtype]

theorem level_mem (b : Module.Basis (Fin d) ℝ U) (χ : Fin d → ℝ) (a : ℝ) (v : U) :
    v ∈ level b χ a ↔ ∀ i, b.repr v i ≠ 0 → χ i = a := by
  constructor
  · intro hv i hi
    by_contra hn
    have h : level b χ a ≤ LinearMap.ker (b.coord i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hji : j.val ≠ i := by
        intro hij
        exact hn (hij ▸ j.property)
      apply LinearMap.mem_ker.mpr
      change b.repr (b j.val) i = 0
      rw [b.repr_self,Finsupp.single_apply,ite_eq_right hji.symm]
    exact hi ((LinearMap.mem_ker.mp (h hv)))
  · intro hv
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : b.repr v i = 0
    · rw [hi,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hv i hi⟩,rfl⟩)

theorem level_limits (b : Module.Basis (Fin d) ℝ U) (χ : Fin d → ℝ) (a : ℝ) (v : U)
    {u w : ℕ → ℝ} (hf : Rate χ (b.repr v) u)
    (hr : Rate (fun i => -χ i) (b.repr v) w) :
    v ∈ level b χ a ↔
      Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 (-a)) := by
  obtain ⟨_,i,hi,hmax,hf⟩ := hf
  obtain ⟨_,j,hj,hmin,hr⟩ := hr
  rw [level_mem]
  constructor
  · intro h
    rw [h i hi] at hf
    simp only [h j hj] at hr
    exact ⟨hf,hr⟩
  · rintro ⟨hu,hw⟩ k hk
    have ei := tendsto_nhds_unique hf hu
    have ej := tendsto_nhds_unique hr hw
    exact le_antisymm ((hmax k hk).trans_eq ei) (neg_le_neg_iff.mp ((hmin k hk).trans_eq ej))

#print axioms level_limits
end Closing.MET

namespace Closing.Fold.Exponent
open Global MET
set_option maxHeartbeats 1800000

def LyapunovSpaces (g : Global.Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  ∃ E : ℝ → Submodule ℝ (tangent x), Module.finrank ℝ (E 0) = 1 ∧
    ∀ a : ℝ, Module.finrank ℝ (E a) = (Finset.univ.filter fun i => χ i = a).card ∧
      ∀ v : tangent x, v ≠ 0 → (v ∈ E a ↔
        Tendsto (fun n : ℕ => Real.log ‖fderiv ℝ (radial (g^[n])) (embed x) (v : A)‖ / n)
          atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => Real.log ‖fderiv ℝ (radial (g.homeo.symm^[n])) (embed x) (v : A)‖ / n)
          atTop (𝓝 (-a)))

theorem LyapunovSpectrum.spaces {g : Global.Diff} {x : M} {χ : Fin 28 → ℝ}
    (h : LyapunovSpectrum g x χ) (hc : SpectrumCounts χ) : LyapunovSpaces g x χ := by
  obtain ⟨b,hb⟩ := h
  refine ⟨level b χ,(level_dim b χ 0).trans hc.2.1,fun a => ⟨level_dim b χ a,?_⟩⟩
  intro v hv
  exact level_limits b χ a v (hb v hv).1 (hb v hv).2

#print axioms LyapunovSpectrum.spaces
end Closing.Fold.Exponent
