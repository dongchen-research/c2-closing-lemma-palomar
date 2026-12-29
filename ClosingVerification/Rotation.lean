module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Sequences

@[expose] public section
/-! The direction is an angle measured in turns. Taking a subsequence of
the nonnegative times requires more than density of the integer orbit. -/
open Filter Topology

namespace Closing.Rotation
abbrev Direction := AddCircle (1 : ℝ)
noncomputable def backward (θ : ℝ) (j : ℕ) (z : Direction) : Direction :=
  z - j • (θ : Direction)

theorem continuous_backward (j : ℕ) :
    Continuous (fun p : ℝ × Direction => backward p.1 j p.2) := by
  have hm : Continuous (fun θ : ℝ => (θ : Direction)) := AddCircle.continuous_mk' _
  exact continuous_snd.sub ((hm.comp continuous_fst).const_smul j)

theorem dense_subsequence {θ : ℝ} (hθ : Irrational θ) (z w : Direction) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => backward θ (φ n) z) atTop (𝓝 w) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hd : DenseRange (fun j : ℤ => j • (θ : Direction)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hθ)
  have hp : MapClusterPt (z-w) atTop (fun j : ℕ => j • (θ : Direction)) :=
    ((mapClusterPt_atTop_nsmul_tfae (z-w) (θ : Direction)).out 1 4).mpr (hd (z-w))
  obtain ⟨φ, hφ, ht⟩ := hp.tendsto_subseq
  refine ⟨φ, hφ, ?_⟩
  have hh := (tendsto_const_nhds (x := z)).sub ht
  simpa only [sub_sub_cancel, Function.comp_def, backward] using hh

#print axioms dense_subsequence
end Closing.Rotation
