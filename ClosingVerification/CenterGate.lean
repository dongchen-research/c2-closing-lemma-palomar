module

public import ClosingVerification.CenterTaylor
public import ClosingVerification.GateReading
public import ClosingVerification.Assembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! From a coupled perturbation of the switch to the unperturbed gate.
The Taylor error is absorbed before assuming bounded normalized coordinates. -/
noncomputable section
open Filter Set Topology
namespace Closing.Center
open Angular Switch

variable {Δ : ℝ} {d : Data Δ} {P : Type} [TopologicalSpace P] {p : P} {f : P → V → Y}
  {K : Set V}

structure Domain (d : Data Δ) (p : P) (f : P → V → Y) (K : Set V) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (0:V) ∈ interior K
  regular : ∀ x ∈ K, RegularAt d f p x

namespace Result
variable (a : Result d p f)

def input (q : P) (t : ℝ) (x : Concrete.V) := axis (a.shift q) + t • Sample.inputs x
def Fits (q : P) (t : ℝ) (x : Concrete.V) (M : ℝ) :=
  ‖(t^2)⁻¹ • f q (a.input q t x)‖ + ‖(t^2)⁻¹ • a.μ q‖ ≤ M ∧ ‖t⁻¹ • a.J q‖ ≤ M

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem gate (h : Domain d p f K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ q in 𝓝 p,
      ∀ (t : ℝ) (x : Concrete.V) (M : ℝ), t ≠ 0 → a.input q t x ∈ K → a.Fits q t x M →
        ‖Global.equations d x‖ ≤ C*M*(1+‖x‖) + η*‖x‖^2 := by
  let B := ‖Sample.inputs‖
  let J := ‖jmap d‖
  let E := ‖d.e.toContinuousLinearMap‖
  let C := 1 + E*(1+J*B) + E*B^2
  have he : 0 ≤ E := norm_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  have hj : 0 ≤ J := norm_nonneg (jmap d)
  have hh : 0 ≤ E*B^2 := by positivity
  have h₀ : 1 ≤ C := by unfold C; linarith [show 0 ≤ E*(1+J*B) by positivity]
  have hc : 0 < C := zero_lt_one.trans_le h₀
  refine ⟨C,h₀,?_⟩
  intro η hη
  let δ := η/C
  have hd : 0 < δ := div_pos hη hc
  filter_upwards [a.uniform h.compact h.convex h.inside h.regular hd] with q hq
  intro t x M ht hx hf
  let A := Sample.inputs x
  let G := d.system.G A
  let L := jmap d (t⁻¹ • a.J q) A
  let m := (t^2)⁻¹ • a.μ q
  let y := (t^2)⁻¹ • f q (a.input q t x)
  have hf' : ‖y‖ + ‖m‖ ≤ M := hf.1
  have hm : 0 ≤ M := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hf'
  have hA : ‖A‖ ≤ B * ‖x‖ := Sample.inputs.le_opNorm x
  have hl : ‖L‖ ≤ J*M*(B*‖x‖) := by
    refine ((jmap d _).le_opNorm A).trans (mul_le_mul ?_ hA (norm_nonneg _) (by positivity))
    exact ((jmap d).le_opNorm _).trans (mul_le_mul_of_nonneg_left hf.2 hj)
  have hg : ‖y - (G + m + L)‖ ≤ δ * (B*‖x‖)^2 :=
    (hq t A ht hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hA _) hd.le)
  have hG : ‖G‖ ≤ M + J*M*(B*‖x‖) + δ*(B*‖x‖)^2 := by
    have hg' := norm_sub_le y (y - (G + m + L))
    rw [sub_sub_cancel] at hg'
    linarith [norm_le_norm_sub_add G (G+m),norm_le_norm_sub_add (G+m) (G+m+L),
      show ‖G-(G+m)‖ = ‖m‖ by simp,show ‖G+m-(G+m+L)‖ = ‖L‖ by simp]
  have hout : ‖Global.equations d x‖ ≤ E * ‖G‖ := d.e.toContinuousLinearMap.le_opNorm G
  refine (hout.trans (mul_le_mul_of_nonneg_left hG he)).trans ?_
  have hc₁ : E ≤ C := by unfold C; linarith [show 0 ≤ E*(J*B) by positivity]
  have hc₂ : E*J*B ≤ C := by unfold C; linarith
  have hc₃ : E*B^2*δ ≤ η := by
    have h' : E*B^2 ≤ C := by unfold C; linarith [show 0 ≤ E*(1+J*B) by positivity]
    exact (mul_le_mul_of_nonneg_right h' hd.le).trans
      (le_of_eq (mul_div_cancel₀ η hc.ne'))
  linarith only [mul_le_mul_of_nonneg_right hc₁ hm,
    mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ M*‖x‖ by positivity),
    mul_le_mul_of_nonneg_right hc₃ (sq_nonneg ‖x‖)]

theorem absorb (h : Domain d p f K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ q in 𝓝 p, ∀ (t : ℝ) (x : Concrete.V), t ≠ 0 →
      a.input q t x ∈ K → a.Fits q t x M → |x.1| ≤ 2 → ‖x.2.1‖ ≤ 2 → ‖x‖ ≤ R := by
  obtain ⟨C,hC,hc⟩ := a.gate h
  obtain ⟨η,R,hη,hR,hg⟩ := Gate.absorb d.geom (Sample.smooth_quad d.B d.e).continuous
    (mul_nonneg (zero_le_one.trans hC) hM)
  refine ⟨R,hR,?_⟩
  filter_upwards [hc η hη] with q hq
  exact fun t x ht hx hf hy hz => hg x hy hz (hq t x M ht hx hf)

/-- After the affine bound, make the residual as small as needed in
the gate, uniformly over all nonzero scales. -/
theorem small (h : Domain d p f K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in 𝓝 p, ∀ (t : ℝ) (x : Concrete.V), t ≠ 0 →
      a.input q t x ∈ K → a.Fits q t x ε → |x.1| ≤ 2 → ‖x.2.1‖ ≤ 2 →
        ‖Global.equations d x‖ ≤ δ := by
  obtain ⟨C,hC,hc⟩ := a.gate h
  obtain ⟨R,hR,hr⟩ := a.absorb h zero_le_one
  have hp : 0 < C := zero_lt_one.trans_le hC
  have hp' : 0 < R := zero_lt_one.trans_le hR
  let ε := min 1 (δ/(C*(1+R)+R^2))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  filter_upwards [hc ε he,hr] with q hq hq'
  intro t x ht hx hf hy hz
  have h₁ : ε ≤ 1 := min_le_left _ _
  have h₂ := hq' t x ht hx ⟨hf.1.trans h₁,hf.2.trans h₁⟩ hy hz
  have h₃ : ε * (C*(1+R)+R^2) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine (hq t x ε ht hx hf).trans ?_
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C*ε by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) he.le]

#print axioms gate
#print axioms absorb
#print axioms small
end Result
end Closing.Center

