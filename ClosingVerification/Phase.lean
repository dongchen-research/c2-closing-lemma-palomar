module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lemma 7.1. A finite angular test

The three coefficient functions are the signed, weighted responses of
Proposition 2.2(3), with linear errors restricted to the chosen complement.
Only the nominal orbit must have subsequences converging to every direction.
The conclusion uses a single length and constant on an open neighborhood
of the nominal rotation and modulus.
-/

open Filter Topology Set

@[expose] public noncomputable section

namespace Closing.Phase

variable {M J Z D : Type}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [TopologicalSpace Z]

/-- A scalar angular response decomposed into three coefficient functions. -/
structure Response (M J Z : Type)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [TopologicalSpace Z] where
  constant : Z → M →L[ℝ] ℝ
  linear : Z → J →L[ℝ] ℝ
  radial : Z → ℝ
  const_cont : Continuous constant
  lin_cont : Continuous linear
  rad_cont : Continuous radial

/-- The three algebraic inputs from Proposition 2.2(3). -/
structure Detect (A : Response M J Z) : Prop where
  radial_nonzero : ∃ z, A.radial z ≠ 0
  linear_inj : ∀ u c, (∀ z, A.linear z u = c) → u = 0
  constant_inj : ∀ v, (∀ z, A.constant z v = 0) → v = 0

/-- Parameter order μ, J, ρ, S. -/
abbrev Param (M J : Type) := M × J × ℝ × ℝ

def sumNorm (x : Param M J) : ℝ :=
  ‖x.1‖ + ‖x.2.1‖ + |x.2.2.1| + |x.2.2.2|

/-- One rescaled test, with the factor (-β)^j extracted from both
the linear and endpoint terms. -/
def test (A : Response M J Z) (orb : D → ℕ → Z → Z)
    (p : ℝ × D) (z : Z) (x : Param M J) (j : ℕ) : ℝ :=
  let y := orb p.2 j z
  let t := (-p.1)^j
  t * (t * A.constant y x.1 +
    (A.linear y x.2.1 + p.1⁻¹ * x.2.2.2)) + x.2.2.1 * A.radial y

theorem test_eq (A : Response M J Z) (orb : D → ℕ → Z → Z)
    (p : ℝ × D) (z : Z) (x : Param M J) (j : ℕ) :
    test A orb p z x j =
      A.constant (orb p.2 j z) (p.1^(2*j) • x.1) +
      A.linear (orb p.2 j z) ((-p.1)^j • x.2.1) +
      x.2.2.1 * A.radial (orb p.2 j z) + p.1⁻¹ * ((-p.1)^j * x.2.2.2) := by
  simp only [test, map_smul, smul_eq_mul]
  rw [show p.1^(2*j) = ((-p.1)^j)^2 by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, pow_mul, neg_sq]]
  ring

theorem test_smul (A : Response M J Z) (orb : D → ℕ → Z → Z)
    (p : ℝ × D) (z : Z) (x : Param M J) (j : ℕ) (c : ℝ) :
    test A orb p z (c • x) j = c * test A orb p z x j := by
  simp only [test, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
  ring

private theorem limit_zero {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ n, u n = 0) : a = 0 := by
  rw [show u = fun _ => 0 from funext h] at hu
  exact tendsto_nhds_unique hu tendsto_const_nhds

/-- First remove the radial term. Divide by (-b)^j and use the
complement to remove J and S. A second division removes the final scale. -/
theorem pointwise (A : Response M J Z) (d : Detect A)
    (orb : D → ℕ → Z → Z) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (rot : D)
    (hdense : ∀ z w : Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => orb rot (φ n) z) atTop (𝓝 w))
    (z : Z) (x : Param M J) (h : ∀ j, test A orb (b, rot) z x j = 0) :
    x = 0 := by
  rcases x with ⟨m,u,r,t⟩
  change ∀ j : ℕ, (-b)^j * ((-b)^j * A.constant (orb rot j z) m +
      (A.linear (orb rot j z) u + b⁻¹ * t)) + r * A.radial (orb rot j z) = 0 at h
  have hpow (j : ℕ) : (-b)^j ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr hb.ne')
  have hdec : Tendsto (fun j : ℕ => (-b)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_neg, abs_of_pos hb])
  have hc : Continuous (fun w => A.constant w m) := A.const_cont.clm_apply continuous_const
  have hl : Continuous (fun w => A.linear w u + b⁻¹*t) :=
    (A.lin_cont.clm_apply continuous_const).add continuous_const
  obtain ⟨w₀, hw₀⟩ := d.radial_nonzero
  have hr : r = 0 := by
    obtain ⟨φ, hs, hφ⟩ := hdense z w₀
    have hd := hdec.comp hs.tendsto_atTop
    have hm := (hc.tendsto w₀).comp hφ
    have hu := (hl.tendsto w₀).comp hφ
    have hg := (A.rad_cont.tendsto w₀).comp hφ
    have ht : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
    have he := limit_zero ((hd.mul ((hd.mul hm).add hu)).add (ht.mul hg))
      (fun n => h (φ n))
    simp only [zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right hw₀
  have h' (j : ℕ) : (-b)^j * A.constant (orb rot j z) m +
      (A.linear (orb rot j z) u + b⁻¹ * t) = 0 := by
    have he := h j
    rw [hr, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (hpow j)
  have hlin (w : Z) : A.linear w u + b⁻¹ * t = 0 := by
    obtain ⟨φ, hs, hφ⟩ := hdense z w
    have hd := hdec.comp hs.tendsto_atTop
    have hm := (hc.tendsto w).comp hφ
    have hu := (hl.tendsto w).comp hφ
    have he := limit_zero ((hd.mul hm).add hu) (fun n => h' (φ n))
    simpa only [zero_mul, zero_add] using he
  have hu : u = 0 := d.linear_inj u (-(b⁻¹*t))
    (fun w => eq_neg_of_add_eq_zero_left (hlin w))
  have ht : t = 0 := by
    have he := hlin w₀
    rw [hu, map_zero, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hb.ne')
  have hm : m = 0 := by
    apply d.constant_inj
    intro w
    obtain ⟨φ, _, hφ⟩ := hdense z w
    apply limit_zero ((hc.tendsto w).comp hφ)
    intro n
    have he := h' (φ n)
    rw [hlin, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (hpow _)
  rw [hm, hu, hr, ht]
  rfl


variable [TopologicalSpace D]

set_option maxHeartbeats 400000 in
/-- Continuity at the base modulus. Continuity through β = 0 is not needed. -/
theorem continuousAt_test (A : Response M J Z) (orb : D → ℕ → Z → Z)
    (horb : ∀ j, Continuous (fun p : D × Z => orb p.1 j p.2))
    {b : ℝ} (hb : 0 < b) (rot : D) (v : Z × Param M J) (j : ℕ) :
    ContinuousAt (fun p : (ℝ × D) × Z × Param M J =>
      test A orb p.1 p.2.1 p.2.2 j) ((b,rot),v) := by
  have hy : Continuous (fun p : (ℝ × D) × Z × Param M J =>
      orb p.1.2 j p.2.1) :=
    (horb j).comp (continuous_fst.snd.prodMk continuous_snd.fst)
  have hv := ((A.const_cont.comp hy).clm_apply continuous_snd.snd.fst).continuousAt
    (x := ((b,rot),v))
  have hu := ((A.lin_cont.comp hy).clm_apply continuous_snd.snd.snd.fst).continuousAt
    (x := ((b,rot),v))
  have hg := (A.rad_cont.comp hy).continuousAt (x := ((b,rot),v))
  have hβ : ContinuousAt (fun p : (ℝ × D) × Z × Param M J => p.1.1) ((b,rot),v) :=
    continuous_fst.fst.continuousAt
  have ht := hβ.neg.pow j
  have hi := hβ.inv₀ hb.ne'
  have hr : ContinuousAt (fun p : (ℝ × D) × Z × Param M J => p.2.2.2.2.1) ((b,rot),v) :=
    continuous_snd.snd.snd.snd.fst.continuousAt
  have hs : ContinuousAt (fun p : (ℝ × D) × Z × Param M J => p.2.2.2.2.2) ((b,rot),v) :=
    continuous_snd.snd.snd.snd.snd.continuousAt
  exact (ht.mul ((ht.mul hv).add (hu.add (hi.mul hs)))).add (hr.mul hg)

/-- A uniform witness on K and near p₀ from pointwise nonvanishing at p₀.
Use the same natural number both to truncate the list and to scale the
strict lower bound. This yields an increasing open cover. -/
theorem uniform_witness {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (p₀ : P) (F : P → X → ℕ → ℝ)
    (hc : ∀ x j, ContinuousAt (fun y : P × X => F y.1 y.2 j) (p₀,x))
    (hd : ∀ x ∈ K, ∃ j, F p₀ x j ≠ 0) :
    ∃ n : ℕ, 193 ≤ n ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ∃ j < n, 1 < (n:ℝ) * |F p x j| := by
  let U (n : ℕ) := {x : X | ∃ j < n, 1 < (n:ℝ) * |F p₀ x j|}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨j, hj, ht⟩ := hx
    have hf : ContinuousAt (fun v : X => F p₀ v j) x :=
      (hc x j).comp (continuous_const.prodMk continuous_id).continuousAt
    have ha : ContinuousAt (fun v : X => (n:ℝ) * |F p₀ v j|) x :=
      continuousAt_const.mul hf.abs
    exact (ha.eventually (lt_mem_nhds ht)).mono fun _ he => ⟨j,hj,he⟩
  have hcov : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨j, hj⟩ := hd x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |F p₀ x j|)
    refine mem_iUnion.mpr ⟨m+j+1,j,by omega,?_⟩
    apply (div_lt_iff₀ (abs_pos.mpr hj)).mp
    exact hm.trans_le (Nat.cast_le.mpr (by omega))
  have hu : Monotone U := by
    intro k l hkl x hx
    obtain ⟨j, hj, ht⟩ := hx
    exact ⟨j,hj.trans_le hkl,ht.trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) (abs_nonneg _))⟩
  obtain ⟨m, hm⟩ := hK.elim_directed_cover U ho hcov hu.directed_le
  let n := max m 193
  refine ⟨n,le_max_right _ _,?_⟩
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨j,hj,ht⟩ := hu (show m ≤ n from le_max_left _ _) (hm hx)
  have ha : ContinuousAt (fun y : P × X => (n:ℝ) * |F y.1 y.2 j|) (p₀,x) :=
    continuousAt_const.mul (hc x j).abs
  exact (ha.eventually (lt_mem_nhds ht)).mono fun _ he => ⟨j,hj,he⟩

def maxTest (A : Response M J Z) (orb : D → ℕ → Z → Z) (p : ℝ × D)
    (z : Z) (x : Param M J) (L : ℕ) (hL : 193 ≤ L) : ℝ :=
  (Finset.range L).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun j => |test A orb p z x j|)

omit [NormedSpace ℝ M] [NormedSpace ℝ J] in
theorem sumNorm_le (x : Param M J) : sumNorm x ≤ 4 * ‖x‖ := by
  have h₁ := norm_fst_le x
  have h₂ := (norm_fst_le x.2).trans (norm_snd_le x)
  have h₃ := (norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  have h₄ := (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  rw [Real.norm_eq_abs] at h₃ h₄
  unfold sumNorm
  linarith

variable [CompactSpace Z] [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]

/-- Lemma 7.1. The same finite length and constant work simultaneously
at the base point and on a neighborhood of it. -/
theorem lemma71 (A : Response M J Z) (d : Detect A)
    (orb : D → ℕ → Z → Z)
    (horb : ∀ j, Continuous (fun p : D × Z => orb p.1 j p.2))
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (rot : D)
    (hdense : ∀ z w : Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => orb rot (φ n) z) atTop (𝓝 w)) :
    ∃ L : ℕ, ∃ hL : 193 ≤ L, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℝ × D in 𝓝 (b, rot), ∀ z (x : Param M J),
        sumNorm x ≤ C * maxTest A orb p z x L hL := by
  let K := (Set.univ : Set Z) ×ˢ Metric.sphere (0 : Param M J) 1
  have hk : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  let F := fun (p : ℝ × D) (v : Z × Param M J) => test A orb p v.1 v.2
  have hd (v : Z × Param M J) (hv : v ∈ K) : ∃ j, F (b,rot) v j ≠ 0 := by
    by_contra! he
    have hx := pointwise A d orb hb hb1 rot hdense v.1 v.2 he
    have hnorm : ‖v.2‖ = 1 := mem_sphere_zero_iff_norm.mp hv.2
    simp [hx] at hnorm
  obtain ⟨L,hL,h⟩ := uniform_witness hk (b,rot) F (continuousAt_test A orb horb hb rot) hd
  have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨L,hL,4 * (L:ℝ),mul_pos (by norm_num) hpos,?_⟩
  filter_upwards [h] with p hp z x
  have hmax (j : ℕ) (hj : j < L) :
      |test A orb p z x j| ≤ maxTest A orb p z x L hL :=
    Finset.le_sup' (fun i => |test A orb p z x i|) (Finset.mem_range.mpr hj)
  have hbound : ‖x‖ ≤ (L:ℝ) * maxTest A orb p z x L hL := by
    by_cases hx : x = 0
    · have hz : ‖x‖ = 0 := norm_eq_zero.mpr hx
      rw [hz]
      exact mul_nonneg hpos.le ((abs_nonneg _).trans (hmax 0 (by omega)))
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u := ‖x‖⁻¹ • x
    have hu : (z,u) ∈ K := by
      refine ⟨Set.mem_univ _,mem_sphere_zero_iff_norm.mpr ?_⟩
      change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    obtain ⟨j,hj,ht⟩ := hp (z,u) hu
    have he : x = ‖x‖ • u := (smul_inv_smul₀ hnx.ne' x).symm
    calc
      ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
      _ ≤ ‖x‖ * ((L:ℝ) * |test A orb p z u j|) := mul_le_mul_of_nonneg_left ht.le hnx.le
      _ = (L:ℝ) * |test A orb p z (‖x‖ • u) j| := by
        rw [test_smul A orb p z u j ‖x‖, abs_mul, abs_of_pos hnx, mul_left_comm]
      _ = (L:ℝ) * |test A orb p z x j| := by rw [← he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmax j hj) hpos.le
  rw [mul_assoc]
  exact (sumNorm_le x).trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

#print axioms lemma71

end Closing.Phase

open Module
namespace Closing.Phase

variable {M J Z D : Type}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [TopologicalSpace Z]

/-- The size 193 is also necessary for injectivity at a single direction. -/
theorem length_lower_bound [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
    (hM : finrank ℝ M = 12) (hJ : finrank ℝ J = 179)
    (A : Response M J Z) (orb : D → ℕ → Z → Z)
    (p : ℝ × D) (z : Z) (n : ℕ)
    (hd : ∀ x, (∀ j < n, test A orb p z x j = 0) → x = 0) : 193 ≤ n := by
  let F : Param M J →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => test A orb p z x i.val
      map_add' := by
        intro x y
        funext i
        simp only [test, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext i
        exact test_smul A orb p z x i.val c }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hd
    intro j hj
    exact congrFun hx ⟨j,hj⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Param, finrank_prod, hM, hJ] using hdim

#print axioms length_lower_bound
end Closing.Phase

