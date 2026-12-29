module

public import ClosingVerification.CenterFamily

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform Taylor estimate centered at the translated origin.
Twice applying the mean value inequality avoids any third derivatives
and makes the error independent of the depth. -/
noncomputable section
open Function Set Filter Topology Metric
namespace Closing.Center
open Angular Switch

variable {Δ : ℝ} {d : Data Δ} {F : V → Y} {K : Set V} {η : ℝ}

def HessBound (d : Data Δ) (F : V → Y) (K : Set V) (η : ℝ) :=
  ∀ x ∈ K, DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (D F) x ∧
    ‖DD F x - d.system.polarCLM‖ ≤ η

theorem taylor (hK : Convex ℝ K) (hη : 0 ≤ η) (hf : HessBound d F K η) {z w : V}
    (hz : z ∈ K) (hw : z+w ∈ K) :
    ‖F (z+w) - (F z + D F z w + d.system.G w)‖ ≤ η * ‖w‖^2 := by
  let L := fun x => D F x - (D F z + d.system.polarCLM (x-z))
  let T := fun x => F x - (F z + D F z (x-z) + d.system.G (x-z))
  have hL (x : V) (hx : x ∈ K) :
      HasFDerivAt L (DD F x - d.system.polarCLM) x := by
    exact (hf x hx).2.1.hasFDerivAt.sub
      ((d.system.polarCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_add (D F z))
  have hT (x : V) (hx : x ∈ K) : HasFDerivAt T (L x) x := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
    have hg : HasFDerivAt d.system.G (d.system.polarCLM (x-z)) (x-z) :=
      d.system.derivative d.symm (x-z)
    have hg' := hg.comp x hd
    exact (hf x hx).1.hasFDerivAt.sub
      (((((D F z).hasFDerivAt.comp x hd).const_add (F z))).add
        hg')
  let S := K ∩ closedBall z ‖w‖
  have hs : Convex ℝ S := hK.inter (convex_closedBall _ _)
  have hb (x : V) (hx : x ∈ S) : ‖L x‖ ≤ η * ‖w‖ := by
    have hh := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hL x hx).hasFDerivWithinAt) (fun x hx => (hf x hx).2.2) hz hx.1
    have h₀ : L z = 0 := by simp [L]
    rw [h₀,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hx.2) hη)
  have hh := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x (hx : x ∈ S) => (hT x hx.1).hasFDerivWithinAt) hb
    (show z ∈ S from ⟨hz,mem_closedBall_self (norm_nonneg _)⟩)
    (show z+w ∈ S from ⟨hw,by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]⟩)
  have h₀ : d.system.G 0 = 0 := by simp [System.G]
  simpa [T,h₀,sq,mul_assoc] using hh

def comparison (d : Data Δ) (μ : Y) (j : Lin) (t : ℝ) (A : V) :=
  d.system.G A + (t^2)⁻¹ • μ + d.ι (t⁻¹ • j) A

theorem scaled (hK : Convex ℝ K) (hη : 0 ≤ η) (hf : HessBound d F K η)
    {z : V} {j : Lin} {t : ℝ} (A : V) (ht : t ≠ 0) (hz : z ∈ K)
    (ha : z+t • A ∈ K) (hj : D F z = jmap d j) :
    ‖(t^2)⁻¹ • F (z+t • A) - comparison d (F z) j t A‖ ≤ η * ‖A‖^2 := by
  have hG : d.system.G (t • A) = (t ^ 2) • d.system.G A := by
    simp only [System.G,map_smul,LinearMap.smul_apply,smul_smul,sq]
    congr 1
    ring
  have he : comparison d (F z) j t A =
      (t^2)⁻¹ • (F z + D F z (t • A) + d.system.G (t • A)) := by
    rw [hG,hj,map_smul,smul_add,smul_add,inv_smul_smul₀ (pow_ne_zero 2 ht),smul_smul]
    rw [show (t ^ 2)⁻¹ * t = t⁻¹ by field_simp]
    simp only [comparison,map_smul,LinearMap.smul_apply]
    change d.system.G A + (t ^ 2)⁻¹ • F z + t⁻¹ • (jmap d j A) = _
    abel
  rw [he,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (sq_pos_of_ne_zero ht)]
  apply (inv_mul_le_iff₀ (sq_pos_of_ne_zero ht)).mpr
  have hh := taylor hK hη hf hz ha
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
  exact hh.trans (le_of_eq (by ring))

variable {P : Type} [TopologicalSpace P] {p : P} {f : P → V → Y}

/-- Local joint control on the unscaled compact set, including its boundary. -/
def RegularAt (d : Data Δ) (f : P → V → Y) (p : P) (x : V) : Prop :=
  f p =ᶠ[𝓝 x] d.system.G ∧ ContinuousAt (fun z : P × V => DD (f z.1) z.2) (p,x) ∧
    ∀ᶠ z : P × V in 𝓝 (p,x), DifferentiableAt ℝ (f z.1) z.2 ∧
      DifferentiableAt ℝ (D (f z.1)) z.2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem uniform_hessian (hk : IsCompact K) (hreg : ∀ x ∈ K, RegularAt d f p x)
    (hη : 0 < η) : ∀ᶠ q in 𝓝 p, HessBound d (f q) K η := by
  unfold HessBound
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨hn,hc,hr⟩ := hreg x hx
  have he : D (f p) =ᶠ[𝓝 x] D d.system.G := hn.fderiv
  have hv : DD (f p) x = d.system.polarCLM := he.fderiv_eq.trans (DD_nominal d x)
  have hh : ∀ᶠ z : P × V in 𝓝 (p,x), ‖DD (f z.1) z.2 - d.system.polarCLM‖ < η :=
    by
      have ht : Tendsto (fun z : P × V => DD (f z.1) z.2)
          (𝓝 (p,x)) (𝓝 d.system.polarCLM) := by rw [←hv]; exact hc
      filter_upwards [ht (ball_mem_nhds d.system.polarCLM hη)] with z hz
      have hj : dist (DD (f z.1) z.2) d.system.polarCLM < η := hz
      have hd : dist (DD (f z.1) z.2) d.system.polarCLM =
          ‖DD (f z.1) z.2 - d.system.polarCLM‖ := @dist_eq_norm Hessian inferInstance _ _
      exact hd ▸ hj
  filter_upwards [hr,hh] with z hz h
  exact ⟨hz.1,hz.2,h.le⟩

/-- The same translation, constant and linear coefficients work
simultaneously at every nonzero scale that stays inside the compact set. -/
theorem Result.uniform (a : Result d p f) (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : V) ∈ interior K) (hreg : ∀ x ∈ K, RegularAt d f p x) (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, ∀ (t : ℝ) (A : V), t ≠ 0 → axis (a.shift q) + t • A ∈ K →
      ‖(t^2)⁻¹ • f q (axis (a.shift q) + t • A) - comparison d (a.μ q) (a.J q) t A‖ ≤
        η * ‖A‖^2 := by
  have ht : Tendsto (fun q => axis (a.shift q)) (𝓝 p) (𝓝 0) := by
    simpa [a.at_zero.1,Function.comp_def] using
      (axis.continuous.continuousAt.comp a.cont.1).tendsto
  filter_upwards [uniform_hessian hk hreg hη,a.center,ht (mem_interior_iff_mem_nhds.mp hi)]
    with q hq hj hz
  intro t A he ha
  rw [← a.value]
  exact scaled hc hη.le hq A he hz ha hj

#print axioms taylor
#print axioms scaled
#print axioms Result.uniform
end Closing.Center

