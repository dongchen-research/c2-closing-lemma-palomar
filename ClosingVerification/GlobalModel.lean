module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.CompactOpen
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic.FunProp

@[expose] public section
/-! The extrinsic C² topology on two unit spheres. Extend a map by
radial projection. Record both maps and their first two derivatives
on the compact manifold with the topology of uniform convergence. -/
noncomputable section
open scoped ContDiff UniformConvergence
open Filter Topology Function
namespace Closing.Global
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0:E (n+1)) 1
abbrev M := ↥(Sphere 3) × ↥(Sphere 25)
abbrev A := E 4 × E 26
def embed (x : M) : A := (x.1.val,x.2.val)

def unit (n : ℕ) (x : E (n+1)) : ↥(Sphere n) :=
  if h : x = 0 then
    ⟨EuclideanSpace.single 0 1,by simp [Sphere]⟩
  else
    ⟨‖x‖⁻¹ • x,by
      rw [Sphere,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem unit_val (n : ℕ) (x : ↥(Sphere n)) : unit n x.val = x := by
  have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  ext1
  simp [unit,hx,h]

def radial (g : M → M) (x : A) : A := embed (g (unit 3 x.1,unit 25 x.2))

theorem radial_embed (g : M → M) (x : M) : radial g (embed x) = embed (g x) := by
  simp only [radial,embed,unit_val]

def Regular (n : WithTop ℕ∞) (g : M → M) :=
  ∀ x : M, ContDiffAt ℝ n (radial g) (embed x)

structure Diff where
  homeo : M ≃ₜ M
  forward : Regular 2 homeo
  inverse : Regular 2 homeo.symm

instance : CoeFun Diff (fun _ => M → M) := ⟨fun g => g.homeo⟩

def Smooth (f : Diff) : Prop := Regular ∞ f ∧ Regular ∞ f.homeo.symm

abbrev Jet := (A →L[ℝ] A) × (A →L[ℝ] A →L[ℝ] A)

def jets (g : M → M) : M →ᵤ Jet :=
  UniformFun.ofFun fun x => (fderiv ℝ (radial g) (embed x),
    fderiv ℝ (fderiv ℝ (radial g)) (embed x))

def profile (g : Diff) : (C(M,M) × (M →ᵤ Jet)) × (C(M,M) × (M →ᵤ Jet)) :=
  ((⟨g,g.homeo.continuous⟩,jets g),
    (⟨g.homeo.symm,g.homeo.symm.continuous⟩,jets g.homeo.symm))

instance : TopologicalSpace Diff := TopologicalSpace.induced profile inferInstance

theorem eval_cont : Continuous fun a : Diff × M => a.1 a.2 := by
  have hc : Continuous profile := continuous_induced_dom
  exact (hc.fst.fst.comp continuous_fst).eval continuous_snd

theorem compact : CompactSpace M := by infer_instance

def Recurrent (f : Diff) (x : M) :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => f^[n i] x) atTop (𝓝 x)

def Excludes (O : Set M) (g : Diff) :=
  ∀ x ∈ O, ∀ n : ℕ, 0 < n → ¬ IsPeriodicPt (g : M → M) n x

/-- Theorem 1.1 with the full space of C² perturbations. -/
def Statement : Prop :=
  ∃ f : Diff, Smooth f ∧ ∃ x : M, Recurrent f x ∧
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∀ᶠ g : Diff in 𝓝 f, Excludes O g

#print axioms eval_cont
end Closing.Global
