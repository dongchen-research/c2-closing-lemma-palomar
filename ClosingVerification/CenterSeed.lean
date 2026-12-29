module

public import ClosingVerification.CenterGate

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Both scalar translations and the switch coefficients come from one
unscaled perturbation. The same seed applies at every depth. -/
noncomputable section
open Filter Set Topology
namespace Closing.Center
open Angular Switch

def observe (r : ℝ) (A : V) : ℝ × ℝ :=
  (A.1 - (Local.physical r A).2.2.1, (Local.physical r A).2.2.2 0)

theorem observe_cont (r : ℝ) : Continuous (observe r) := by
  have h := (Local.smooth_physical r).continuous
  exact (continuous_fst.sub h.snd.snd.fst).prodMk
    ((continuous_apply 0).comp h.snd.snd.snd)

theorem observe_zero (r : ℝ) : observe r 0 = 0 := by
  simp [observe,Local.physical,Local.X₀,Local.X₁,Local.Y₀,Local.Y₁,Quadrics.M₁,Quadrics.M₂]

set_option maxHeartbeats 600000 in
theorem observe_linear (r t : ℝ) (u : U) (A : V) :
    observe r (axis u + t • A) = observe r (axis u) + t • observe r A := by
  change observe r (((0,0,u) : V) + t • A) = observe r (0,0,u) + t • observe r A
  apply Prod.ext <;>
    simp [observe,Local.physical,Local.X₀,Local.X₁,Local.Y₀,Local.Y₁,Quadrics.M₁,Quadrics.M₂] <;>
    ring

variable {Δ : ℝ} {d : Data Δ} {P : Type} [TopologicalSpace P] {p : P} {f : P → V → Y}

namespace Result
variable (a : Result d p f) (r : ℝ) (β θ ratio : P → ℝ)

def seed (q : P) : Seed :=
  ((β q,θ q),ratio q,a.μ q,a.J q,observe r (axis (a.shift q)))

theorem seed_zero (hr : ratio p = 1) :
    a.seed r β θ ratio p = Switch.base (β p) (θ p) := by
  simp [seed,Switch.base,a.at_zero.1,a.at_zero.2.1,a.at_zero.2.2,observe_zero,hr]
  rfl

theorem seed_cont (hb : ContinuousAt β p) (ht : ContinuousAt θ p) (hr : ContinuousAt ratio p) :
    ContinuousAt (a.seed r β θ ratio) p := by
  have ho : ContinuousAt (fun q => observe r (axis (a.shift q))) p :=
    (observe_cont r).continuousAt.comp (axis.continuous.continuousAt.comp a.cont.1)
  exact (hb.prodMk_nhds ht).prodMk_nhds (hr.prodMk_nhds
    (a.cont.2.1.prodMk_nhds (a.cont.2.2.prodMk_nhds ho)))

theorem observe_depth (q : P) (s : ℝ) (hs : s ≠ 0) (hb : β q ≠ 0)
    (i : ℕ) (v : Tail) (x : Concrete.V) :
    let h := (-β q)^(i+1)
    let w := atLevel s (a.seed r β θ ratio q) i v
    h⁻¹ • observe r (a.input q h x) =
      s^5 • (Window.U w,Window.W w) + observe r (Sample.inputs x) := by
  dsimp only [input]
  rw [observe_linear,smul_add,inv_smul_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr hb))]
  congr 1
  apply Prod.ext <;>
    simp only [Window.U,Window.W,atLevel,seed,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp

theorem jet_depth (q : P) (s : ℝ) (hs : s ≠ 0)
    (i : ℕ) (v : Tail) :
    let h := (-β q)^(i+1)
    let j := Window.jet (atLevel s (a.seed r β θ ratio q) i v)
    s^9 • j = ((h^2)⁻¹ • a.μ q, h⁻¹ • a.J q, ratio q^(i+1)-1) := by
  dsimp only [Window.jet,atLevel,seed]
  have he : ((-β q)^(i+1))^2 = (β q^2)^(i+1) := by rw [←pow_mul,mul_comm,pow_mul,neg_sq]
  rw [he]
  simp only [Prod.smul_mk,smul_smul,mul_inv_rev,smul_eq_mul]
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 9 hs),mul_one]
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 9 hs),mul_one]
  field_simp

#print axioms seed_zero
#print axioms seed_cont
#print axioms jet_depth
#print axioms observe_depth
end Result
end Closing.Center

