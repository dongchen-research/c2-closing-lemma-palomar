module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import ClosingVerification.WindowUniform
public import ClosingVerification.Bridge
public import ClosingVerification.AnalyticResponse

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Section 7. Use the quadrics of Proposition 2.2 and a true
179-dimensional complement, chosen once before the scale. -/
noncomputable section
namespace Closing.Switch
open Angular Module Filter Topology Window
abbrev Lin := Fin 179 → ℝ
abbrev Ang := Rotation.Direction
abbrev Params := Jet Y Lin
variable (D : System) (ι : Lin →ₗ[ℝ] ErrorMap)

theorem complement (ha : D.NoAxis) :
    ∃ ι : Lin →ₗ[ℝ] ErrorMap, Function.Injective ι ∧
    IsCompl (LinearMap.range ι) (LinearMap.range D.translate) := by
  obtain ⟨R,hR⟩ := Submodule.exists_isCompl (LinearMap.range D.translate)
  have hd : finrank ℝ Lin = finrank ℝ R := by
    have h := Submodule.finrank_add_eq_of_isCompl hR
    rw [LinearMap.finrank_range_of_inj (D.translate_injective ha)] at h
    have ha' := System.input_dimension
    rw [finrank_prod,finrank_self] at ha'
    simp only [Lin,Angular.U,finrank_pi,Fintype.card_fin] at h ⊢
    omega
  let _ : Module.Free ℝ R := Module.Free.of_divisionRing ℝ R
  let e := LinearEquiv.ofFinrankEq Lin R hd
  refine ⟨R.subtype.comp e.toLinearMap,fun x y h => e.injective (Subtype.ext h),?_⟩
  rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr e.surjective), Submodule.range_subtype]
  exact hR.symm

def error (a : Params) : Angular.V → Y :=
  (fun _ => a.1) + (ι a.2.1 : Angular.V → Y) + a.2.2 • D.radial

def output (t : Ang) (a : Params) : DigitsReal.V := fun e =>
  -∑ d, D.L d e (System.angles t) (error D ι a (D.A d e (System.angles t)))

theorem output_cont (hr : D.Regular System.angles) :
    Continuous fun p : Ang × Params => output D ι p.1 p.2 := by
  apply continuous_pi
  intro e
  apply Continuous.neg
  refine continuous_finsetSum (f := fun d (p : Ang × Params) =>
    D.L d e (System.angles p.1) (error D ι p.2 (D.A d e (System.angles p.1))))
    Finset.univ fun d _ => ?_
  have ha : Continuous (fun p : Ang × Params => D.A d e (System.angles p.1)) :=
    (hr.coord d e).comp continuous_fst
  have hl : Continuous (fun t => LinearMap.toContinuousLinearMap (D.L d e (System.angles t))) :=
    continuous_clm_apply.mpr (hr.rows d e)
  have hi : Continuous (fun j => LinearMap.toContinuousLinearMap (ι j)) :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Angular.V) (F' := Y)).toLinearMap.comp
      ι).continuous_of_finiteDimensional
  refine (hl.comp continuous_fst).clm_apply ?_
  exact (continuous_snd.fst.add ((hi.comp continuous_snd.snd.fst).clm_apply ha)).add
    (continuous_snd.snd.snd.smul (D.radial_continuous.comp ha))

theorem scalar (hw : D.w = Sample.weights) (t : Ang) (a : Params) :
    DigitsReal.row (output D ι t a) = -D.response (error D ι a) (System.angles t) := by
  simp only [DigitsReal.row,LinearMap.coe_mk,AddHom.coe_mk,output,System.response,hw,
    Fin.sum_univ_four]
  simp only [Sample.weights]
  ring

def variation (hr : D.Regular System.angles) (hw : D.w = Sample.weights) :
    Variation Y Lin where
  A := D.phaseResponse System.angles hr ι
  output := output D ι
  cont := output_cont D ι hr
  zero a := by funext e; simp [output,error]
  weight t a := by
    rw [scalar D ι hw]
    change -D.response (error D ι a) (System.angles t) =
      -D.response (fun _ => a.1) (System.angles t) +
      -D.response (ι a.2.1) (System.angles t) + a.2.2 * (-D.response D.radial (System.angles t))
    simp only [error,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

structure Data (Δ : ℝ) where
  τ : ℝ
  ρ : ℝ
  τpos : 0 < τ
  ρpos : 0 < ρ
  B : Sample.Polar
  e : Sample.OutputEquiv
  geom : Geometric Δ τ ρ (Sample.inCoordinates B e)
  symm : ∀ x y, B x y = B y x
  ι : Lin →ₗ[ℝ] ErrorMap
  inj : Function.Injective ι
  compl : IsCompl (LinearMap.range ι)
    (LinearMap.range (Sample.solved geom symm).translate)
  rigidity : (Sample.solved geom symm).Rigidity

variable {Δ : ℝ}
def Data.system (d : Data Δ) := Sample.solved d.geom d.symm

def Data.response (d : Data Δ) : Variation Y Lin :=
  variation d.system d.ι
    ((Sample.data d.τ d.ρ d.B).regular_angles (Sample.contact_conditions d.geom d.symm)) rfl

theorem Data.detect (d : Data Δ) : Closing.Phase.Detect d.response.A :=
  d.system.detect_analytic System.angles
    ((Sample.data d.τ d.ρ d.B).regular_angles (Sample.contact_conditions d.geom d.symm))
    System.angles_surjective d.ι d.inj d.compl.disjoint (Sample.axis d.geom d.symm)
    ((Sample.data d.τ d.ρ d.B).contacts (Sample.contact_conditions d.geom d.symm))
    d.rigidity

theorem of_rigidity {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (B : Sample.Polar) (e : Sample.OutputEquiv)
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B e)) (hs : ∀ x y, B x y = B y x)
    (hr : (Sample.solved hg hs).Rigidity) : Nonempty (Data Δ) := by
  obtain ⟨i,inj,co⟩ := complement _ (Sample.axis hg hs)
  exact ⟨⟨τ,ρ,hτ,hρ,B,e,hg,hs,i,inj,co,hr⟩⟩
#print axioms Data.detect
#print axioms of_rigidity
end Closing.Switch
