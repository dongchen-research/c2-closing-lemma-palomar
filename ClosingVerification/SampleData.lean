module

public import ClosingVerification.Twelve
public import ClosingVerification.ResponseRows
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
/-! Concrete samples from the lifted ovals. The polar form is arbitrary
subject to symmetry, vanishing on these ovals and full contact rank. -/
noncomputable section
namespace Closing.Angular.Sample
open Quadrics Filter Topology
open scoped ContDiff

abbrev Polar := V →ₗ[ℝ] V →ₗ[ℝ] Y

open DigitsReal (digit width width_pos)
variable [des : Design] [fig : OvalData]

def pack (l : Lifted) : U := l

def path (τ ρ : ℝ) (d : Fin 3) (e : Fin 4) (z : Direction) (y : Oval.Plane) : U :=
  pack (Oval.point τ ρ (z.val 0) (z.val 1) (d,e) y)

def weights : Fin 4 → ℝ := des.w

theorem sum_weights : ∑ i, weights i = 0 := by
  have h : (fun _ : Fin 4 => (1:ℝ)) ∈ DigitsReal.N₀ :=
    Submodule.subset_span (show (fun _ : Fin 4 => (1:ℝ)) ∈ Set.range DigitsReal.columns from ⟨0,rfl⟩)
  rw [DigitsReal.N₀_param] at h
  simpa only [weights,mul_one] using (des.annihilates _).mpr h

/-- The variable part of Y₀/p − X₀/q in the coordinates of the lift. -/
def target (d : Fin 3) : U →ₗ[ℝ] ℝ where
  toFun x := ((digit 2-digit 1)*x 0 + (1-digit 1)*x 1)/width d.succ -
    (digit 1*x 0+digit 2*x 1)/width d.castSucc
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def read (d : Fin 3) : U →ₗ[ℝ] ℝ where
  toFun x := M₁ (x 4) (x 5) / width d.castSucc
  map_add' x y := by simp only [Pi.add_apply,M₁]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,M₁]; ring

variable (τ ρ : ℝ) (d : Fin 3) (e : Fin 4) (z : Direction)

theorem read_path (t h : ℝ) :
    read d (path τ ρ d e z (t,h)) = digit e - mid + t := by
  have hr := (fig.observations τ ρ (z.val 0) (z.val 1) (d,e) (t,h)).2.2.1
  change M₁ (path τ ρ d e z (t,h) 4) (path τ ρ d e z (t,h) 5) / width d.castSucc = _
  apply (div_eq_iff (width_pos d.castSucc).ne').mpr
  change M₁ (path τ ρ d e z (t,h) 4) (path τ ρ d e z (t,h) 5) +
    mid * width d.castSucc = width d.castSucc * (digit e+t) at hr
  linear_combination hr

theorem target_path (y : Oval.Plane) :
    target d (path τ ρ d e z y) = target d (path τ ρ d 0 z (0,0)) := by
  have h := fig.observations τ ρ (z.val 0) (z.val 1) (d,e) y
  have k := fig.observations τ ρ (z.val 0) (z.val 1) (d,0) (0,0)
  dsimp only [target,path,pack,Oval.point,LinearMap.coe_mk,AddHom.coe_mk]
  rw [h.1,h.2.1,k.1,k.2.1]

theorem smooth_path : Differentiable ℝ (path τ ρ d e z) := by
  have ht : ContDiff ℝ ∞ (fun y : Oval.Plane => (z.val,y)) := contDiff_const.prodMk contDiff_id
  exact ((fig.regular τ ρ (d,e)).comp ht).differentiable (by simp)

theorem coordinates : Continuous (fun z => path τ ρ d e z (0,0)) := by
  have hz : Continuous (fun z : Direction => (z.val,((0,0) : Oval.Plane))) :=
    continuous_subtypeVal.prodMk continuous_const
  exact (fig.regular τ ρ (d,e)).continuous.comp hz

def data (B : Polar) : ContactGeometry where
  B := B
  contact d e z := path τ ρ d e z (0,0)
  target := target
  w := weights

def OnOvals (B : Polar) : Prop :=
  ∀ d e (z : Direction), ∀ y ∈ Oval.component τ (d,e),
    B (1,z.val,path τ ρ d e z y) (1,z.val,path τ ρ d e z y) = 0

theorem tangent {Δ : ℝ} (ho : Oval.Properties Δ τ (d,e)) (B : Polar)
    (hs : ∀ x y, B x y = B y x) (hb : OnOvals τ ρ B) :
    ∃ v, v ≠ 0 ∧ (data τ ρ B).jac d e z v = 0 ∧ target d v = 0 := by
  obtain ⟨h,h0,hd,hg,_⟩ := ho.contact.2
  let g : ℝ → Oval.Plane := fun t => (t,h t)
  have hg0 : g 0 = (0,0) := Prod.ext rfl h0
  have hgd : DifferentiableAt ℝ g 0 :=
    differentiableAt_id.prodMk (hd.differentiableAt (by simp))
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ Oval.component τ (d,e) := by
    rw [← hg0] at hg
    filter_upwards [hgd.continuousAt.eventually hg] with t ht
    exact ht.mpr rfl
  let f := path τ ρ d e z ∘ g
  let v := deriv f 0
  have hf : HasDerivAt f v 0 :=
    ((smooth_path τ ρ d e z).differentiableAt.comp 0 hgd).hasDerivAt
  have lin (l : U →ₗ[ℝ] ℝ) : HasDerivAt (l ∘ f) (l v) 0 :=
    (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0 hf
  refine ⟨v, ?_, ?_, ?_⟩
  · have hr : HasDerivAt (fun t : ℝ => t) (read d v) 0 := by
      apply ((lin (read d)).sub_const (digit e - mid)).congr_of_eventuallyEq
      apply Eventually.of_forall
      intro t
      change t = read d (path τ ρ d e z (t,h t)) - (digit e - mid)
      rw [read_path]
      ring
    have hv := hr.unique (hasDerivAt_id' (0 : ℝ))
    intro he
    rw [he,map_zero] at hv
    exact zero_ne_one hv
  · let D : System := ⟨B,(data τ ρ B).contact,fun _ _ _ => 0,target,weights⟩
    let a : ℝ → V := fun t => (1,z.val,f t)
    have ha : HasDerivAt a (uAxis v) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) z.val).prodMk hf)
    have hq : HasDerivAt (fun _ : ℝ => (0 : Y)) (B (a 0) (uAxis v)) 0 := by
      apply ((D.derivative hs (a 0)).comp_hasDerivAt 0 ha).congr_of_eventuallyEq
      filter_upwards [hm] with t ht
      exact ((D.G_zero_iff (a t)).mpr (hb d e z (g t) ht)).symm
    have he : a 0 = (data τ ρ B).point d e z := by
      change ((1,z.val,path τ ρ d e z (g 0)) : V) = _
      rw [hg0]
      rfl
    rw [he] at hq
    exact hq.unique (hasDerivAt_const (0 : ℝ) (0 : Y))
  · have ht : HasDerivAt (fun _ : ℝ => target d (path τ ρ d 0 z (0,0)))
        (target d v) 0 := by
      apply (lin (target d)).congr_of_eventuallyEq
      exact Eventually.of_forall (fun t => (target_path τ ρ d e z (g t)).symm)
    exact ht.unique (hasDerivAt_const (0 : ℝ) _)

theorem conditions {Δ : ℝ} (ho : ∀ i, Oval.Properties Δ τ i)
    (B : Polar) (hs : ∀ x y, B x y = B y x) (hb : OnOvals τ ρ B)
    (hr : ∀ d e z, Function.Surjective ((data τ ρ B).jac d e z)) :
    (data τ ρ B).Conditions where
  sum_w := sum_weights
  vanish d e z := hb d e z (0,0) (((ho (d,e)).only_zero 0).mpr rfl)
  value d e z := target_path τ ρ d e z (0,0)
  coord := coordinates τ ρ
  rank := hr
  tangent d e z := tangent τ ρ d e z (ho (d,e)) B hs hb

#print axioms tangent
#print axioms conditions
end Closing.Angular.Sample

