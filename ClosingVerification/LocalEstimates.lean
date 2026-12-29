module

public import ClosingVerification.LocalMaps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniformity of the physical-coordinate inverse as r decreases to
zero, and the two scalar readings on every prescribed oval. -/
noncomputable section
open Set
namespace Closing.Local
open Angular
open DigitsReal (digit width)

theorem inverse_joint : Continuous (fun x : ↥(Iic (1/2:ℝ)) × Physical =>
    inverse x.1.val x.2) := by
  have hD (x : ↥(Iic (1/2:ℝ)) × Physical) : det x.1.val ≠ 0 :=
    (determinant_neg x.1.property).ne
  have hd (x : ↥(Iic (1/2:ℝ)) × Physical) : 1-x.1.val ≠ 0 := by
    have h : x.1.val ≤ 1/2 := x.1.property
    linarith
  have hdet : Continuous det := by unfold det a b c d; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have ht : Continuous d := by unfold d; fun_prop
  unfold inverse
  dsimp only
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
      simp only [cons_head,solve,restX,restY,Quadrics.M₁,Quadrics.M₂,tail]
      fun_prop (disch := first | apply hd | apply hD | norm_num)
  | succ i =>
      cases i using Fin.cases with
      | zero =>
          simp only [cons_succ,cons_head,solve,restX,restY,Quadrics.M₁,Quadrics.M₂,tail]
          fun_prop (disch := first | apply hd | apply hD | norm_num)
      | succ i =>
          simp only [cons_succ,tail]
          fun_prop

/-- One compact box in the lifted coordinates works for all r from
zero to 1/2 and every point of the given compact physical box. -/
theorem inverse_box {K : Set Physical} (hk : IsCompact K) :
    ∃ L : Set V, IsCompact L ∧ ∀ r ∈ Icc (0:ℝ) (1/2), ∀ p ∈ K, inverse r p ∈ L := by
  let i : ↥(Icc (0:ℝ) (1/2)) × Physical → ↥(Iic (1/2:ℝ)) × Physical :=
    fun a => (⟨a.1.val,a.1.property.2⟩,a.2)
  have hi : Continuous i := by unfold i; fun_prop
  have h0 := ((isCompact_univ (X := ↥(Icc (0:ℝ) (1/2)))).prod hk).image
    (inverse_joint.comp hi)
  exact ⟨_,h0,fun r hr p hp => ⟨(⟨r,hr⟩,p),⟨mem_univ _,hp⟩,rfl⟩⟩

def point (τ ρ : ℝ) (d : Fin 3) (e : Fin 4) (z : Direction) (y : Oval.Plane) : V :=
  (1,z.val,Sample.path τ ρ d e z y)

theorem observations (τ ρ : ℝ) (d : Fin 3) (e : Fin 4) (z : Direction) (y : Oval.Plane) :
    let p := point τ ρ d e z y
    X₀ p = digit d.castSucc ∧ Y₀ p = digit d.succ ∧
    X₁ p = width d.castSucc * (digit e+y.1) ∧
    Y₁ p = width d.succ * (digit e+y.1) + y.2 := by
  let w := Sample.path τ ρ d e z y
  have h := fig.observations τ ρ (z.val 0) (z.val 1) (d,e) y
  have hx : w 0 = (if d = 1 then 1 else 0) := h.1
  have hy : w 1 = (if d = 2 then 1 else 0) := h.2.1
  have ha : 1+(Quadrics.lam-1)*(w 0+w 1) = width d.castSucc := by
    rw [hx,hy]
    fin_cases d <;> norm_num [Quadrics.lam,width] <;> ring
  have hb : Quadrics.lam*1 - (Quadrics.lam-1)*w 1 = width d.succ := by
    rw [hy]
    fin_cases d <;> norm_num [Quadrics.lam,width,Fin.succ] <;> ring
  change digit 1*w 0+digit 2*w 1 = _ ∧
    digit 1*1+(digit 2-digit 1)*w 0+(1-digit 1)*w 1 = _ ∧
    Quadrics.M₁ (w 4) (w 5) + Quadrics.mid*(1+(Quadrics.lam-1)*(w 0+w 1)) = _ ∧
    Quadrics.M₂ (w 4) (w 5) + Quadrics.mid*(Quadrics.lam*1-(Quadrics.lam-1)*w 1) = _
  rw [ha,hb,hx,hy]
  refine ⟨?_,?_,h.2.2.1,h.2.2.2⟩ <;> fin_cases d <;>
    norm_num [digit,Fin.succ,Fin.castSucc] <;> ring

theorem physical_oval {r Δ τ ρ : ℝ} {B : Sample.Polar} {e : Sample.OutputEquiv}
    (hr : r ≤ 1/2) (hg : Geometric Δ τ ρ (Sample.inCoordinates B e))
    (d : Fin 3) (i : Fin 4) (z : Direction) (y : Oval.Plane)
    (hy : y ∈ Oval.component τ (d,i)) :
    let q := physical r (point τ ρ d i z y)
    Gph B r q = 0 ∧
    1-q.2.2.1 = (1-r)*(digit d.castSucc+r*(width d.castSucc*(digit i+y.1))) ∧
    q.2.2.2 0 = (1-r)*(digit d.succ+r*(width d.succ*(digit i+y.1)+y.2)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := observations τ ρ d i z y
  refine ⟨?_,?_,?_⟩
  · unfold Gph
    rw [inverse_physical hr _]
    have ho := Sample.on_ovals hg d i z y hy
    exact (congrArg (fun u : Y => (2:ℝ)⁻¹ • u) ho).trans (smul_zero _)
  · simp only [physical,h₁,h₃,show (point τ ρ d i z y).1 = 1 by rfl,sub_sub_cancel]
  · simp only [physical,cons_head,h₂,h₄]

#print axioms inverse_box
#print axioms physical_oval
end Closing.Local

