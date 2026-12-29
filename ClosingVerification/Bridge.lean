module

public import ClosingVerification.SampleData
public import ClosingVerification.GeometryTheorem

@[expose] public section
/-! Transfer contact rank, symmetry, and the clock estimates to the angular system. -/
noncomputable section
namespace Closing.Angular.Sample
open Homogeneous Geometry

abbrev OutputEquiv := Y ≃L[ℝ] Out

/-- Change the two finite coordinate spaces to Euclidean norms. -/
def inCoordinates (B : Polar) (e : OutputEquiv) (s : Concrete.V) : Out :=
  let a : V := (s.1, s.2.1.ofLp, s.2.2.ofLp)
  e ((2:ℝ)⁻¹ • B a a)

theorem coord_zero (B : Polar) (e : OutputEquiv) (h : ℝ) (z : Clock) (w : U) :
    inCoordinates B e (h,WithLp.toLp 2 z,WithLp.toLp 2 w) = 0 ↔
      B (h,z,w) (h,z,w) = 0 := by
  simp [inCoordinates]

theorem unit (z : Direction) : ‖(WithLp.toLp 2 z.val : Concrete.Z)‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z.val : Concrete.Z)
  rw [Fin.sum_univ_two] at h
  have he : ‖(WithLp.toLp 2 z.val : Concrete.Z)‖^2 = 1 := h.trans z.property
  nlinarith [norm_nonneg (WithLp.toLp 2 z.val : Concrete.Z)]

variable [des : Design] [fig : OvalData]
variable {Δ τ ρ : ℝ} {B : Polar} {e : OutputEquiv}

theorem on_ovals (hg : Geometric Δ τ ρ (inCoordinates B e)) : OnOvals τ ρ B := by
  intro d i z y hy
  apply (coord_zero B e _ _ _).mp
  exact (hg.exact_fiber _ (unit z) _).mpr ⟨(d,i),y,hy,rfl⟩

def forgetNorm : Concrete.U →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.ofLp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem contact_rank (hg : Geometric Δ τ ρ (inCoordinates B e))
    (hs : ∀ x y, B x y = B y x) (d : Fin 3) (i : Fin 4) (z : Direction) :
    Function.Surjective ((data τ ρ B).jac d i z) := by
  let D : System := ⟨B,(data τ ρ B).contact,fun _ _ _ => 0,target,weights⟩
  let L := (LinearMap.toContinuousLinearMap uAxis).comp forgetNorm
  let x : Concrete.U := WithLp.toLp 2 (path τ ρ d i z (0,0))
  let a : Concrete.U → V := fun w => (1,z.val,w.ofLp)
  have ha : HasFDerivAt a L x := by
    have he : a = fun w => ((1,z.val,0) : V) + L w := by
      funext w
      change (1,z.val,w.ofLp) = ((1,z.val,0) : V) + (0,0,w.ofLp)
      simp
    rw [he]
    exact L.hasFDerivAt.const_add _
  have hd := e.toContinuousLinearMap.hasFDerivAt.comp x ((D.derivative hs (a x)).comp x ha)
  have hz : inCoordinates B e (1,WithLp.toLp 2 z.val,x) = 0 :=
    (coord_zero B e 1 z.val _).mpr (on_ovals hg d i z (0,0)
      (((hg.ovals (d,i)).only_zero 0).mpr rfl))
  have hr := hg.rank _ (unit z) x hz
  intro v
  obtain ⟨w,hw⟩ := hr (e v)
  refine ⟨w.ofLp, e.injective ?_⟩
  change fderiv ℝ (e.toContinuousLinearMap ∘ D.G ∘ a) x w = e v at hw
  rw [hd.fderiv] at hw
  exact hw

theorem contact_conditions (hg : Geometric Δ τ ρ (inCoordinates B e))
    (hs : ∀ x y, B x y = B y x) : (data τ ρ B).Conditions :=
  conditions τ ρ hg.ovals B hs (on_ovals hg) (contact_rank hg hs)

def solved (hg : Geometric Δ τ ρ (inCoordinates B e)) (hs : ∀ x y, B x y = B y x) :=
  (data τ ρ B).complete (contact_conditions hg hs)

theorem axis (hg : Geometric Δ τ ρ (inCoordinates B e)) (hs : ∀ x y, B x y = B y x) :
    (solved hg hs).NoAxis := by
  obtain ⟨C,_,hc⟩ := hg.bounds
  intro h w hz
  have hzero := (coord_zero B e h 0 w).mpr (((solved hg hs).G_zero_iff _).mp hz)
  have hb := (hc _ hzero).1
  have hh := hb.2
  change |‖(WithLp.toLp 2 (0:Clock) : Concrete.Z)‖^2 - h^2| ≤ h^2 / 10 at hh
  have he : (WithLp.toLp 2 (0:Clock) : Concrete.Z) = 0 := rfl
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,abs_neg,abs_of_nonneg (sq_nonneg h)] at hh
  have ht : h = 0 := by nlinarith [sq_nonneg h]
  refine ⟨ht,?_⟩
  have hu : ‖(WithLp.toLp 2 w : Concrete.U)‖ ≤ C * |h| := hb.1
  rw [ht,abs_zero,mul_zero] at hu
  exact congrArg (fun x : Concrete.U => x.ofLp)
    (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))

#print axioms contact_conditions
#print axioms axis
end Closing.Angular.Sample
