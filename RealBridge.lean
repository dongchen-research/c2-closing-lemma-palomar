module

public import RealSignal

@[expose] public section
/-! The real angular response is the restriction of the complex one.
This identifies the polynomial appearing in Section 10 with the same
bilinear form and contact rows as those used in the dynamical argument. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular
open Closing.Analytic.Polar (Lift)

def vertical (c : U) := embed (uAxis c)

theorem vertical_clock (c : U) (k : Clock) : vertical c (clk k) = 0 := by
  cases k <;> simp [vertical,embed,clk,writeSlots,uAxis]

theorem vertical_span (x : Lift ℂ) :
    ∃ a b : U, fromLift x = vertical a + Complex.I • vertical b := by
  have h : ∀ k, fromLift x (clk k) = 0 := by intro k; cases k <;> rfl
  have hi : uAxis (imagInput (fromLift x)).2.2 = imagInput (fromLift x) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 0 = (0:ℂ).im; rfl
    · funext i; fin_cases i <;> rfl
  refine ⟨(realInput (fromLift x)).2.2,(imagInput (fromLift x)).2.2,?_⟩
  unfold vertical
  rw [realInput_vertical _ h,hi,embed_split]

structure Realization (p : Tuple) (D : System) : Prop where
  real : ∀ i, star (p i) = p i
  polar : D.B = realPolar p
  points : ∀ d : ContactId, ∀ z : Direction,
    embed (D.A (labelEquiv d.1) (digitEquiv d.2) z) = contactPoint p d (z.val 0) (z.val 1)
  target : ∀ d : ContactId, ∀ a : U,
    (D.target (labelEquiv d.1) a : ℂ) = observation p d (liftD (vertical a))
  onto : ∀ i j z, Function.Surjective ((D.B (D.A i j z)).comp uAxis)
  solve : ∀ i j z a, D.L i j z (D.B (D.A i j z) (uAxis a)) = D.target i a
  weight_ne : ∀ j, D.w j ≠ 0
  weight_sum : ∑ j, D.w j = 0

namespace Realization
variable {p : Tuple} {D : System} (H : Realization p D)
include H

theorem complex_jac (d : ContactId) (u v : ℝ) (h : u^2+v^2=1) (x : Lift ℂ) (a b : U)
    (hx : fromLift x = vertical a + Complex.I • vertical b) :
    let A := D.A (labelEquiv d.1) (digitEquiv d.2) ⟨![u,v],h⟩
    vertD p d u v x = embedOut (D.B A (uAxis a)) + Complex.I • embedOut (D.B A (uAxis b)) := by
  dsimp only
  rw [H.polar,realPolar_embed p H.real,realPolar_embed p H.real,H.points,←contact_lift,hx,diffG_add]
  funext r
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diffG_scale]
  rfl

theorem complex_onto (d : ContactId) (u v : ℝ) (h : u^2+v^2=1) :
    Function.Surjective (vertD p d u v) := by
  intro y
  let z : Direction := ⟨![u,v],h⟩
  let A := D.A (labelEquiv d.1) (digitEquiv d.2) z
  obtain ⟨a,ha⟩ := H.onto (labelEquiv d.1) (digitEquiv d.2) z (realOut y)
  obtain ⟨b,hb⟩ := H.onto (labelEquiv d.1) (digitEquiv d.2) z (imagOut y)
  change D.B A (uAxis a) = _ at ha
  change D.B A (uAxis b) = _ at hb
  let w := vertical a + Complex.I • vertical b
  have hw : fromLift (liftD w) = w := by
    funext i
    cases i <;> simp [w,fromLift,liftD,vertical,embed,uAxis,writeSlots]
  refine ⟨liftD w,?_⟩
  rw [H.complex_jac d u v h _ a b hw]
  exact (congrArg₂ (fun s t => embedOut s + Complex.I • embedOut t) ha hb).trans (splitOut y)

theorem dual_rows : DualRows p (complexRows D) := by
  intro d u v h
  refine ⟨H.complex_onto d u v h,?_⟩
  intro x
  obtain ⟨a,b,hx⟩ := vertical_span x
  rw [H.complex_jac d u v h x a b hx,complexRows_apply D d u v h,H.solve,H.solve,
      H.target d,H.target d,←fromLift_inverse x,hx]
  simp only [observation,liftD,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem value (J : ErrorMap) (d : ContactId) (u v : ℝ) (h : u^2+v^2=1) :
    valueJ p (complexJ J) d u v =
    embedOut (J (D.A (labelEquiv d.1) (digitEquiv d.2) ⟨![u,v],h⟩)) := by
  funext r
  rw [←complexJ_embed,H.points]
  rfl

theorem response_eq (J : ErrorMap) (u v : ℝ) (h : u^2+v^2=1) :
    response p (fun d => complexWeight D d.2) (complexRows D) (complexJ J) u v =
    (D.response J ⟨![u,v],h⟩ : ℂ) := by
  let z : Direction := ⟨![u,v],h⟩
  change _ = ((∑ e, D.w e * ∑ i, D.L i e z (J (D.A i e z)) : ℝ) : ℂ)
  unfold response
  simp only [H.value J _ u v h,complexRows_embed _ _ _ _ h,complexWeight,
    Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Fintype.sum_equiv digitEquiv
  intro e
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv labelEquiv _ _ (fun _ => rfl)

theorem rigidity (hp : AlgebraicIndependent ℚ p) : D.Rigidity := by
  intro J s hs
  have h (u v : ℝ) (hu : u^2+v^2=1) :
      response p (fun d => complexWeight D d.2) (complexRows D) (complexJ J) u v = (s:ℂ) := by
    rw [H.response_eq J u v hu,hs]
  obtain ⟨⟨z,hz,hr,ht⟩,_⟩ :=
    (section_ten p hp H.real (complexWeight D)
      (fun i => Complex.ofReal_ne_zero.mpr (H.weight_ne (digitEquiv i)))
      (complexWeight_sum D H.weight_sum) (complexRows D) H.dual_rows
      (complexJ J) (complexJ_real J) s).mp h
  refine ⟨(realInput z).2.2,?_⟩
  apply LinearMap.ext
  intro a
  change D.B a (uAxis (realInput z).2.2) = J a
  rw [H.polar,realPolar_apply,realInput_vertical z hz,embed_realInput z hr]
  have e : diffG p (embed a) z = embedOut (J a) := by
    funext r
    rw [diffG_vert p _ _ hz,←ht,complexJ_embed]
  rw [e,realOut_embed]

end Realization
#print axioms Realization.rigidity
end C2.Transfer
