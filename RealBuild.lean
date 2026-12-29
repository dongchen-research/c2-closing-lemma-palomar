module

public import RealData

@[expose] public section
/-! Construct the real angular system by solving the contact rows from rank. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular
open Closing.Analytic.Polar (Lift tangent concrete_kernel_finite)

def tangentVec (l : Label) (u : ℝ) : Lift ℂ := tangent 1 u (tanR l) (tanS l) 1

theorem tangentVec_real (l : Label) (u : ℝ) (i : Slot) :
    star (fromLift (tangentVec l u) i) = fromLift (tangentVec l u) i := by
  have hr : star (tanR l) = tanR l := by cases l <;> simp [tanR,Lab]
  have hs : star (tanS l) = tanS l := by cases l <;> simp [tanS,Lab]
  have hu : star (u:ℂ) = (u:ℂ) := by simp
  cases i <;> simp only [fromLift,tangentVec,Closing.Analytic.Polar.tangent,star_zero,star_mul',star_one,hu,hr,hs]

theorem tangentVec_ne (l : Label) (u : ℝ) : fromLift (tangentVec l u) ≠ 0 := by
  intro h
  have r := congrFun h .A
  have s := congrFun h .B
  simp only [fromLift,tangentVec,Closing.Analytic.Polar.tangent,Pi.zero_apply,one_mul] at r s
  exact tan_ne l (by simp [r,s])

theorem tangentVec_kernel (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (d : ContactId) (u v : ℝ) : vertD p d u v (tangentVec d.1 u) = 0 := by
  obtain ⟨l,e⟩ := d
  have h := (concrete_kernel_finite (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
    (by norm_num) (genericAt p hp l e) (shapeAt p hp l e) (a₀ p) (a₁ p) (a₂ p) u v
    (tangentVec l u) (by cases l <;> norm_num [contact,Lab])
    (by cases l <;> norm_num [contact,Lab]) rfl (tuple_simple p hp e)).mpr
      ⟨1,by rw [shapeAt_r,shapeAt_s]; rfl⟩
  funext r
  simp only [vertD,h,project_eq,map_zero,Pi.zero_apply,zero_div]

variable (p : Tuple) (hp : AlgebraicIndependent ℚ p) (hr : ∀ i, star (p i) = p i)

include hp hr in
theorem tangent_solve (i : Fin 3) (j : Fin 4) (z : Direction) :
    ∃ a : U, a ≠ 0 ∧ (realPolar p (atPoint p i j z)).comp uAxis a = 0 ∧
      atTarget p i a = 0 := by
  obtain ⟨l,rfl⟩ := labelEquiv.surjective i
  obtain ⟨e,rfl⟩ := digitEquiv.surjective j
  let x := tangentVec l (z.val 0)
  let a := (realInput (fromLift x)).2.2
  have he : vertical a = fromLift x := by
    have hc (k : Clock) : fromLift x (clk k) = 0 := by cases k <;> rfl
    exact (congrArg embed (realInput_vertical (fromLift x) hc)).trans
      (embed_realInput _ (tangentVec_real l _))
  refine ⟨a,?_,?_,?_⟩
  · intro ha
    apply tangentVec_ne l (z.val 0)
    change fromLift x = 0
    rw [←he,ha]
    funext s; cases s <;> simp [vertical,embed,writeSlots]
  · rw [LinearMap.comp_apply,realPolar_apply,embed_atPoint p hr (l,e),←vertical,he,contact_lift]
    change realOut (vertD p (l,e) _ _ (tangentVec l _)) = 0
    rw [tangentVec_kernel p hp]
    funext r; rfl
  · apply Complex.ofReal_injective
    rw [atTarget_eq p hr (l,e),he,fromLift_inverse]
    simp [observation,x,tangentVec,Closing.Analytic.Polar.tangent]

def realSystem (hp : AlgebraicIndependent ℚ p) (hr : ∀ i, star (p i) = p i)
    (rank : FullRank p) (w : Fin 4 → ℝ) : System where
  B := realPolar p
  contact i j z := (atPoint p i j z).2.2
  L i j z := Row.solve ((realPolar p (atPoint p i j z)).comp uAxis)
     (atTarget p i) (rank i j z) (tangent_solve p hp hr i j z)
  target := atTarget p
  w := w

variable (rank : FullRank p) (w : Fin 4 → ℝ)
theorem realSystem_A (i : Fin 3) (j : Fin 4) (z : Direction) :
    (realSystem p hp hr rank w).A i j z = atPoint p i j z := rfl

theorem realSystem_eq (hw : ∀ j, w j ≠ 0) (hs : ∑ j, w j = 0) :
    Realization p (realSystem p hp hr rank w) where
  real := hr
  polar := rfl
  points := embed_atPoint p hr
  target := atTarget_eq p hr
  onto := rank
  solve i j z a := Row.solve_apply _ _ (rank i j z) (tangent_solve p hp hr i j z) a
  weight_ne := hw
  weight_sum := hs

theorem realSystem_regular (hw : ∀ j, w j ≠ 0) (hs : ∑ j, w j = 0)
    {Z : Type} [TopologicalSpace Z] (f : Z → Direction) (hf : Continuous f) :
    (realSystem p hp hr rank w).Regular f := by
  have h := realSystem_eq p hp hr rank w hw hs
  exact System.regular_of_rank _ (h.contacts hp) h.onto f
    (fun i j => (atPoint_continuous p i j).comp hf)

theorem realSystem_rigidity (hw : ∀ j, w j ≠ 0) (hs : ∑ j, w j = 0) :
    (realSystem p hp hr rank w).Rigidity := (realSystem_eq p hp hr rank w hw hs).rigidity hp

#print axioms realSystem_rigidity
#print axioms realSystem_regular
end C2.Transfer
