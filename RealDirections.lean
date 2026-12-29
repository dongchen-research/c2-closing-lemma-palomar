module

public import Bridge
public import SepFamily
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Real direction witnesses of the response give an infinite set of exact
solutions of the clock pencil over the complex numbers. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

def realU (t : ℝ) : ℂ := Complex.ofReal ((1-t^2)/(1+t^2))
def realV (t : ℝ) : ℂ := Complex.ofReal ((2*t)/(1+t^2))

theorem real_circle (t : ℝ) : (realU t)^2+(realV t)^2=1 := by
  have hn : 1+t^2 ≠ 0 := by positivity
  have he : ((1-t^2)/(1+t^2))^2+((2*t)/(1+t^2))^2=1 := by
    field_simp
    ring
  unfold realU realV
  exact_mod_cast he

theorem clear_clock (t : ℝ) :
    (1+(t:ℂ)^2) * realU t = 1-(t:ℂ)^2 ∧
    (1+(t:ℂ)^2) * realV t = 2*(t:ℂ) := by
  have hn : 1+t^2 ≠ 0 := by positivity
  unfold realU realV
  have h1 : (1+t^2)*((1-t^2)/(1+t^2)) = 1-t^2 := mul_div_cancel₀ _ hn
  have h2 : (1+t^2)*((2*t)/(1+t^2)) = 2*t := mul_div_cancel₀ _ hn
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

def RealInputs (p : Tuple) (A : Family ContactId ℂ) (w : ContactId → ℂ) (J : Test → Vec) (s : ℂ) :=
  ∀ t : ℝ, ∃ x : ContactId → Lift ℂ,
    (∑ d, w d * (A.obs d 0 * (x d).x + A.obs d 1 * (x d).y)) = s ∧
    ∀ l e r, 2*dot (asJ (J r)) (liftV (contact p l e) 1 (realU t) (realV t)) =
      project p r (derivative (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) 1 (realU t) (realV t) (x (l,e)))

theorem measure_xy (A : Family ContactId ℂ)
    (obs : ∀ d i, i ≠ 0 → i ≠ 1 → A.obs d i = 0)
    (d : ContactId) (x : Fin 11 → ℂ) (e : ℂ) :
    (A.pencil.measure d ⬝ᵥ (Option.elim · e x)) =
      A.obs d 0*x 0 + A.obs d 1*x 1 := by
  rw [dotProduct,Fintype.sum_option]
  simp only [Pencil.measure,Family.pencil,Option.elim_none,Option.elim_some,zero_mul,zero_add]
  have he : ∑ i, A.obs d i*x i = ∑ i ∈ ({0,1} : Finset (Fin 11)), A.obs d i*x i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [obs d i hi.1 hi.2,zero_mul]
  rw [he]
  simp

theorem normalized_signal (p : Tuple) (J : Test → Vec) (t : ℝ) (d : ContactId)
    (x : Lift ℂ)
    (h : ∀ r, 2*dot (asJ (J r)) (liftV (contact p d.1 d.2) 1 (realU t) (realV t)) =
      project p r (derivative (contact p d.1 d.2) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) 1 (realU t) (realV t) x)) :
    project12 (matrixP p) (derivative (contact p d.1 d.2) (gRow p) (fRow p)
      (gBase p) (fBase p) (a₀ p) (a₁ p) (a₂ p)
      (1+(t:ℂ)^2) (1-(t:ℂ)^2) (2*(t:ℂ)) x) =
    (fun r => (signal3 p J d r).at3 (1+(t:ℂ)^2) (1-(t:ℂ)^2) (2*(t:ℂ))) := by
  have hs := scale_derivative (contact p d.1 d.2) (gRow p) (fRow p) (gBase p) (fBase p)
    (a₀ p) (a₁ p) (a₂ p) 1 (realU t) (realV t) (1+(t:ℂ)^2) x
  rw [mul_one,(clear_clock t).1,(clear_clock t).2] at hs
  rw [hs,map_smul]
  funext r
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←project_symm,←h,← signal3_at]
  rw [← (clear_clock t).1,← (clear_clock t).2]
  unfold Lin3.at3
  ring

theorem infinite_directions (p : Tuple) (A : Family ContactId ℂ)
    (w : ContactId → ℂ) (J : Test → Vec) (s : ℂ)
    (htan : A.Tangential)
    (hne : ∀ d, (A.r d)^2 + (A.s d)^2 ≠ 0)
    (obs : ∀ d i, i ≠ 0 → i ≠ 1 → A.obs d i = 0)
    (hd : ∀ d h u v z, A.deriv d h u v z =
      derivative (contact p d.1 d.2) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) h u v z)
    (hin : RealInputs p A w J s) :
    {t | A.Represents w (signal3 p J) s t (matrixP p)}.Infinite := by
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  obtain ⟨x,hx,hj⟩ := hin t
  choose y a b hy using fun d => coords_onto (A.r d) (A.s d) (hne d) (x d)
  refine ⟨fun d i => Option.elim i ((1+(t:ℂ)^2)*b d - (1-(t:ℂ)^2)*a d) (y d),?_,?_⟩
  · rw [←hx]
    apply Finset.sum_congr rfl
    intro d _
    rw [measure_xy A obs,←hy d]
    rfl
  · intro d
    rw [←htan d, hy d, hd]
    exact normalized_signal p J t d (x d) (hj d.1 d.2)

#print axioms infinite_directions
end C2.Transfer
