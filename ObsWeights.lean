module

public import Ground

@[expose] public section
/-! The contact observation in Sections 2, 9 and 10.
Its two nonzero positions read the horizontal coordinates x and y.
Every coefficient belongs to the field prior to the projection. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar

def lengthC (p : Tuple) := digit p .d - digit p .a
def c₁ (p : Tuple) := (digit p .b - digit p .a) / lengthC p
def c₂ (p : Tuple) := (digit p .c - digit p .a) / lengthC p

def qInv {K : Type} [Field K] (lam : K) (l : Label) := if l = .o then 1 else lam
def pInv {K : Type} [Field K] (lam : K) (l : Label) := if l = .y then 1 else lam

def obsForm {K : Type} [Field K] (x y lam : K) (d : ContactId) (i : Fin 11) : K :=
  if i = 0 then (y-x)*pInv lam d.1 - x*qInv lam d.1
  else if i = 1 then (1-x)*pInv lam d.1 - y*qInv lam d.1
  else 0

def obs (p : Tuple) : ContactId → Fin 11 → ground p :=
  let c := BaseForm.digit (valued p)
  let m := c .d - c .a
  obsForm ((c .b - c .a)/m) ((c .c - c .a)/m) (valued p .lam)

def obsC (p : Tuple) : ContactId → Fin 11 → ℂ :=
  obsForm (c₁ p) (c₂ p) (p .lam)

theorem obs_map (p : Tuple) (d : ContactId) (i : Fin 11) :
    algebraMap (ground p) ℂ (obs p d i) = obsC p d i := by
  simp only [obs,obsC,obsForm,pInv,qInv,c₁,c₂,lengthC,apply_ite (algebraMap (ground p) ℂ),
    map_mul,map_div₀,map_sub,map_one,map_zero,digit_map,val_eq p .lam (by trivial)]

theorem small_obs (p : Tuple) :
    (small p (obs p)).extend ℂ = large p (obsC p) := by
  rw [small_large]
  simp only [obs_map]

section
open MvPolynomial
variable (p : Tuple) (hp : AlgebraicIndependent ℚ p)
include hp

theorem lengthC_ne : lengthC p ≠ 0 := by
  let m : MvPolynomial Param ℚ := -(X .c₀ + X .c₁ + X .c₂) - X .c₀
  have hm (z : Tuple) : aeval z m = lengthC z := by simp [m,lengthC,digit]
  intro h
  have he := hp.eq_zero_of_aeval_eq_zero m (by rw [hm,h])
  have hh := hm (fun _ => 1)
  norm_num [he,lengthC,digit] at hh

/-- Independence of the X₀ and Y₀ observations on the two binary slots. -/
theorem obs_det_ne : c₁ p * (1-c₁ p) - c₂ p * (c₂ p - c₁ p) ≠ 0 := by
  let x : MvPolynomial Param ℚ := X .c₁ - X .c₀
  let y : MvPolynomial Param ℚ := X .c₂ - X .c₀
  let m : MvPolynomial Param ℚ := -(X .c₀ + X .c₁ + X .c₂) - X .c₀
  let D := x*(m-x)-y*(y-x)
  have hD (z : Tuple) : aeval z D =
      (digit z .b-digit z .a)*(lengthC z-(digit z .b-digit z .a)) -
      (digit z .c-digit z .a)*((digit z .c-digit z .a)-(digit z .b-digit z .a)) := by
    simp [D,x,y,m,lengthC,digit]
  intro h
  have he := hp.eq_zero_of_aeval_eq_zero D (by
    rw [hD]
    have hm := lengthC_ne p hp
    unfold c₁ c₂ at h
    field_simp at h
    simpa only [mul_zero] using h)
  let z : Tuple := fun i => if i = .c₁ then 1 else 0
  have hh := hD z
  norm_num [he,lengthC,digit,z] at hh

theorem obsC_ne (d : ContactId) : obsC p d ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [obsC,obsForm] at h₀ h₁
  have hn : pInv (p .lam) d.1 ≠ 0 := by
    unfold pInv
    split
    · exact one_ne_zero
    · exact (hp.transcendental _).ne_zero
  apply (mul_ne_zero (obs_det_ne p hp) hn)
  linear_combination c₁ p*h₁ - c₂ p*h₀

theorem obs_ne (d : ContactId) : obs p d ≠ 0 := by
  intro h
  apply obsC_ne p hp d
  ext i
  rw [←obs_map,h]
  simp

theorem obs_measure_ne (d : ContactId) : (small p (obs p)).pencil.measure d ≠ 0 :=
  (small p (obs p)).hne (obs_ne p hp) d
end

open Matrix in
theorem obs_read (p : Tuple) (d : ContactId) (w : Option (Fin 11) → ℂ) :
    (large p (obsC p)).pencil.measure d ⬝ᵥ w =
      ((c₂ p-c₁ p)*w (some 0)+(1-c₁ p)*w (some 1))*pInv (p .lam) d.1 -
      (c₁ p*w (some 0)+c₂ p*w (some 1))*qInv (p .lam) d.1 := by
  unfold dotProduct
  rw [Fintype.sum_option]
  change 0 * w none + ∑ i, obsC p d i * w (some i) = _
  have hs (i : Fin 11) : obsC p d i * w (some i) =
      (if i = 0 then ((c₂ p-c₁ p)*pInv (p .lam) d.1-c₁ p*qInv (p .lam) d.1)*w (some i)
      else 0) + (if i = 1 then ((1-c₁ p)*pInv (p .lam) d.1-c₂ p*qInv (p .lam) d.1)*w (some i)
      else 0) := by
    by_cases hi : i = 0
    · simp [obsC,obsForm,hi]
    · simp [obsC,obsForm,hi,ite_mul]
  simp only [hs, Finset.sum_add_distrib]
  simp
  ring

#print axioms obs_read
#print axioms lengthC_ne
#print axioms obs_map
#print axioms obs_det_ne
#print axioms obs_ne
#print axioms obs_measure_ne
end C2.Transfer
