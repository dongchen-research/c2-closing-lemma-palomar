module

public import Mathlib.Tactic.FieldSimp
public import Section10Clock
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Closing.Analytic.Polar
variable {K : Type*} [Field K]
abbrev Base11 (K : Type*) := Fin 11 → K
def coords (r s : K) (x : Base11 K) (a b : K) : Lift K :=
  ⟨x 0,x 1,x 2,x 3,r*a-s*x 4,s*a+r*x 4,x 5,x 6,x 7,x 8,
     r*b-s*x 9,s*b+r*x 9,x 10⟩

theorem coords_onto (r s : K) (hne : r^2+s^2 ≠ 0) (v : Lift K) :
    ∃ x a b, coords r s x a b = v := by
  let d := r^2+s^2
  refine ⟨![v.x,v.y,v.X,v.Y,(r*v.b-s*v.a)/d,v.R,v.Z,v.C,v.D,(r*v.n-s*v.l)/d,v.T],
     (r*v.a+s*v.b)/d,(r*v.l+s*v.n)/d,?_⟩
  cases v
  simp [coords,d]
  repeat' apply And.intro
  all_goals field_simp; ring

theorem coords_tangent {r s : K} (hne : r^2+s^2 ≠ 0) {h u : K}
    {x : Base11 K} {a b t : K}
    (ht : coords r s x a b = tangent h u r s t) :
    x=0 ∧ a=h*t ∧ b=u*t := by
  simp only [coords,tangent,Lift.mk.injEq] at ht
  obtain ⟨e0,e1,e2,e3,ea,eb,e5,e6,e7,e8,el,en,e10⟩ := ht
  have e4 : x 4 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hne
    linear_combination r*eb - s*ea
  have e9 : x 9 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hne
    linear_combination r*en - s*el
  refine ⟨?_,?_,?_⟩
  · funext i; fin_cases i <;> simp_all
  · apply mul_left_cancel₀ hne
    linear_combination r*ea+s*eb
  · apply mul_left_cancel₀ hne
    linear_combination r*el+s*en

theorem coords_mix (r s : K) (x y : Base11 K) (u : K) :
    coords r s (x+u • y) 0 0 = mix (coords r s x 0 0) (coords r s y 0 0) u := by
  simp [coords,mix]
  repeat' apply And.intro
  all_goals ring

theorem coords_tangents (r s : K) (x : Base11 K) (a b : K) :
    coords r s x a b =
    mix (mix (coords r s x 0 0) (tangent 1 0 r s 1) a) (tangent 0 1 r s 1) b := by
  simp [coords,tangent,mix]
  repeat' apply And.intro
  all_goals ring

theorem coords_mix_zero (r s : K) (x : Base11 K) (t : K) :
    coords r s (t • x) 0 0 = mix (coords r s 0 0 0) (coords r s x 0 0) t := by
  simpa using coords_mix r s 0 x t

#print axioms coords_onto
#print axioms coords_tangent
end Closing.Analytic.Polar
