module

public import Represent
public import Kernel

@[expose] public section
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar

variable {x : Tuple}

theorem as_sub (p : Tuple) (l : Label) (e : Digit) (h u v : ℂ) (a : Vec) (i : Form) :
    entry (rawD p l e h u v a) i =
     entry (forms (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
       (a₀ p) (a₁ p) (a₂ p) h u v (line (contact p l e) h u v (liftD a) 1)) i -
     entry (forms (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
       (a₀ p) (a₁ p) (a₂ p) h u v (line (contact p l e) h u v (liftD a) (-1))) i := by
  cases i <;> rfl

theorem project_rep (r : Test) (A B : Result ℂ)
    (he : ∀ i, represents x spec (entry A i) (entry B i)) :
    represents x spec (project x r A) (project spec r B) := by
  classical
  have aux (s : Finset Form) : represents x spec
      (∑ i ∈ s, x (.pr r i)*entry A i) (∑ i ∈ s, spec (.pr r i)*entry B i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact rep0
    | @insert i s hs ih =>
      rw [Finset.sum_insert hs,Finset.sum_insert hs]
      exact ((variable_rep _ _ _).mul (he i)).add ih
  exact aux Finset.univ

theorem dot_rep (q : Vec) (hq : repVec x q) (a b : Vec)
    (ha : ∀ i, represents x spec (a i) (b i)) :
    represents x spec (dot (asJ q) a) (dot (asJ q) b) := by
  simp only [dot,asJ]
  have hj0 := hq .h
  have ha0 := ha .h
  have hj1 := hq .u
  have ha1 := ha .u
  have hj2 := hq .v
  have ha2 := ha .v
  have hj3 := hq .x
  have ha3 := ha .x
  have hj4 := hq .y
  have ha4 := ha .y
  have hj5 := hq .X
  have ha5 := ha .X
  have hj6 := hq .Y
  have ha6 := ha .Y
  have hj7 := hq .A
  have ha7 := ha .A
  have hj8 := hq .B
  have ha8 := ha .B
  have hj9 := hq .R
  have ha9 := ha .R
  have hj10 := hq .Z
  have ha10 := ha .Z
  have hj11 := hq .TC
  have ha11 := ha .TC
  have hj12 := hq .TD
  have ha12 := ha .TD
  have hj13 := hq .TA
  have ha13 := ha .TA
  have hj14 := hq .TB
  have ha14 := ha .TB
  have hj15 := hq .TP
  have ha15 := ha .TP
  rep_arith

theorem liftV_rep (p q : Contact ℂ) (h u v : ℂ) (hc : rContact x p q)
    (hh : represents x spec h h) (hu : represents x spec u u)
    (hv : represents x spec v v) (i : Slot) :
    represents x spec (liftV p h u v i) (liftV q h u v i) := by
  obtain ⟨hδ,hν,hx,hy,hc',hd,ha,hb,hP⟩ := hc
  cases i <;> dsimp only [liftV] <;> rep_arith

theorem affine_rep (l : Label) (e : Digit) (i : Part) (t : Data)
    (ht : ∀ j, represents x spec (t j) (t j)) :
    represents x spec (affineEq x l e i t) (affineEq spec l e i t) := by
  have hc := digit_rep (x:=x) e
  have hδ := variable_rep x spec .del
  have h1 := a₁_rep (x:=x)
  have h2 := a₂_rep (x:=x)
  have hp := ht (.aff i false)
  have hq := ht (.aff i true)
  have hx := ht (.var l e .X)
  have hy := ht (.var l e .Y)
  have hz := ht (.var l e .Z)
  have hl := ht (.var l e .TC)
  have hn := ht (.var l e .TD)
  cases i <;> dsimp only [affineEq,scalar,four,liftD,dv] <;> rep_arith

variable (hx : AlgebraicIndependent ℚ x)
include hx

theorem raw_rep (l : Label) (e : Digit) (h u v : ℂ) (a : Vec)
    (hh : represents x spec h h) (hu : represents x spec u u)
    (hv : represents x spec v v) (ha : repVec x a) (i : Form) :
    represents x spec (entry (rawD x l e h u v a) i) (entry (rawD spec l e h u v a) i) := by
  have hc := contact_rep hx l e
  have hδ := (variable_rep x spec .del).inv (show spec .del ≠ 0 from one_ne_zero) hx
  rw [as_sub,as_sub]
  apply represents.sub
  · exact forms_rep hc (line_rep hc (lift_rep ha) hh hu hv rep1) (gRow_rep hx) (fRow_rep hx)
       (gBase_rep hx) (fBase_rep hx) a₀_rep a₁_rep a₂_rep hδ hh hu hv i
  · exact forms_rep hc (line_rep hc (lift_rep ha) hh hu hv rep1.neg) (gRow_rep hx) (fRow_rep hx)
       (gBase_rep hx) (fBase_rep hx) a₀_rep a₁_rep a₂_rep hδ hh hu hv i

theorem row_rep (l : Label) (e : Digit) (r : Test) (h u v : ℂ) (t : Data)
    (hh : represents x spec h h) (hu : represents x spec u u) (hv : represents x spec v v)
    (ht : ∀ j, represents x spec (t j) (t j)) :
    represents x spec (rowEq x l e r h u v t) (rowEq spec l e r h u v t) := by
  unfold rowEq
  refine (rep2.mul ?_).sub ?_
  · exact dot_rep (coeff t r) (fun i => ht _) _ _
      (liftV_rep _ _ _ _ _ (contact_rep hx l e) hh hu hv)
  · exact project_rep r _ _ (raw_rep hx l e h u v (dv t l e) hh hu hv (fun i => ht _))

theorem entry_rep (i : Obs) (j : Idx) :
    represents x spec (system x (Pi.single j 1) i) (system spec (Pi.single j 1) i) := by
  let t : Data := Pi.single j 1
  have ht (s : Idx) : represents x spec (t s) (t s) := by
    simp only [t,Pi.single_apply]
    split <;> first | exact rep0 | exact rep1
  change represents x spec (sys x t i) (sys spec t i)
  cases i with
  | ref s => exact ht (.var .o .a s)
  | vert l e c => exact ht (.var l e (clk c))
  | aff l e i => exact affine_rep l e i t ht
  | row l e r c =>
    cases c with
    | h => exact row_rep hx l e r 1 0 0 t rep1 rep0 rep0 ht
    | u => exact row_rep hx l e r 0 1 0 t rep0 rep1 rep0 ht
    | v => exact row_rep hx l e r 0 0 1 t rep0 rep0 rep1 ht

/-- The actual generic system with the translation fixed at type zero
and the first digit has trivial kernel. -/
theorem generic_kernel (t : Data) (hs : system x t = 0) : t=0 :=
  transfer hx (system x) (system spec) (entry_rep hx) spec_kernel t hs

#print axioms generic_kernel
end C2.Transfer

