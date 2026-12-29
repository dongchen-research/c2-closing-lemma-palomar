module

public import Entries

@[expose] public section
/-! Removing the choice of the reference translation. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar

def allD (p : Tuple) (w a : Vec) :=
  let F := forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p)
    (a₀ p) (a₁ p) (a₂ p) (a .h) (a .u) (a .v)
  F (mix (liftD a) (liftD w) 1)-F (mix (liftD a) (liftD w) (-1))

theorem at_contact (p : Tuple) (l : Label) (e : Digit) (h u v : ℂ) (w : Vec) :
    allD p w (liftV (contact p l e) h u v) = rawD p l e h u v w := by
  let q := contact p l e
  let a := liftV q h u v
  have he (z : ℂ) : mix (liftD a) (liftD w) z = line q h u v (liftD w) z := rfl
  have hg (b : Lift ℂ) :
      forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) h u v b =
      forms q (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) h u v b :=
    global_rows _ _ _ _ _ rfl rfl _ _ _ _ _ _ _
  change forms (contact p .o .a) _ _ _ _ _ _ _ h u v (mix (liftD a) (liftD w) 1) -
    forms (contact p .o .a) _ _ _ _ _ _ _ h u v (mix (liftD a) (liftD w) (-1)) = _
  rw [he,he,hg,hg]
  rfl

set_option maxHeartbeats 12000000 in
theorem allD_mix (p : Tuple) (w a b : Vec) (t : ℂ) :
    allD p w (a+t • b) = allD p w a + t • allD p w b := by
  unfold allD
  generalize contact p .o .a = c
  generalize gRow p = g
  generalize fRow p = f
  generalize gBase p = v₁
  generalize fBase p = v₂
  generalize a₀ p = r
  generalize a₁ p = s
  generalize a₂ p = y
  dsimp only [forms,output,liftD,mix,aux,Wa,V,Closing.Analytic.Polar.Xi,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Pi.add_apply,Pi.smul_apply,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,Prod.mk.injEq,
    smul_eq_mul,div_eq_mul_inv,one_mul,neg_one_mul]
  repeat' apply And.intro
  all_goals ring

def transRow (p : Tuple) (r : Test) (w a : Vec) := project p r (allD p w a)/2

theorem trans_mix (p : Tuple) (r : Test) (w a b : Vec) (t : ℂ) :
    transRow p r w (a+t • b) = transRow p r w a + t * transRow p r w b := by
  simp only [transRow,allD_mix,project_mix]
  ring

def transLin (p : Tuple) (r : Test) (w : Vec) : Vec →ₗ[ℂ] ℂ where
  toFun := transRow p r w
  map_add' := by intro x y; simpa using trans_mix p r w x y 1
  map_smul' := by
    intro t y
    have hz : transRow p r w 0 = 0 := by
      have h := trans_mix p r w 0 0 1
      simp only [smul_zero,zero_add,one_mul] at h
      exact left_eq_add.mp h
    simpa only [zero_add,hz,RingHom.id_apply,smul_eq_mul] using trans_mix p r w 0 y t

def dual (L : Vec →ₗ[ℂ] ℂ) : Vec := fun i => L (Pi.single i 1)

theorem dual_row (L : Vec →ₗ[ℂ] ℂ) (a : Vec) : dot (asJ (dual L)) a = L a := by
  have he : a =
    a .h • Pi.single .h 1 +
    a .u • Pi.single .u 1 +
    a .v • Pi.single .v 1 +
    a .x • Pi.single .x 1 +
    a .y • Pi.single .y 1 +
    a .X • Pi.single .X 1 +
    a .Y • Pi.single .Y 1 +
    a .A • Pi.single .A 1 +
    a .B • Pi.single .B 1 +
    a .R • Pi.single .R 1 +
    a .Z • Pi.single .Z 1 +
    a .TC • Pi.single .TC 1 +
    a .TD • Pi.single .TD 1 +
    a .TA • Pi.single .TA 1 +
    a .TB • Pi.single .TB 1 +
    a .TP • Pi.single .TP 1 := by
    funext i
    cases i <;> simp
  conv_rhs => rw [he]
  simp only [dot,asJ,dual,map_add,map_smul,smul_eq_mul]
  ring

def affData (p : Tuple) (w : Vec) (i : Part) (b : Bool) : ℂ :=
  let F := fun m => scalar (four (p .del) (a₁ p) (a₂ p) m (liftD w)) i
  if b then F 1-F 0 else F 0

def translatedData (p : Tuple) (w : Vec) : Data
  | .var _ _ s => w s
  | .J r s => dual (transLin p r w) s
  | .aff i b => affData p w i b

theorem trans_aff (p : Tuple) (w : Vec) (l : Label) (e : Digit) (i : Part) :
    affineEq p l e i (translatedData p w)=0 := by
  cases i <;> simp only [affineEq,dv,translatedData,affData,scalar,four,liftD,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem trans_row (p : Tuple) (w : Vec) (l : Label) (e : Digit) (r : Test) (h u v : ℂ) :
    rowEq p l e r h u v (translatedData p w)=0 := by
  change 2*dot (asJ (dual (transLin p r w))) _ - project p r (rawD p l e h u v w) = 0
  rw [dual_row]
  change 2*transRow p r w _ - _ = 0
  rw [transRow,at_contact]
  ring

/-- The augmented system before imposing the auxiliary choice of origin. -/
structure Solution (p : Tuple) (t : Data) : Prop where
  clocks : ∀ l e c, dv t l e (clk c) = 0
  affine : ∀ l e i, affineEq p l e i t = 0
  rows : ∀ l e r h u v, rowEq p l e r h u v t = 0

theorem generic_compatibility {p : Tuple} (hx : AlgebraicIndependent ℚ p)
    {t : Data} (h : Solution p t) : t = translatedData p (dv t .o .a) := by
  let w := dv t .o .a
  have he : system p t = system p (translatedData p w) := by
    funext i
    change sys p t i = sys p (translatedData p w) i
    cases i with
    | ref => rfl
    | vert l e c => exact (h.clocks l e c).trans (h.clocks .o .a c).symm
    | aff l e i => exact (h.affine l e i).trans (trans_aff p w l e i).symm
    | row l e r c =>
      cases c <;> exact (h.rows l e r _ _ _).trans (trans_row p w l e r _ _ _).symm
  apply sub_eq_zero.mp
  apply generic_kernel hx
  rw [map_sub,he,sub_self]

theorem generic_translation {p : Tuple} (hx : AlgebraicIndependent ℚ p)
    {t : Data} (h : Solution p t) :
    (∀ l e, dv t l e = dv t .o .a) ∧
    (∀ r input, dot (asJ (coeff t r)) input = project p r (allD p (dv t .o .a) input)/2) := by
  let w := dv t .o .a
  have hsol : t = translatedData p w := generic_compatibility hx h
  constructor
  · intro l e
    rw [hsol]; rfl
  · intro r input
    rw [hsol]
    exact dual_row (transLin p r w) input

#print axioms generic_compatibility
#print axioms generic_translation
end C2.Transfer

