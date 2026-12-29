module

public import Transfer

@[expose] public section
/-! The actual 22 polarizations and the augmented linear system of Section 10.4.
The final three rows of constraints keep variations vertical and a fixed
contact translation zero. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar

deriving instance Fintype for Slot
deriving instance Fintype, DecidableEq for Label

inductive Digit | a | b | c | d
  deriving Fintype, DecidableEq
inductive Form | x | y | Z | TC | TD | TA | TB | X | Y | dC | dD | aux | L1 | L2 | K1 | K2 | clock | xy | mina | minb | minc | last
  deriving Fintype, DecidableEq
inductive Test | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12
  deriving Fintype, DecidableEq
inductive Clock | h | u | v
  deriving Fintype, DecidableEq
inductive Part | sumXY | sumCD | diffXY | diffCD
  deriving Fintype, DecidableEq

inductive Param
  | c₀ | c₁ | c₂ | lam | g | tau | del | nu | pr (row : Test) (form : Form)
  deriving Fintype, DecidableEq
abbrev Tuple := Param → ℂ

def entry (a : Result ℂ) : Form → ℂ
  | .x => a.1.1
  | .y => a.1.2.1
  | .Z => a.1.2.2.1
  | .TC => a.1.2.2.2.1
  | .TD => a.1.2.2.2.2.1
  | .TA => a.1.2.2.2.2.2.1
  | .TB => a.1.2.2.2.2.2.2.1
  | .X => a.1.2.2.2.2.2.2.2.1
  | .Y => a.1.2.2.2.2.2.2.2.2.1
  | .dC => a.1.2.2.2.2.2.2.2.2.2.1
  | .dD => a.1.2.2.2.2.2.2.2.2.2.2.1
  | .aux => a.1.2.2.2.2.2.2.2.2.2.2.2
  | .L1 => a.2.1.1
  | .L2 => a.2.1.2.1
  | .K1 => a.2.1.2.2.1
  | .K2 => a.2.1.2.2.2
  | .clock => a.2.2.1
  | .xy => a.2.2.2.1
  | .mina => a.2.2.2.2.1
  | .minb => a.2.2.2.2.2.1
  | .minc => a.2.2.2.2.2.2.1
  | .last => a.2.2.2.2.2.2.2

def selectP : Test → Form → ℂ
  | .r1 => Pi.single .y 1
  | .r2 => Pi.single .Z 1 + Pi.single .xy 1
  | .r3 => Pi.single .Y 1
  | .r4 => Pi.single .aux 1
  | .r5 => Pi.single .TA 1
  | .r6 => Pi.single .mina 1
  | .r7 => Pi.single .TB 1
  | .r8 => Pi.single .minb 1
  | .r9 => Pi.single .L1 1
  | .r10 => Pi.single .L2 1
  | .r11 => Pi.single .K1 1
  | .r12 => Pi.single .K2 1 + Pi.single .K1 3

def spec : Tuple
  | .c₀ => 1
  | .c₁ => -1
  | .c₂ => Complex.I
  | .lam => 0
  | .g => 1
  | .tau => -4
  | .del => 1
  | .nu => 1
  | .pr r f => selectP r f

def project (p : Tuple) (r : Test) (a : Result ℂ) :=
  ∑ i : Form, p (.pr r i) * entry a i

def digit (p : Tuple) : Digit → ℂ
  | .a => p .c₀
  | .b => p .c₁
  | .c => p .c₂
  | .d => -(p .c₀+p .c₁+p .c₂)
def a₀ (p : Tuple) := -(p .c₀*p .c₁*p .c₂*digit p .d)
def a₁ (p : Tuple) :=
  p .c₀*p .c₁*p .c₂ + (p .c₀*p .c₁+p .c₀*p .c₂+p .c₁*p .c₂)*digit p .d
def a₂ (p : Tuple) :=
  -(p .c₀*p .c₁+p .c₀*p .c₂+p .c₁*p .c₂+(p .c₀+p .c₁+p .c₂)*digit p .d)
def center (p : Tuple) := (1+p .lam)⁻¹
def piD (p : Tuple) : Label → ℂ
  | .o => -(2:ℂ)⁻¹
  | .x => -(2*(1+p .g))⁻¹
  | .y => 0
def dirA (p : Tuple) : Label → ℂ
  | .o => 1
  | .x => center p
  | .y => 0
def dirB (p : Tuple) : Label → ℂ
  | .o => 0
  | .x => center p
  | .y => 1

def contact (p : Tuple) (l : Label) (e : Digit) : Contact ℂ :=
  let c := digit p e
  ⟨p .del,p .nu,(Lab l).1,(Lab l).2.1,c,c^2,c*dirA p l,c*dirB p l,
    p .tau*piD p l*(1+c^2)⟩

def gRow (p : Tuple) : Row ℂ :=
  yrow 1 (p .g) (p .lam*(1+p .g)*(2:ℂ)⁻¹) (p .g-1)
    (p .tau*(piD p .y-piD p .o)) (a₀ p) (a₁ p) (a₂ p)
def fRow (p : Tuple) : Row ℂ :=
  yrow (p .tau) 0 (p .lam*p .tau*(2:ℂ)⁻¹) (-p .tau)
    ((p .tau)^2*(piD p .o^2-piD p .y^2)) (a₀ p) (a₁ p) (a₂ p)
def baseRow (p : Tuple) (i b k t : ℂ) : Base ℂ :=
  ⟨k*(1+a₀ p),k*a₁ p,i+k*(2+a₂ p), t*(1+a₀ p),t*a₁ p,b+t*(2+a₂ p)⟩
def gBase (p : Tuple) : Base ℂ :=
  baseRow p 1 (center p*(1+p .g)-1) (p .tau*piD p .o)
    (p .tau*(piD p .x-piD p .o))
def fBase (p : Tuple) : Base ℂ :=
  baseRow p (p .tau) (p .tau*(center p-1)) (-(p .tau)^2*piD p .o^2)
    ((p .tau)^2*(piD p .o^2-piD p .x^2))

def liftV (p : Contact ℂ) (h u v : ℂ) : Vec
  | .h => h
  | .u => u
  | .v => v
  | .x => h*p.x
  | .y => h*p.y
  | .X => h*p.c-p.δ*u*p.x
  | .Y => h*p.d+p.δ*u*p.x
  | .A => h*p.a
  | .B => h*p.b
  | .R => h*p.P+p.ν*u*p.y
  | .Z => u*p.x+v*(p.c+p.d)
  | .TC => u*p.c
  | .TD => u*p.d
  | .TA => u*p.a
  | .TB => u*p.b
  | .TP => u*p.P

def liftD (w : Vec) : Lift ℂ := ⟨w .x,w .y,w .X,w .Y,w .A,w .B,w .R,
  w .Z,w .TC,w .TD,w .TA,w .TB,w .TP⟩

def rawD (p : Tuple) (l : Label) (e : Digit) (h u v : ℂ) (w : Vec) :=
  derivative (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
    (a₀ p) (a₁ p) (a₂ p) h u v (liftD w)

def clock : Clock → ℂ × ℂ × ℂ
  | .h => (1,0,0)
  | .u => (0,1,0)
  | .v => (0,0,1)
def clk : Clock → Slot
  | .h => .h
  | .u => .u
  | .v => .v

abbrev ContactId := Label × Digit
inductive Idx
  | var (l : Label) (e : Digit) (s : Slot)
  | J (r : Test) (s : Slot)
  | aff (i : Part) (b : Bool)
  deriving Fintype, DecidableEq

inductive Obs
  | ref (s : Slot)
  | vert (l : Label) (e : Digit) (c : Clock)
  | aff (l : Label) (e : Digit) (i : Part)
  | row (l : Label) (e : Digit) (r : Test) (c : Clock)
  deriving Fintype, DecidableEq

abbrev Data := Idx → ℂ
def dv (t : Data) (l : Label) (e : Digit) : Vec := fun s => t (.var l e s)
def coeff (t : Data) (r : Test) : Vec := fun s => t (.J r s)

def scalar (a : Four ℂ) : Part → ℂ
  | .sumXY => a.1
  | .sumCD => a.2.1
  | .diffXY => a.2.2.1
  | .diffCD => a.2.2.2

def affineEq (p : Tuple) (l : Label) (e : Digit) (i : Part) (t : Data) :=
  let M := digit p e + digit p e^2
  scalar (four (p .del) (a₁ p) (a₂ p) M (liftD (dv t l e))) i -
    (t (.aff i false)+M*t (.aff i true))

def rowEq (p : Tuple) (l : Label) (e : Digit) (r : Test) (h u v : ℂ) (t : Data) :=
  2*dot (asJ (coeff t r)) (liftV (contact p l e) h u v) -
    project p r (rawD p l e h u v (dv t l e))

def sys (p : Tuple) (t : Data) : Obs → ℂ
  | .ref s => dv t .o .a s
  | .vert l e c => dv t l e (clk c)
  | .aff l e i => affineEq p l e i t
  | .row l e r c =>
    let (h,u,v) := clock c
    rowEq p l e r h u v t

set_option maxHeartbeats 7000000 in
theorem rawD_mix (p : Tuple) (l : Label) (e : Digit) (h u v : ℂ)
    (a b : Vec) (t : ℂ) :
    rawD p l e h u v (fun i => a i+t*b i) =
      rawD p l e h u v a + t • rawD p l e h u v b := by
  unfold rawD
  generalize contact p l e = w
  generalize gRow p = g
  generalize fRow p = f
  generalize gBase p = v₁
  generalize fBase p = v₂
  generalize a₀ p = r
  generalize a₁ p = s
  generalize a₂ p = y
  dsimp only [derivative,output,diff,line,liftD,aux,Wa,V,Closing.Analytic.Polar.Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul,div_eq_mul_inv]
  repeat' apply And.intro
  all_goals ring

theorem project_mix (p : Tuple) (r : Test) (a b : Result ℂ) (t : ℂ) :
    project p r (a+t • b) = project p r a + t*project p r b := by
  unfold project
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp only [entry,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem sys_mix (p : Tuple) (a b : Data) (t : ℂ) :
    sys p (a+t • b) = sys p a + t • sys p b := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases i with
  | ref => rfl
  | vert => rfl
  | aff l e i =>
      cases i <;> simp only [sys,affineEq,scalar,four,liftD,dv,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  | row l e r c =>
      have hd : dv (a+t • b) l e = fun i => dv a l e i+t*dv b l e i := rfl
      simp only [sys,rowEq,hd,rawD_mix,project_mix,dot,asJ,coeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring

def system (p : Tuple) : Data →ₗ[ℂ] (Obs → ℂ) where
  toFun := sys p
  map_add' := by intro x y; simpa using sys_mix p x y 1
  map_smul' := by
    intro t y
    have hz : sys p 0 = 0 := by
      have h := sys_mix p 0 0 1
      simp only [smul_zero,zero_add,one_smul] at h
      exact (left_eq_add.mp h)
    simpa only [zero_add,hz,RingHom.id_apply] using sys_mix p 0 y t

#print axioms system
end C2.Transfer

