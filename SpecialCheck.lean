module

public import System

@[expose] public section
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar Complex

def choiceQ : Test → Q
  | .r1 => q1
  | .r2 => q2
  | .r3 => q3
  | .r4 => q4
  | .r5 => (q5 .A .TA)
  | .r6 => (q6 .A .TA)
  | .r7 => (q5 .B .TB)
  | .r8 => (q6 .B .TB)
  | .r9 => q9
  | .r10 => q10
  | .r11 => q11
  | .r12 => q12

def selected (a : Result ℂ) : Test → ℂ
  | .r1 => entry a .y
  | .r2 => entry a .Z + entry a .xy
  | .r3 => entry a .Y
  | .r4 => entry a .aux
  | .r5 => entry a .TA
  | .r6 => entry a .mina
  | .r7 => entry a .TB
  | .r8 => entry a .minb
  | .r9 => entry a .L1
  | .r10 => entry a .L2
  | .r11 => entry a .K1
  | .r12 => entry a .K2 + 3*entry a .K1

theorem project_spec (r : Test) (a : Result ℂ) : project spec r a = selected a r := by
  cases r <;> simp [project,spec,selectP,Pi.single_apply,selected,ite_mul,add_mul,Finset.sum_add_distrib]

theorem digit_vals :
    a₀ spec = 1 ∧ a₁ spec = 0 ∧ a₂ spec = 0 := by
  simp only [a₀,a₁,a₂,digit,spec]
  exact ⟨by linear_combination -I_sq,by ring,by linear_combination I_sq⟩

theorem digit_root (e : Digit) : digit spec e ^ 4 = 1 := by
  cases e <;> simp only [digit,spec,add_neg_cancel,zero_add] <;> rw [show 4=2*2 from rfl,pow_mul] <;> norm_num [I_sq,neg_sq]

theorem get_digit (z : ℂ) (hz : z^4=1) : ∃ e : Digit, digit spec e = z := by
  have h : (z-1)*(z+1)*((z-I)*(z+I))=0 := by
    linear_combination hz - (z^2-1)*I_sq
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at h
  rcases h with ((rfl|rfl)|(rfl|rfl))
  · exact ⟨.a,rfl⟩
  · exact ⟨.b,rfl⟩
  · exact ⟨.c,rfl⟩
  · exact ⟨.d,by simp [digit,spec]⟩

def sg : Row ℂ := ⟨1,1,0,-4,0,-4⟩
def sf : Row ℂ := ⟨-4,0,0,8,0,12⟩
def sb : Base ℂ := ⟨4,0,5,-2,0,-1⟩
def sc : Base ℂ := ⟨-8,0,-12,6,0,6⟩

theorem spec_rows :
    gRow spec = sg ∧ fRow spec = sf ∧ gBase spec = sb ∧ fBase spec = sc := by
  simp only [gRow, fRow, gBase, fBase, yrow, baseRow, digit_vals.1,digit_vals.2.1,
    digit_vals.2.2,sg,sf,sb,sc,Row.mk.injEq,Base.mk.injEq,piD,center,spec]
  norm_num

def cp (x y o k z : ℂ) : Contact ℂ :=
  ⟨1,1,x,y,z,z^2,z*(1-y),z*(1-o),k*(1+z^2)⟩

def contactZ (l : Label) (z : ℂ) : Contact ℂ :=
  let (x,y,o,k) := Lab l
  cp x y o k z

theorem contact_spec (l : Label) (e : Digit) : contact spec l e = contactZ l (digit spec e) := by
  cases l <;> simp only [contact,contactZ,cp,Lab,dirA,dirB,piD,center,spec,Contact.mk.injEq]
    <;> norm_num

theorem lift_spec (l : Label) (e : Digit) (h u v : ℂ) :
    liftV (contact spec l e) h u v = lift l (digit spec e) h u v := by
  rw [contact_spec]
  funext i
  cases i <;> simp only [liftV,contactZ,cp,lift,liftAt] <;> ring

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
theorem scalar_spec (x y o k z h u v : ℂ) (w : Vec)
    (hh : w .h=0) (hu : w .u=0) (hv : w .v=0) (r : Test) :
    selected (derivative (cp x y o k z) sg sf sb sc 1 0 0 h u v (liftD w)) r =
      2*(choiceQ r).dir (liftAt x y o k z h u v) w := by
  cases r <;> dsimp only [selected,entry,derivative,output,diff,line,liftD,aux,Wa,V,Closing.Analytic.Polar.Xi,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,
    sg,sf,sb,sc,cp,choiceQ,q1,q2,q3,q4,q5,q6,q9,q10,q11,q12,qK2,C2.Compatibility.Special.Xi,
    Vstar,Irep,Jrep,yr,yd,C2.Compatibility.Special.W,mon,addQ,subQ,scaleQ,Q.dir,liftAt]
  all_goals simp only [hh,hu,hv,one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero,sub_zero,
    neg_one_mul,div_one]
  all_goals ring

theorem raw_spec (l : Label) (e : Digit) (h u v : ℂ) (w : Vec)
    (hh : w .h=0) (hu : w .u=0) (hv : w .v=0) (r : Test) :
    project spec r (rawD spec l e h u v w) =
      2*(choiceQ r).dir (lift l (digit spec e) h u v) w := by
  rw [project_spec,rawD,contact_spec,spec_rows.1,spec_rows.2.1,spec_rows.2.2.1,
    spec_rows.2.2.2,digit_vals.1,digit_vals.2.1,digit_vals.2.2]
  exact scalar_spec _ _ _ _ _ _ _ _ w hh hu hv r

#print axioms raw_spec
end C2.Transfer

