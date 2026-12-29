module

public import SpecialCheck

@[expose] public section
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar Complex

theorem project_combo (p : Tuple) (r : Test) (h u v : ℂ) (a b c : Result ℂ) :
    project p r (h • a+u • b+v • c) =
    h*project p r a + u*project p r b + v*project p r c := by
  unfold project
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp only [entry,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem row_clock (p : Tuple) (l : Label) (e : Digit) (r : Test) (h u v : ℂ) (t : Data) :
    rowEq p l e r h u v t = h*rowEq p l e r 1 0 0 t +
      u*rowEq p l e r 0 1 0 t + v*rowEq p l e r 0 0 1 t := by
  unfold rowEq rawD
  rw [clock_linear,project_combo]
  generalize contact p l e = q
  simp only [dot,liftV,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  ring

variable {t : Data} {p : Tuple}

theorem homogeneous (h : system p t = 0) (i : Obs) : sys p t i = 0 :=
  congrFun h i

theorem allclock (hs : system p t = 0) (l : Label) (e : Digit) (r : Test) (h u v : ℂ) :
    rowEq p l e r h u v t = 0 := by
  have ih : rowEq p l e r 1 0 0 t = 0 := homogeneous hs (.row l e r .h)
  have iu : rowEq p l e r 0 1 0 t = 0 := homogeneous hs (.row l e r .u)
  have iv : rowEq p l e r 0 0 1 t = 0 := homogeneous hs (.row l e r .v)
  rw [row_clock,ih,iu,iv]
  ring

theorem digit_inj : Function.Injective (digit spec) := by
  intro i j h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  cases i <;> cases j <;> norm_num [digit,spec] at hr <;> norm_num [digit,spec] at hi <;> rfl

def whichDigit (z : ℂ) : Digit :=
  if h : z^4=1 then Classical.choose (get_digit z h) else .a

theorem which_digit (e : Digit) : whichDigit (digit spec e) = e := by
  apply digit_inj
  rw [whichDigit,dite_eq_left (digit_root e)]
  exact Classical.choose_spec (get_digit _ (digit_root e))

theorem at_digits {P : ℂ → Prop} (h : ∀ e, P (digit spec e)) (z : ℂ) (hz : z^4=1) : P z := by
  obtain ⟨e,rfl⟩ := get_digit z hz
  exact h e

def asVar (t : Data) : Variations := fun l z => dv t l (whichDigit z)

theorem asVar_vertical (hs : system p t = 0) : vertical (asVar t) :=
  fun l z _ => ⟨homogeneous hs (.vert l (whichDigit z) .h),
                 homogeneous hs (.vert l (whichDigit z) .u),
                 homogeneous hs (.vert l (whichDigit z) .v)⟩

theorem at_spec (hs : system spec t = 0) (l : Label) (e : Digit) (r : Test) (h u v : ℂ) :
    dot (asJ (coeff t r)) (lift l (digit spec e) h u v) =
      (choiceQ r).dir (lift l (digit spec e) h u v) (dv t l e) := by
  have he := allclock hs l e r h u v
  rw [rowEq,lift_spec,raw_spec _ _ _ _ _ _ (homogeneous hs (.vert l e .h))
    (homogeneous hs (.vert l e .u)) (homogeneous hs (.vert l e .v))] at he
  linear_combination he/2

theorem actual_rows (hs : system spec t = 0) : exactRows (asVar t) := by
  have real (r : Test) : realizes (asVar t) (choiceQ r) := by
    refine ⟨asJ (coeff t r),?_⟩
    intro l z hz h u v
    obtain ⟨e,rfl⟩ := get_digit z hz
    rw [asVar,which_digit]
    exact at_spec hs l e r h u v
  exact ⟨real .r1, real .r2, real .r3, real .r4, real .r5, real .r6, real .r7, real .r8, real .r9, real .r10, real .r11, real .r12⟩

theorem actual_affine (hs : system spec t = 0) :
    affine (Xprime (asVar t)) (Yprime (asVar t))
      (t (.aff .sumXY false)) (t (.aff .sumXY true)) (t (.aff .diffXY false)) (t (.aff .diffXY true)) ∧
    affine (coord (asVar t) .TC) (coord (asVar t) .TD)
      (t (.aff .sumCD false)) (t (.aff .sumCD true)) (t (.aff .diffCD false)) (t (.aff .diffCD true)) := by
  constructor <;> intro l z hz <;> obtain ⟨e,rfl⟩ := get_digit z hz
  · have h1 := homogeneous hs (.aff l e .sumXY)
    have h2 := homogeneous hs (.aff l e .diffXY)
    simp only [sys,affineEq,scalar,four,liftD,digit_vals.2.1,digit_vals.2.2,
      show spec .del=1 from rfl,one_mul,add_zero,sub_zero] at h1 h2
    simp only [Xprime,Yprime,asVar,which_digit]
    exact ⟨by linear_combination h1,by linear_combination h2⟩
  · have h1 := homogeneous hs (.aff l e .sumCD)
    have h2 := homogeneous hs (.aff l e .diffCD)
    simp only [sys,affineEq,scalar,four,liftD,digit_vals.2.1,digit_vals.2.2,
      one_mul,zero_mul,add_zero,sub_zero] at h1 h2
    simp only [coord,asVar,which_digit]
    exact ⟨by linear_combination h1,by linear_combination h2⟩

theorem zero_vars (hs : system spec t = 0) (l : Label) (e : Digit) : dv t l e = 0 := by
  obtain ⟨ha,hb⟩ := actual_affine hs
  obtain ⟨w,_,_,_,hw⟩ := compatibility (asVar t) (asVar_vertical hs) (actual_rows hs)
    ⟨_,_,_,_,ha⟩ ⟨_,_,_,_,hb⟩
  have he := hw l (digit spec e) (digit_root e)
  have h0 := hw .o (digit spec .a) (digit_root .a)
  simp only [asVar,which_digit] at he h0
  rw [he,← h0]
  exact funext fun s => homogeneous hs (.ref s)

theorem zero_J (hs : system spec t = 0) (r : Test) : coeff t r = 0 := by
  have h0 : ∀ l z, z^4=1 → ∀ h u v, dot (asJ (coeff t r)) (lift l z h u v) = 0 := by
    intro l z hz h u v
    obtain ⟨e,rfl⟩ := get_digit z hz
    rw [at_spec hs,zero_vars hs]
    have aux (q : Q) (a : Vec) : q.dir a 0 = 0 := by
      induction q <;> simp [Q.dir, *]
    exact aux _ _
  have he := span _ h0
  simp only [asJ,C2.Compatibility.JRow.mk.injEq] at he
  funext i
  cases i <;> simp only [Pi.zero_apply] <;> tauto

theorem zero_aff (hs : system spec t = 0) (i : Part) (b : Bool) : t (.aff i b) = 0 := by
  have ha := homogeneous hs (.aff .o .a i)
  have hb := homogeneous hs (.aff .o .b i)
  rw [sys,affineEq,zero_vars hs] at ha hb
  have hzero (m : ℂ) : scalar (four (spec .del) (a₁ spec) (a₂ spec) m (liftD 0)) i = 0 := by
    cases i <;> simp [four,scalar,liftD]
  simp only [hzero,show digit spec .a=1 from rfl] at ha
  simp only [hzero,show digit spec .b= -1 from rfl] at hb
  cases b
  · linear_combination -hb
  · linear_combination (hb-ha)/2

theorem spec_kernel (t : Data) (hs : system spec t = 0) : t=0 := by
  funext i
  cases i with
  | var l e s => exact congrFun (zero_vars hs l e) s
  | J r s => exact congrFun (zero_J hs r) s
  | aff i b => exact zero_aff hs i b

#print axioms spec_kernel
end C2.Transfer

