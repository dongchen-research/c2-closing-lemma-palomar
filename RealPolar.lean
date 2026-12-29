module

public import ZeroContacts
public import ClosingVerification.AnalyticResponse
public import ClosingVerification.ResponseRows

@[expose] public section
/-! The real homogeneous polynomial and its polar form in the coordinates
of the dynamical argument. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular

def labelEquiv : Label ≃ Fin 3 where
  toFun
    | .o => 0
    | .x => 1
    | .y => 2
  invFun := ![.o,.x,.y]
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def digitEquiv : Digit ≃ Fin 4 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
  invFun := ![.a,.b,.c,.d]
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def slotU : Fin 13 → Slot := ![.x,.y,.X,.Y,.A,.B,.R,.Z,.TC,.TD,.TA,.TB,.TP]

def readSlots : (Slot → ℝ) →ₗ[ℝ] V where
  toFun x := (x .h,![x .u,x .v],fun i => x (slotU i))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i; fin_cases i <;> rfl
  map_smul' t x := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i; fin_cases i <;> rfl

def realInput (a : Vec) := readSlots (fun i => (a i).re)
def imagInput (a : Vec) := readSlots (fun i => (a i).im)

def writeSlots (a : V) : Slot → ℝ
  | .h => a.1
  | .u => a.2.1 0
  | .v => a.2.1 1
  | .x => a.2.2 0
  | .y => a.2.2 1
  | .X => a.2.2 2
  | .Y => a.2.2 3
  | .A => a.2.2 4
  | .B => a.2.2 5
  | .R => a.2.2 6
  | .Z => a.2.2 7
  | .TC => a.2.2 8
  | .TD => a.2.2 9
  | .TA => a.2.2 10
  | .TB => a.2.2 11
  | .TP => a.2.2 12

def embed (a : V) : Vec := fun i => writeSlots a i

theorem write_read (x : Slot → ℝ) (i : Slot) : writeSlots (readSlots x) i = x i := by
  cases i <;> rfl

theorem read_write (a : V) : readSlots (writeSlots a) = a := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem realInput_embed (a : V) : realInput (embed a) = a := by
  simpa only [realInput,embed,Complex.ofReal_re] using read_write a

theorem embed_realInput (a : Vec) (ha : ∀ i, star (a i) = a i) : embed (realInput a) = a := by
  funext i; rw [embed,realInput,write_read]
  exact Complex.conj_eq_iff_re.mp (ha i)

theorem embed_split (a : Vec) :
    embed (realInput a) + Complex.I • embed (imagInput a) = a := by
  funext i
  simp only [embed,realInput,imagInput,write_read,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm,Complex.re_add_im]

theorem realInput_vertical (a : Vec) (ha : ∀ c, a (clk c) = 0) :
    uAxis (realInput a).2.2 = realInput a := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change 0 = (a .h).re
    rw [show a .h = 0 from ha .h]; rfl
  · funext i
    fin_cases i
    · change 0 = (a .u).re
      rw [show a .u = 0 from ha .u]; rfl
    · change 0 = (a .v).re
      rw [show a .v = 0 from ha .v]; rfl

theorem embed_add (a b : V) : embed (a+b) = embed a + embed b := by
  funext i; cases i <;> simp [embed,writeSlots]
theorem embed_smul (a : V) (t : ℝ) : embed (t • a) = (t:ℂ) • embed a := by
  funext i; cases i <;> simp [embed,writeSlots]
theorem embed_star (a : V) : star (embed a) = embed a := by
  funext i; simp [embed]

def realOut (y : Test → ℂ) : Y := fun i => (y (testEquiv.symm i)).re
def imagOut (y : Test → ℂ) : Y := fun i => (y (testEquiv.symm i)).im
def embedOut (y : Y) (r : Test) : ℂ := y (testEquiv r)

theorem realOut_embed (y : Y) : realOut (embedOut y) = y := by
  funext i; simp [realOut,embedOut]

theorem splitOut (y : Test → ℂ) :
    embedOut (realOut y) + Complex.I • embedOut (imagOut y) = y := by
  funext r; simp [embedOut,realOut,imagOut]
  rw [mul_comm,Complex.re_add_im]

def realPolar (p : Tuple) : V →ₗ[ℝ] V →ₗ[ℝ] Y :=
  LinearMap.mk₂ ℝ (fun a b => realOut (diffG p (embed a) (embed b)))
    (by
      intro a b c
      rw [embed_add,diffG_comm,diffG_add,diffG_comm p (embed c) (embed a),
        diffG_comm p (embed c) (embed b)]
      funext i; simp [realOut])
    (by
      intro t a b
      rw [embed_smul,diffG_comm,diffG_comm p (embed a) (embed b)]
      funext i; simp only [realOut,diffG_scale]; simp [realOut])
    (by
      intro a b c; rw [embed_add,diffG_add]
      funext i; simp [realOut])
    (by intro t a b; rw [embed_smul]; funext i; simp only [realOut,diffG_scale]; simp [realOut])

theorem realPolar_apply (p : Tuple) (a b : V) :
    realPolar p a b = realOut (diffG p (embed a) (embed b)) := rfl

theorem realPolar_symmetric (p : Tuple) (a b : V) : realPolar p a b = realPolar p b a := by
  rw [realPolar_apply,realPolar_apply,diffG_comm]

theorem realPolar_embed (p : Tuple) (hp : ∀ i, star (p i) = p i) (a b : V) :
    embedOut (realPolar p a b) = diffG p (embed a) (embed b) := by
  funext r
  rw [realPolar_apply,embedOut,realOut,Equiv.symm_apply_apply]
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def]
  simp only [diffG,Pi.sub_apply,star_sub,quadG_star p hp,star_add,embed_star]

theorem realPolar_G (p : Tuple) (D : System) (hB : D.B = realPolar p) (a : V) :
    D.G a = realOut (quadG p (embed a)) := by
  rw [System.G,hB,realPolar_apply]
  funext i
  simp [realOut,diffG_double]

#print axioms realPolar_G
#print axioms realPolar_embed
end C2.Transfer
