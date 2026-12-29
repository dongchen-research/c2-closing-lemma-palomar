module

public import ClosingVerification.LocalEquator
public import ClosingVerification.FilterTraps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Fiber cones for both hemispheres and the equator. A block stores
the signed homogeneous height, scalar, unstable and stable coordinates.
Both inequalities are invariant under positive rescaling. -/
noncomputable section
open Set Filter Topology
namespace Closing.Local.Escape
open Angular Global

def up (q : Bool) (x : Block) := if q then ‖x.2.2.1‖ else ‖(x.2.1,x.2.2.1)‖
def down (q : Bool) (x : Block) := if q then ‖(x.2.1,x.2.2.2)‖ else ‖x.2.2.2‖
def edge (R : ℝ) (x : Block) := R * ‖x.1‖
def F (R : ℝ) (q : Bool) (x : Block) := down q x ≤ up q x ∧ edge R x ≤ up q x
def B (R : ℝ) (q : Bool) (x : Block) := up q x ≤ down q x ∧ edge R x ≤ down q x
def F' (R : ℝ) (q : Bool) (x : Block) := down q x < up q x ∧ edge R x < up q x
def B' (R : ℝ) (q : Bool) (x : Block) := up q x < down q x ∧ edge R x < down q x
def Carries (R : ℝ) (q j : Bool) (x y : Block) : Prop :=
  (F R q x → F' R j y) ∧ (B R j y → B' R q x) ∧ (0 < x.1 → 0 < y.1)

variable {q j : Bool} {R c : ℝ} {x y : Block}

theorem positive (hr : 0 < R) (hx : x ≠ 0) (ha : edge R x ≤ max (up q x) (down q x)) :
    0 < max (up q x) (down q x) := by
  by_contra! ht
  have he := (ha.trans ht)
  have h₁ : x.1 = 0 := by
    by_contra hh
    exact not_lt.mpr he (mul_pos hr (norm_pos_iff.mpr hh))
  have h := max_le_iff.mp ht
  apply hx
  cases q <;> simp [up,down,Prod.norm_def] at h <;>
    exact Prod.ext h₁ (Prod.ext (by tauto) (Prod.ext (by tauto) (by tauto)))

theorem F.pos (h : F R q x) (hr : 0 < R) (hx : x ≠ 0) : 0 < up q x := by
  have ha := positive hr hx (h.2.trans (le_max_left _ (down q x)))
  rwa [max_eq_left h.1] at ha

theorem B.pos (h : B R q x) (hr : 0 < R) (hx : x ≠ 0) : 0 < down q x := by
  have ha := positive hr hx (h.2.trans (le_max_right (up q x) _))
  rwa [max_eq_right h.1] at ha

theorem up_mul (hc : 0 < c) (x : Block) (q : Bool) :
    up q (c • x) = c * up q x := by
  cases q
  · change ‖c • (x.2.1,x.2.2.1)‖ = c * ‖(x.2.1,x.2.2.1)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  · change ‖c • x.2.2.1‖ = c * ‖x.2.2.1‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]

theorem down_mul (hc : 0 < c) (x : Block) (q : Bool) :
    down q (c • x) = c * down q x := by
  cases q
  · change ‖c • x.2.2.2‖ = c * ‖x.2.2.2‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  · change ‖c • (x.2.1,x.2.2.2)‖ = c * ‖(x.2.1,x.2.2.2)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]

theorem edge_mul (hc : 0 < c) (x : Block) (R : ℝ) :
    edge R (c • x) = c * edge R x := by
  change R * ‖c • x.1‖ = c * (R * ‖x.1‖)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_left_comm]

theorem Carries.smul (h : Carries R q j x y) (hc : 0 < c) : Carries R q j x (c • y) := by
  simp only [Carries,F',B,down_mul hc,up_mul hc,edge_mul hc,Prod.smul_fst,
    smul_eq_mul,mul_lt_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc]
  exact ⟨h.1,h.2.1,fun hh => mul_pos hc (h.2.2 hh)⟩

def coords (v : Fiber) := unpack v.val
theorem coord_ne (v : Fiber) : coords v ≠ 0 := by
  intro h
  have hp : pack 0 = 0 := by simpa using pack_scale 0 0
  unfold coords at h
  exact ne_zero_of_mem_unit_sphere v (by rw [← pack_unpack v.val,h,hp])
theorem coord_cont : Continuous coords :=
  smooth_unpack.continuous.comp continuous_subtypeVal

theorem Carries.normalize (h : Carries R q j x y) (hy : y ≠ 0) :
    Carries R q j x (coords (Global.unit 25 (pack y))) := by
  have hp := cone_pack_ne hy
  have he : (Global.unit 25 (pack y)).val = ‖pack y‖⁻¹ • pack y := by
    simp only [Global.unit,dite_eq_right hp]
  unfold coords
  rw [he,unpack_scale,unpack_pack]
  exact h.smul (inv_pos.mpr (norm_pos_iff.mpr hp))

def Preserves (R : ℝ) (q j : Bool) (f : Fiber → Fiber) : Prop :=
  ∀ v, Carries R q j (coords v) (coords (f v))

theorem paths {p u : Path} (h : ∀ t x, u.f t (p.f t x) = x)
    (he : ∀ w, w ≠ 0 → Carries R q j w (p.f 1 w)) :
    Preserves R q j (p.lift 1) := by
  intro v
  apply (he _ (coord_ne v)).normalize
  intro hz
  have eq := h 1 (coords v)
  rw [hz] at eq
  have hu : u.f 1 0 = 0 := by simpa using u.scale 1 0 0
  exact coord_ne v (eq.symm.trans hu)

theorem continuous_up (q : Bool) : Continuous (up q) := by unfold up; cases q <;> simp <;> fun_prop
theorem continuous_down (q : Bool) : Continuous (down q) := by unfold down; cases q <;> simp <;> fun_prop
theorem continuous_edge (R : ℝ) : Continuous (edge R) := by unfold edge; fun_prop

theorem F_closed (q : Bool) (R : ℝ) : IsClosed {x | F R q x} :=
  (isClosed_le (continuous_down q) (continuous_up q)).inter
    (isClosed_le (continuous_edge R) (continuous_up q))
theorem B_closed (q : Bool) (R : ℝ) : IsClosed {x | B R q x} :=
  (isClosed_le (continuous_up q) (continuous_down q)).inter
    (isClosed_le (continuous_edge R) (continuous_down q))
theorem F_open (q : Bool) (R : ℝ) : IsOpen {x | F' R q x} :=
  (isOpen_lt (continuous_down q) (continuous_up q)).inter
    (isOpen_lt (continuous_edge R) (continuous_up q))
theorem B_open (q : Bool) (R : ℝ) : IsOpen {x | B' R q x} :=
  (isOpen_lt (continuous_up q) (continuous_down q)).inter
    (isOpen_lt (continuous_edge R) (continuous_down q))

#print axioms paths
end Closing.Local.Escape

