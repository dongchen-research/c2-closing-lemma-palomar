module

public import ClosingVerification.LocalElementary

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A path to the linear part of the reflected switch. Composing it
with a localized shear in the input l-variable produces the full
switch. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace Closing.Local
open Global Angular Real

namespace Path

def swap (x : Block) : Block := (x.1,x.2.1,x.2.2.2,x.2.2.1)

theorem swap_smooth : ContDiff ℝ ∞ swap := by unfold swap; fun_prop

def conjugate (p : Path) : Path where
  f t x := swap (p.f t (swap x))
  scale := by
    intro t c x
    change swap (p.f t (c • swap x)) = _
    rw [p.scale]
    rfl
  start := by intro x; rw [p.start]; rfl
  smooth := swap_smooth.comp (p.smooth.comp (contDiff_fst.prodMk (swap_smooth.comp contDiff_snd)))

def mix (θ : ℝ) : Path where
  f t x := (x.1,x.2.1,cos (t*θ) • x.2.2.1 - sin (t*θ) • x.2.2.2,
    sin (t*θ) • x.2.2.1 + cos (t*θ) • x.2.2.2)
  scale := by
    intro t c x
    simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_sub,smul_add,smul_comm c]
  start := by intro x; simp
  smooth := by fun_prop

theorem mix_left (θ t : ℝ) (x : Block) : (mix (-θ)).f t ((mix θ).f t x) = x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    simp only [mix,mul_neg,cos_neg,sin_neg,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination x.2.2.1 i * (sin_sq_add_cos_sq (t*θ))
  · funext i
    simp only [mix,mul_neg,cos_neg,sin_neg,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination x.2.2.2 i * (sin_sq_add_cos_sq (t*θ))

theorem conjugate_left (θ t : ℝ) (x : Block) :
    (spin (-θ)).conjugate.f t ((spin θ).conjugate.f t x) = x :=
  congrArg swap (spin_left θ t (swap x))

def turn (θ : ℝ) := (spin θ).conjugate.thenPath (mix θ)
def undo (θ : ℝ) := (mix (-θ)).thenPath (spin (-θ)).conjugate

theorem turn_left (θ t : ℝ) (x : Block) : (undo θ).f t ((turn θ).f t x) = x := by
  simp only [turn,undo,thenPath,mix_left,conjugate_left]

theorem turn_right (θ t : ℝ) (x : Block) : (turn θ).f t ((undo θ).f t x) = x := by
  have h := mix_left (-θ) t
  have k := conjugate_left (-θ) t
  simp only [neg_neg] at h k
  simp only [turn,undo,thenPath,k,h]

theorem turn_pi (x : Block) :
    (turn (π/2)).f 1 x = (x.1,-x.2.2.1 0,-x.2.2.2,cons x.2.1 (tail x.2.2.1)) := by
  simp [turn,thenPath,mix,conjugate,spin,swap]

end Path

def swapPatch := homogeneous (Path.turn (π/2)) (Path.undo (π/2))
    (Path.turn_left (π/2)) (Path.turn_right (π/2))

def shifted (G : Physical → Y) (x : Model) : Model :=
  (x.1,x.2 - G (x.1.1,flip (x.1.2.1 - (16:ℝ) • e),x.1.2.2))

theorem swapPatch_eq (G : Physical → Y) (C : Collar) (z : Base) (x : Model) :
    (swapPatch C).φ z 1 (fiberPos false (shifted G x)) = fiberPos true (switch G x) := by
  change (Path.turn (π/2)).lift 1 (Global.unit 25 (raw false (shifted G x))) = _
  rw [Path.lift_unit _ _ (raw_ne false _)]
  change Global.unit 25 (pack ((Path.turn (π/2)).f 1 (unpack (pack (rawBlock false
    (shifted G x)))))) = Global.unit 25 (pack (rawBlock true (switch G x)))
  rw [unpack_pack,Path.turn_pi]
  simp [rawBlock,shifted,switch]

#print axioms swapPatch_eq
end Closing.Local
