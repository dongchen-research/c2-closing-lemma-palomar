module

public import ClosingVerification.BaseMotion

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Smooth transverse radii and rotations. The transverse rotation
starts only after the radius has reached b. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold
open Local
structure Small (r : Rates) : Prop where
  b : r.b < 1/100
  σ : r.σ < 1/200

def mix (a b t : ℝ) := (1-ramp t)*a + ramp t*b
def radius (r : Rates) (x : ℝ) :=
  mix (mix (mix (16*r.σ) r.σ (2*x-5/2)) (1/16) (x-3)) r.b (x-10)
def angle (x : ℝ) := ramp (x-11)*arccos (-3/5)
@[fun_prop] theorem radius_smooth (r : Rates) : ContDiff ℝ ∞ (radius r) := by unfold radius mix; fun_prop
@[fun_prop] theorem angle_smooth : ContDiff ℝ ∞ angle := by unfold angle; fun_prop

theorem mix_mem {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/10)) (hb : b ∈ Ioc (0:ℝ) (1/10)) (x : ℝ) :
    mix a b x ∈ Ioc (0:ℝ) (1/10) := by
  obtain ⟨l,u⟩ := ramp_bounds x
  exact convex_Ioc _ _ ha hb (sub_nonneg.mpr u) l (by ring)

variable {r : Rates} {x : ℝ}
theorem radius_mem (h : Small r) (x : ℝ) : radius r x ∈ Ioc (0:ℝ) (1/10) :=
  mix_mem (mix_mem (mix_mem ⟨by linarith [r.hσ],by linarith [h.σ]⟩
    ⟨r.hσ,by linarith [h.σ]⟩ _) ⟨by norm_num,by norm_num⟩ _)
    ⟨r.hb,by linarith [h.b]⟩ _

theorem mix_l (a b : ℝ) {t : ℝ} (ht : t ≤ 0) : mix a b t = a := by simp [mix,ramp0 ht]
theorem mix_r (a b : ℝ) {t : ℝ} (ht : 1 ≤ t) : mix a b t = b := by simp [mix,ramp1 ht]

theorem r0 (r : Rates) (hx : x ≤ 5/4) : radius r x = 16*r.σ := by
  rw [radius,mix_l _ _ (by linarith),mix_l _ _ (by linarith),mix_l _ _ (by linarith)]
theorem r1 (r : Rates) (hx : 7/4 ≤ x) (hy : x ≤ 3) : radius r x = r.σ := by
  rw [radius,mix_l _ _ (by linarith),mix_l _ _ (by linarith),mix_r _ _ (by linarith)]
theorem r2 (r : Rates) (hx : 4 ≤ x) (hy : x ≤ 10) : radius r x = 1/16 := by
  rw [radius,mix_l _ _ (by linarith),mix_r _ _ (by linarith)]
theorem r3 (r : Rates) (hx : 11 ≤ x) : radius r x = r.b := by
  rw [radius,mix_r _ _ (by linarith)]

def v (r : Rates) (x u w : ℝ) := radius r x * (cos (angle x)*u + sin (angle x)*w)
def z (r : Rates) (x u w : ℝ) := radius r x * (cos (angle x)*w - sin (angle x)*u)
theorem straight (r : Rates) (hx : x ≤ 11) (u w : ℝ) :
    v r x u w = radius r x*u ∧ z r x u w = radius r x*w := by
  simp [v,z,angle,ramp0 (show x-11 ≤ 0 by linarith)]

theorem rotated (r : Rates) (hx : 12 ≤ x) (u w : ℝ) :
    v r x u w = r.b*((-3*u+4*w)/5) ∧ z r x u w = r.b*((-4*u-3*w)/5) := by
  have hs : sin (arccos (-3/5)) = 4/5 := by
    rw [sin_arccos,show (1:ℝ) - (-3/5)^2 = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  simp only [v,z,angle,ramp1 (show 1 ≤ x-11 by linarith),one_mul,hs,
    cos_arccos (by norm_num : (-1:ℝ) ≤ -3/5) (by norm_num),r3 r (show 11 ≤ x by linarith)]
  constructor <;> ring

theorem small_disk (h : Small r) (x : ℝ) {u w : ℝ} (hu : |u| ≤ 1) (hw : |w| ≤ 1) :
    |v r x u w| ≤ 1/10 ∧ |z r x u w| ≤ 1/10 := by
  have hr := radius_mem h x
  rcases le_total x 11 with hx|hx
  · rw [(straight r hx u w).1,(straight r hx u w).2,abs_mul,abs_mul,abs_of_pos hr.1]
    exact ⟨(mul_le_of_le_one_right hr.1.le hu).trans hr.2,(mul_le_of_le_one_right hr.1.le hw).trans hr.2⟩
  have a := abs_cos_le_one (angle x)
  have b := abs_sin_le_one (angle x)
  have h₁ := abs_add_le (cos (angle x)*u) (sin (angle x)*w)
  have h₂ := abs_sub (cos (angle x)*w) (sin (angle x)*u)
  simp only [abs_mul] at h₁ h₂
  have hl : |cos (angle x)*u+sin (angle x)*w| ≤ 2 := by
    linarith [(mul_le_of_le_one_left (abs_nonneg _) a).trans hu,(mul_le_of_le_one_left (abs_nonneg _) b).trans hw]
  have hk : |cos (angle x)*w-sin (angle x)*u| ≤ 2 := by
    linarith [(mul_le_of_le_one_left (abs_nonneg _) a).trans hw,(mul_le_of_le_one_left (abs_nonneg _) b).trans hu]
  simp only [v,z,abs_mul,abs_of_pos r.hb,r3 r hx]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl r.hb.le,
    mul_le_mul_of_nonneg_left hk r.hb.le,h.b]

#print axioms small_disk
end Closing.Fold

