module

public import ClosingVerification.LocalCoordinates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Exact smooth maps on the finite saddle charts of Section 3. The
product is grouped as ((y,z,t,W),l) or ((y,z,v,W),l). The l-coordinate
of the switch makes it invertible with no rank assumption on G. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local
open Angular

abbrev Model := Physical × Y
def e : Clock := ![1,0]

def flip {n} (z : Fin (n+1) → ℝ) := cons (-z 0) (tail z)

@[simp] theorem flip_flip {n} (z : Fin (n+1) → ℝ) : flip (flip z) = z := by
  simp [flip]

theorem smooth_flip {n} : ContDiff ℝ ∞ (flip (n:=n)) :=
  smooth_cons (by fun_prop) (smooth_tail contDiff_id)

/-- R_(π−ω) for the choice cos(ω)=3/5, sin(ω)=4/5. -/
def rot (z : Clock) : Clock :=
  ![(-3*z 0-4*z 1)/5,(4*z 0-3*z 1)/5]

def rotInv (z : Clock) : Clock :=
  ![(-3*z 0+4*z 1)/5,(-4*z 0-3*z 1)/5]

@[simp] theorem rot_left (z : Clock) : rotInv (rot z) = z := by
  funext i
  fin_cases i <;> simp [rotInv,rot] <;> ring

@[simp] theorem rot_right (z : Clock) : rot (rotInv z) = z := by
  funext i
  fin_cases i <;> simp [rotInv,rot] <;> ring

theorem rot_norm (z : Clock) : (rot z 0)^2 + (rot z 1)^2 = (z 0)^2 + (z 1)^2 := by
  simp [rot]; ring

theorem smooth_rot : ContDiff ℝ ∞ rot := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rot] <;> fun_prop

theorem smooth_rotInv : ContDiff ℝ ∞ rotInv := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rotInv] <;> fun_prop

attribute [local fun_prop] smooth_flip smooth_rot smooth_rotInv

structure Rates where
  a : ℝ
  b : ℝ
  σ : ℝ
  lam : ℝ
  ha : 0 < a
  hb : 0 < b
  hσ : 0 < σ
  hl : 0 < lam

namespace Rates
variable (s : Rates)

def P (x : Model) : Model :=
  ((-s.b*x.1.1, s.σ⁻¹ • flip x.1.2.1, -s.a*x.1.2.2.1, s.lam⁻¹ • x.1.2.2.2),
    s.lam • flip x.2)

def invP (x : Model) : Model :=
  ((-x.1.1/s.b, flip (s.σ • x.1.2.1), -x.1.2.2.1/s.a, s.lam • x.1.2.2.2),
    flip (s.lam⁻¹ • x.2))

def Q (x : Model) : Model :=
  ((s.σ*x.1.1, s.b⁻¹ • rot x.1.2.1, -x.1.2.2.1/s.a, s.lam⁻¹ • x.1.2.2.2),
    s.lam • flip x.2)

def invQ (x : Model) : Model :=
  ((x.1.1/s.σ, rotInv (s.b • x.1.2.1), -s.a*x.1.2.2.1, s.lam • x.1.2.2.2),
    flip (s.lam⁻¹ • x.2))

def mark (r ξ ζ : ℝ) (x : Model) : Model :=
  ((1+s.σ*x.1.1,s.σ⁻¹ • (x.1.2.1-e),r*(1-ξ)-(1+ζ)*x.1.2.2.1,s.lam⁻¹ • x.1.2.2.2),
    s.lam • x.2)

def invMark (r ξ ζ : ℝ) (x : Model) : Model :=
  (((x.1.1-1)/s.σ,s.σ • x.1.2.1+e,(r*(1-ξ)-x.1.2.2.1)/(1+ζ),s.lam • x.1.2.2.2),
    s.lam⁻¹ • x.2)

def pMap : Model ≃ₘ[ℝ] Model := by
  have il : Function.LeftInverse s.invP s.P := by
    intro x
    simp [P,invP, smul_inv_smul₀ s.hσ.ne',smul_inv_smul₀ s.hl.ne',
      inv_smul_smul₀ s.hl.ne',mul_div_cancel_left₀ _ s.hb.ne',mul_div_cancel_left₀ _ s.ha.ne']
  have ir : Function.RightInverse s.invP s.P := by
    intro x
    simp [P,invP, inv_smul_smul₀ s.hσ.ne',inv_smul_smul₀ s.hl.ne',
      smul_inv_smul₀ s.hl.ne',mul_div_cancel₀ _ s.hb.ne',mul_div_cancel₀ _ s.ha.ne']
  refine ⟨⟨s.P,s.invP,il,ir⟩,contMDiff_iff_contDiff.mpr ?_,contMDiff_iff_contDiff.mpr ?_⟩
  · change ContDiff ℝ ∞ s.P
    unfold P
    fun_prop
  · change ContDiff ℝ ∞ s.invP
    unfold invP
    simp only [div_eq_mul_inv]
    fun_prop

def qMap : Model ≃ₘ[ℝ] Model := by
  have il : Function.LeftInverse s.invQ s.Q := by
    intro x
    simp [Q,invQ, smul_inv_smul₀ s.hb.ne',smul_inv_smul₀ s.hl.ne',
      inv_smul_smul₀ s.hl.ne',mul_div_cancel_left₀ _ s.hσ.ne',mul_div_cancel₀ _ s.ha.ne']
  have ir : Function.RightInverse s.invQ s.Q := by
    intro x
    simp [Q,invQ, inv_smul_smul₀ s.hb.ne',inv_smul_smul₀ s.hl.ne',
      smul_inv_smul₀ s.hl.ne',mul_div_cancel₀ _ s.hσ.ne',mul_div_cancel_left₀ _ s.ha.ne']
  refine ⟨⟨s.Q,s.invQ,il,ir⟩,contMDiff_iff_contDiff.mpr ?_,contMDiff_iff_contDiff.mpr ?_⟩
  · change ContDiff ℝ ∞ s.Q
    unfold Q
    simp only [div_eq_mul_inv]
    fun_prop
  · change ContDiff ℝ ∞ s.invQ
    unfold invQ
    simp only [div_eq_mul_inv]
    fun_prop

def markMap (r ξ : ℝ) {ζ : ℝ} (hz : 0 < 1+ζ) : Model ≃ₘ[ℝ] Model := by
  have il : Function.LeftInverse (s.invMark r ξ ζ) (s.mark r ξ ζ) := by
    intro x
    simp [mark,invMark, smul_inv_smul₀ s.hσ.ne',smul_inv_smul₀ s.hl.ne',
      inv_smul_smul₀ s.hl.ne',mul_div_cancel_left₀ _ s.hσ.ne',mul_div_cancel_left₀ _ hz.ne']
  have ir : Function.RightInverse (s.invMark r ξ ζ) (s.mark r ξ ζ) := by
    intro x
    simp [mark,invMark, inv_smul_smul₀ s.hσ.ne',inv_smul_smul₀ s.hl.ne',
      smul_inv_smul₀ s.hl.ne',mul_div_cancel₀ _ s.hσ.ne',mul_div_cancel₀ _ hz.ne']
  refine ⟨⟨s.mark r ξ ζ,s.invMark r ξ ζ,il,ir⟩,
    contMDiff_iff_contDiff.mpr ?_,contMDiff_iff_contDiff.mpr ?_⟩
  · change ContDiff ℝ ∞ (s.mark r ξ ζ)
    unfold mark
    fun_prop
  · change ContDiff ℝ ∞ (s.invMark r ξ ζ)
    unfold invMark
    simp only [div_eq_mul_inv]
    fun_prop

end Rates

variable (G : Physical → Y)

def switch (x : Model) : Model :=
  let z := flip (x.1.2.1 - (16:ℝ) • e)
  ((-6-x.1.1, z, x.1.2.2.2 0, G (x.1.1,z,x.1.2.2) - x.2),
    cons x.1.2.2.1 (tail x.1.2.2.2))

def invSwitch (x : Model) : Model :=
  let W := cons x.1.2.2.1 (tail x.2)
  let t := x.2 0
  let y := -6-x.1.1
  ((y,flip x.1.2.1 + (16:ℝ) • e,t,W),
    G (y,x.1.2.1,t,W) - x.1.2.2.2)

def switchMap (hc : ContDiff ℝ ∞ G) : Model ≃ₘ[ℝ] Model := by
  have il : Function.LeftInverse (invSwitch G) (switch G) := by
    intro x
    simp [switch,invSwitch]
  have ir : Function.RightInverse (invSwitch G) (switch G) := by
    intro x
    simp [switch,invSwitch]
  refine ⟨⟨switch G,invSwitch G,il,ir⟩,
    contMDiff_iff_contDiff.mpr ?_,contMDiff_iff_contDiff.mpr ?_⟩
  · change ContDiff ℝ ∞ (switch G)
    unfold switch
    dsimp only
    refine ContDiff.prodMk ?_ (smooth_cons (by fun_prop) (smooth_tail (by fun_prop)))
    fun_prop
  · change ContDiff ℝ ∞ (invSwitch G)
    unfold invSwitch
    dsimp only
    have hw : ContDiff ℝ ∞ (fun x : Model => cons x.1.2.2.1 (tail x.2)) :=
      smooth_cons (by fun_prop) (smooth_tail (by fun_prop))
    fun_prop

/-- The actual homogeneous system uses the symmetric polar map. -/
def Gph (B : Sample.Polar) (r : ℝ) (p : Physical) : Y :=
  (2:ℝ)⁻¹ • B (inverse r p) (inverse r p)

theorem Gph_smooth (B : Sample.Polar) (r : ℝ) : ContDiff ℝ ∞ (Gph B r) := by
  let L : V →L[ℝ] V →L[ℝ] Y :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have h := smooth_inverse r
  have hc : ContDiff ℝ ∞ (fun _ : Physical => (2:ℝ)⁻¹) := contDiff_const
  exact hc.smul ((L.contDiff.comp h).clm_apply h)

def actualSwitch (B : Sample.Polar) (r : ℝ) := switchMap _ (Gph_smooth B r)

#print axioms Rates.pMap
#print axioms Rates.qMap
#print axioms Rates.markMap
#print axioms actualSwitch
end Closing.Local

