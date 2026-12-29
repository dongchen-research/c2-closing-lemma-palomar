module

public import ClosingVerification.DataClock
public import ClosingVerification.DataInputs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal PerturbImplicit StripObserved
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}
    {k : ℕ} {θ ρ : ℝ} {j : StripStep.Entry} {m : Functions e g}

namespace Functions
open Passage Saddle
variable {B A β γ t ω : ℝ} {x : DataPoint}
    {F : VP → Saddle.Path k (ℝ × Angular.Y) (ℝ × Clock × Angular.Y)}
    {G : VQ → Saddle.Path k (Concrete.Z × Angular.Y) (ℝ × ℝ × Angular.Y)}

theorem relation (hb : 0 < β) (hg : 0 < γ) (k : ℕ) :
    ((-β)^k)⁻¹ = (γ/β)^k*((-γ)^k)⁻¹ := by
  rw [← inv_pow,←inv_pow,←mul_pow]
  congr 1
  field_simp

theorem radial_scale (hb : 0 < β) (hg : 0 < γ) (B : ℝ) (k : ℕ) (v : ℝ) :
    (γ/β)^k*(v/(γ/B)^k) = v/(β/B)^k := by
  rw [div_pow,div_pow,div_pow,div_div_eq_mul_div,div_div_eq_mul_div]
  field_simp

theorem rate_sq (hb : 0 < β) (hg : 0 < γ) (k : ℕ) :
    (((-β)^k)^2)⁻¹ = ((γ/β)^k)^2 * (γ^(2*k))⁻¹ := by
  rw [← inv_pow,relation hb hg,mul_pow]
  have h : ((-γ)^k)^2 = γ^(2*k) := by rw [←pow_mul,mul_comm k,pow_mul,neg_sq,pow_mul]
  rw [inv_pow,h]

def tip {S U : Type} {k : ℕ} (P : S × U → Saddle.Path k S U) (y : S × U) :=
  (sAt P k y,uAt P 0 y)

theorem tip_eq {S U : Type} {k : ℕ} (P : S × U → Saddle.Path k S U) : tip P = terminal P := by
  have h0 : cut k 0 = 0 := Fin.ext (by simp [cut])
  have hn : cut k k = Fin.last k := Fin.ext (by simp [cut])
  funext x
  rw [tip,sAt,uAt,h0,hn];rfl

theorem adjusted (hi : IdentityAt e g m.o m.h θ (γ/β) k j)
    (hb : 0 < β) (hg : 0 < γ) (hr : |(γ/β)^k| ≤ 2)
    (hh : m.h = (-β)^k) (hp : m.pRate = (β/A)^k) (hq : m.qRate = (β/B)^k)
    (ht : m.t = t^k) (hm : m.P = tip F) (hn : m.Q = tip G)
    (h₁ : BoxForm.Terminals (LinearIsometryEquiv.refl ℝ ℝ) F m.sp m.up x β A t ω)
    (h₂ : BoxForm.Terminals (rotation θ) G m.sq' m.uq x γ B t ω)
    (h₃ : NormJet (fun y => m.sp y - ((1,0) : Fold.Left)) x ω)
    (h₄ : NormJet (fun y => m.sq' y - viewQ ((Local.e,0) : Fold.Right)) x ω) :
    m.LocalBounds j x (4*ω) := by
  have he := h₃.nonneg
  have he' : ω ≤ 4*ω := by linarith
  have hP (y : DataPoint) : m.first y = (sAt F k (pair m.sp m.up y),uAt F 0 (pair m.sp m.up y)) := by
    rw [first,hm];rfl
  have hQ (y : DataPoint) : m.second y = (sAt G k (pair m.sq' m.uq y),uAt G 0 (pair m.sq' m.uq y)) := by
    rw [second,hn];rfl
  constructor
  · refine (((h₁.clock.add h₃.fst).opposite).mono (by linarith)).change_eq ?_
    intro y
    have hI (a : ℝ) : (LinearIsometryEquiv.refl ℝ ℝ)^[k] a = a := by
      change (id : ℝ → ℝ)^[k] a = a
      simp
    simp only [Pi.add_apply,Prod.fst_sub,hI,clockLoss,hP,hh,smul_eq_mul]
    ring
  · have hv : NormJet (fun y => (m.sq' y).1 - zRead Local.e) x ω := h₄.fst
    refine (NormJet.adjust_plane _ _ h₂.clock hv hr (relation hb hg k)).change_eq ?_
    intro y
    rw [planeLoss,hQ,hh,hi.direction,hi.radial];rfl
  · refine (h₁.scalar.opposite.mono he').change_eq ?_
    intro y
    rw [tLoss,hP,hh,hp]
    simp only [up,smul_eq_mul,div_eq_inv_mul,neg_sub]
  · have hv := NormJet.adjust_scalar h₂.scalar hr (relation hb hg k)
    refine (hv.mono (by linarith)).change_eq ?_
    intro y
    rw [radial_scale hb hg,vLoss,hQ,hq,hh];rfl
  · refine (h₁.left.mono he').change_eq ?_
    intro y
    have h : ((-β)^k)^2 = β^(2*k) := by rw [←pow_mul,mul_comm k,pow_mul,neg_sq,pow_mul]
    rw [pTail,hP,hh,h]
  · have hr' : |((γ/β)^k)^2| ≤ 4 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num)
    refine ((h₂.left.scale _).mono (mul_le_mul_of_nonneg_right hr' he)).change_eq ?_
    intro y
    rw [qTail,hQ,hh,rate_sq hb hg,smul_smul]
  · refine (h₁.right.mono he').change_eq ?_
    intro y
    rw [hP,ht]
  · refine (h₂.right.mono he').change_eq ?_
    intro y
    rw [hQ,ht]

#print axioms adjusted
end Functions
end Closing.StripDomain
