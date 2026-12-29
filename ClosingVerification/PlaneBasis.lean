module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! A continuous conformal basis near the nominal clockwise plane step.
Use the first basis vector and the normalized traceless part applied to it. -/
noncomputable section
namespace Closing.Saddle.Clock
open Filter Topology
set_option maxHeartbeats 1200000
abbrev V := ℝ × ℝ

structure Entries where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Entries
variable (m : Entries)

def mid := (m.a + m.d)/2
def gap := (m.a - m.d)/2
def rad := -(m.gap^2 + m.b*m.c)
def freq := -Real.sqrt m.rad
def modulus := Real.sqrt (m.mid^2 + m.freq^2)
def cos := -m.mid / m.modulus
def sin := -m.freq / m.modulus
def tilt := m.gap / m.freq
def scale := m.c / m.freq

def action (x : V) : V := (m.a*x.1 + m.b*x.2,m.c*x.1 + m.d*x.2)
def basis (x : V) : V := (x.1 + m.tilt*x.2,m.scale*x.2)
def rotated (x : V) : V := (m.cos*x.1 - m.sin*x.2,m.sin*x.1 + m.cos*x.2)

theorem frequency (h : 0 < m.rad) : m.freq < 0 ∧ m.freq^2 = m.rad :=
  ⟨neg_neg_of_pos (Real.sqrt_pos.2 h),by rw [freq,neg_sq,Real.sq_sqrt h.le]⟩

theorem norm_data (h : 0 < m.rad) :
    0 < m.modulus ∧ m.cos^2 + m.sin^2 = 1 ∧ 0 < m.sin := by
  have hf := (m.frequency h).1
  have hp : 0 < m.mid^2 + m.freq^2 := by nlinarith [sq_nonneg m.mid]
  have ht : 0 < m.modulus := Real.sqrt_pos.2 hp
  refine ⟨ht,?_,div_pos (neg_pos.mpr hf) ht⟩
  rw [cos,sin,div_pow,div_pow,neg_sq,neg_sq,← add_div,modulus,Real.sq_sqrt hp.le,div_self hp.ne']

theorem change_basis (h : 0 < m.rad) (x : V) :
    m.action (m.basis x) = m.basis ((-m.modulus) • m.rotated x) := by
  have hm := (m.norm_data h).1.ne'
  obtain ⟨hf,he⟩ := m.frequency h
  have hn := hf.ne
  have hb : m.b * m.c = -m.freq^2 - m.gap^2 := by rw [he,rad]; ring
  have ha : m.a = m.mid + m.gap := by unfold mid gap; ring
  have hd : m.d = m.mid - m.gap := by unfold mid gap; ring
  have hr : (-m.modulus) • m.rotated x =
      (m.mid*x.1-m.freq*x.2,m.freq*x.1+m.mid*x.2) := by
    apply Prod.ext <;> simp only [rotated,cos,sin,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> ring
  rw [hr]
  apply Prod.ext <;> simp only [action,basis,tilt,scale,ha,hd] <;> field_simp
  · linear_combination x.2 * hb
  · ring

def equiv (h : 0 < m.rad) (hc : m.c < 0) : V ≃L[ℝ] V :=
  let hs : m.scale ≠ 0 := div_ne_zero hc.ne (m.frequency h).1.ne
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := m.basis
    invFun := fun x => (x.1 - m.tilt*(x.2/m.scale),x.2/m.scale)
    left_inv := by
      intro x
      simp [basis,hs]
    right_inv := by
      intro x
      simp [basis]
      exact Prod.ext rfl (by dsimp; field_simp)
    map_add' := by
      intro x y
      ext <;> simp [basis] <;> ring
    map_smul' := by
      intro c x
      ext <;> simp [basis] <;> ring
  } : V ≃ₗ[ℝ] V)

theorem nominal {β u v : ℝ} (hb : 0 < β) (hv : 0 < v) (hu : u^2 + v^2 = 1)
    (hm : m = ⟨-β*u,β*v,-β*v,-β*u⟩) :
    0 < m.rad ∧ m.c < 0 ∧ m.modulus = β ∧ m.cos = u ∧ m.sin = v ∧
      m.tilt = 0 ∧ m.scale = 1 ∧ m.basis = id := by
  have hf : m.gap = 0 := by simp [hm,gap]
  have hd : m.mid = -β*u := by rw [mid,hm]; dsimp; ring
  have hr : m.rad = (β*v)^2 := by rw [rad,hf,hm]; dsimp; ring
  have hs : m.freq = -(β*v) := by rw [freq,hr,Real.sqrt_sq (by positivity)]
  have hp : m.modulus = β := by
    rw [modulus,hd,hs,show (-β*u)^2 + (-(β*v))^2 = β^2 by
      linear_combination β^2 * hu,Real.sqrt_sq hb.le]
  have ht : m.tilt = 0 := by rw [tilt,hf,zero_div]
  have hz : m.scale = 1 := by
    rw [scale,hs,hm]
    dsimp
    rw [neg_mul,div_self (neg_ne_zero.mpr (mul_ne_zero hb.ne' hv.ne'))]
  refine ⟨by rw [hr]; positivity,by rw [hm]; dsimp; exact mul_neg_of_neg_of_pos (by linarith) hv,
    hp,?_,?_,ht,hz,?_⟩
  · rw [cos,hp,hd]; field_simp
  · rw [sin,hp,hs]; field_simp
  · funext x
    simp [basis,ht,hz]

variable {P : Type} [TopologicalSpace P] {p : P} {g : P → Entries}
theorem continuous_parameters
    (ha : ContinuousAt (fun q => (g q).a) p) (hb : ContinuousAt (fun q => (g q).b) p)
    (hc : ContinuousAt (fun q => (g q).c) p) (hd : ContinuousAt (fun q => (g q).d) p)
    (hp : 0 < (g p).rad) (hn : (g p).c < 0) :
    ContinuousAt (fun q => (g q).modulus) p ∧
    ContinuousAt (fun q => (g q).cos) p ∧ ContinuousAt (fun q => (g q).sin) p ∧
    ContinuousAt (fun q => (g q).tilt) p ∧ ContinuousAt (fun q => (g q).scale) p ∧
    ∀ᶠ q in 𝓝 p, 0 < (g q).rad ∧ (g q).c < 0 := by
  have h₁ : ContinuousAt (fun q => (g q).mid) p := (ha.add hd).div_const _
  have h₂ : ContinuousAt (fun q => (g q).gap) p := (ha.sub hd).div_const _
  have h₃ : ContinuousAt (fun q => (g q).rad) p := ((h₂.pow 2).add (hb.mul hc)).neg
  have h₄ : ContinuousAt (fun q => (g q).freq) p := h₃.sqrt.neg
  have h₅ : ContinuousAt (fun q => (g q).modulus) p := ((h₁.pow 2).add (h₄.pow 2)).sqrt
  have h₆ := ((g p).norm_data hp).1.ne'
  have h₇ := ((g p).frequency hp).1.ne
  exact ⟨h₅,h₁.neg.div h₅ h₆,h₄.neg.div h₅ h₆,h₂.div h₄ h₇,hc.div h₄ h₇,
    (h₃.eventually (lt_mem_nhds hp)).and (hc.eventually (gt_mem_nhds hn))⟩


def turns : ℝ := Real.arccos m.cos / (2 * Real.pi)

theorem at_turns (h : 0 < m.rad) (x : V) :
    m.rotated x =
      (Real.cos (2*Real.pi*m.turns)*x.1 - Real.sin (2*Real.pi*m.turns)*x.2,
       Real.sin (2*Real.pi*m.turns)*x.1 + Real.cos (2*Real.pi*m.turns)*x.2) := by
  obtain ⟨_,h₁,h₂⟩ := m.norm_data h
  have hs : 1 - m.cos^2 = m.sin^2 := by linarith
  have hu : -1 ≤ m.cos := by nlinarith [sq_nonneg m.sin]
  have hv : m.cos ≤ 1 := by nlinarith [sq_nonneg m.sin]
  have he : 2*Real.pi*m.turns = Real.arccos m.cos := by
    unfold turns
    have hp := Real.pi_pos
    field_simp
  rw [he,Real.cos_arccos hu hv,Real.sin_arccos,hs,Real.sqrt_sq h₂.le]
  rfl

theorem varies_turns (hc : ContinuousAt (fun q => (g q).cos) p) :
    ContinuousAt (fun q => (g q).turns) p :=
  (Real.continuous_arccos.continuousAt.comp hc).div_const _

#print axioms at_turns
#print axioms varies_turns

#print axioms change_basis
#print axioms equiv
#print axioms nominal
#print axioms continuous_parameters
end Entries
end Closing.Saddle.Clock
