module

public import OvalAlgebra

@[expose] public section
/-! Open estimates for all real plane sections simultaneously. -/
noncomputable section
namespace Closing.ExplicitOval
open Filter Topology

namespace Coeff
abbrev Vec := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def toVec (k : Coeff) : Vec := (k.a,k.d,k.s,k.m,k.n,k.e,k.f)
def ofVec (x : Vec) : Coeff :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩

abbrev Args := Vec × ℝ × ℝ
def good (k : Coeff) (C τ Δ : ℝ) : Prop :=
  k.admissible ∧ C ≠ 0 ∧ ∀ t H : ℝ, k.eqn C τ t H →
    |t|+|H| < Δ ∧ 0 < C*k.R C t H ∧ |k.J C τ t H| < 4*k.a^2

theorem evpos {E : Type} [TopologicalSpace E] {e : E} {f : E → ℝ}
    (h : Continuous f) (hp : 0 < f e) : ∀ᶠ x in 𝓝 e, 0 < f x :=
  tendsto_const_nhds.eventually_lt h.continuousAt hp

theorem open_admissible (k : Coeff) (C : ℝ) (hk : k.admissible) (hc : C ≠ 0) :
    ∀ᶠ x : Args in 𝓝 (k.toVec,C,0), (ofVec x.1).admissible ∧ x.2.1 ≠ 0 := by
  let x₀ : Args := (k.toVec,C,0)
  have pos {f : Args → ℝ} (h : Continuous f) (h₀ : 0 < f x₀) :
      ∀ᶠ x in 𝓝 x₀, 0 < f x := evpos h h₀
  have hA := pos (f := fun x => (ofVec x.1).a) (by unfold ofVec; fun_prop) hk.1
  have hD := pos (f := fun x => (ofVec x.1).d) (by unfold ofVec; fun_prop) hk.2.1
  have hS := pos (f := fun x => (ofVec x.1).s) (by unfold ofVec; fun_prop) hk.2.2.1
  have h₁ := pos (f := fun x => (ofVec x.1).s*(ofVec x.1).a-1)
    (by unfold ofVec; fun_prop) (sub_pos.mpr hk.2.2.2.1)
  have h₂ := pos (f := fun x =>
    let q := ofVec x.1
    4*(q.s*q.a-1)*(q.s*q.n+q.d*q.f-1) - (q.s*q.m+q.d*q.e)^2)
    (by dsimp only [ofVec]; fun_prop) (sub_pos.mpr hk.2.2.2.2)
  have hc' : ∀ᶠ x : Args in 𝓝 x₀, x.2.1 ≠ 0 :=
    (show ContinuousAt (fun x : Args => x.2.1) x₀ by fun_prop).eventually_ne hc
  filter_upwards [hA,hD,hS,h₁,h₂,hc'] with x ha hd hs h₃ h₄ hcx
  exact ⟨⟨ha,hd,hs,sub_pos.mp h₃,sub_pos.mp h₄⟩,hcx⟩

theorem small (k : Coeff) (C ε : ℝ) (hk : k.admissible) (hε : 0 < ε) :
    ∀ᶠ x : Args in 𝓝 (k.toVec,C,0), (ofVec x.1).admissible → 0 < x.2.2 →
      ∀ t H : ℝ, (ofVec x.1).eqn x.2.1 x.2.2 t H → ((t,H) : Oval.Plane) ∈ Metric.ball 0 ε := by
  let f (x : Args) := 4*(ofVec x.1).d*ε^2 - x.2.2*(1+x.2.1^2)^2*(ofVec x.1).s^2
  have hf : Continuous f := by unfold f ofVec; fun_prop
  have hp : 0 < f (k.toVec,C,0) := by
    have hd := hk.2.1
    simp only [f,ofVec,toVec,zero_mul,sub_zero]
    positivity
  filter_upwards [evpos hf hp] with x hx
  intro hq ht t H he
  have hbound := ((ofVec x.1).shrink hq _ _ _ _ ht he).trans_lt (sub_pos.mp hx)
  have hd := hq.2.1
  have h : t^2 + H^2 < ε^2 :=
    (mul_lt_mul_iff_right₀ (show 0 < 4*(ofVec x.1).d by positivity)).mp hbound
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_lt (abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg H]) hε.le))
    (abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg t]) hε.le))

theorem good_eventually (k : Coeff) (C Δ : ℝ) (hk : k.admissible) (hc : C ≠ 0) (hΔ : 0 < Δ) :
    ∀ᶠ x : Args in 𝓝 (k.toVec,C,0), 0 < x.2.2 → (ofVec x.1).good x.2.1 x.2.2 Δ := by
  let x₀ : Args := (k.toVec,C,0)
  let f (p : Args × Oval.Plane) := Δ-(|p.2.1|+|p.2.2|)
  let r (p : Args × Oval.Plane) := p.1.2.1*(ofVec p.1.1).R p.1.2.1 p.2.1 p.2.2
  let j (p : Args × Oval.Plane) :=
    4*(ofVec p.1.1).a^2 - |(ofVec p.1.1).J p.1.2.1 p.1.2.2 p.2.1 p.2.2|
  have hf : Continuous f := by unfold f; fun_prop
  have hr : Continuous r := by unfold r R ofVec; fun_prop
  have hj : Continuous j := by unfold j J R K ofVec; fun_prop
  have hf₀ : 0 < f (x₀,0) := by simpa [f] using hΔ
  have hr₀ : 0 < r (x₀,0) := by
    change 0 < C*k.R C 0 0
    simpa [R,sq,mul_assoc,mul_left_comm,mul_comm] using mul_pos hk.2.2.1 (sq_pos_of_ne_zero hc)
  have hj₀ : 0 < j (x₀,0) := by
    change 0 < 4*k.a^2 - |k.J C 0 0 0|
    have ha := hk.1
    rw [J_origin,zero_mul,zero_mul,zero_mul,abs_zero,sub_zero]
    positivity
  have joint : ∀ᶠ p : Args × Oval.Plane in 𝓝 (x₀,0), 0 < f p ∧ 0 < r p ∧ 0 < j p :=
    (evpos hf hf₀).and ((evpos hr hr₀).and (evpos hj hj₀))
  rw [nhds_prod_eq,Filter.eventually_prod_iff] at joint
  obtain ⟨U,hU,V,hV,hjoint⟩ := joint
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hU,k.open_admissible C hk hc,k.small C ε hk hε] with x hx hx' hs
  intro ht
  refine ⟨hx'.1,hx'.2,?_⟩
  intro t H he
  obtain ⟨h₁,h₂,h₃⟩ := hjoint hx (hb (hs hx'.1 ht t H he))
  exact ⟨sub_pos.mp h₁,h₂,sub_pos.mp h₃⟩

end Coeff
#print axioms Coeff.good_eventually
end Closing.ExplicitOval
