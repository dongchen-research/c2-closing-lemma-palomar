module

public import ClosingVerification.PerturbRowsNext

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The choices of scales for the perturbed rows can be made before
the initial states and the weak rates p and q are supplied. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows
set_option maxHeartbeats 1600000
variable {s τ C H B p q t a A D Δ : ℝ}
  {f : Perturb.Arcs} {g : CellsAt} {X : State}

def sensitivity (s : ℝ) := (s^4)^28
def error (s : ℝ) := (s^4)^32
def hessian (s D : ℝ) := D/s^6
def bound (s D : ℝ) := D*s^3
def target (s B : ℝ) := (B+1)*s^3
def amplitude (s B : ℝ) := 2*B/s^2

/-- All constants for one step, independent of its old-link maps. -/
structure Rates (s τ p q t a C H B D A Δ : ℝ) : Prop where
  cfg : Config (s^4) p q t (sensitivity s) (error s) (hessian s D) (amplitude s B)
  region : Region s (s^4) q τ C H B (amplitude s B)
  stable : 6*q ≤ a
  mpos : 0 < target s B
  msmall : 6001*target s B ≤ bound s D
  lsmall : bound s D ≤ 1/10
  start : |q/s^4-1| ≤ target s B
  finish : |s^4/p-1| ≤ target s B
  arc : B*s^3 ≤ target s B
  loss : 2*hessian s D*(s^4)^3 ≤ target s B
  transfer : (64*error s+81*sensitivity s)/p ≤ target s B*s^4/2
  product : A*s^4 ≤ target s B
  align : sensitivity s ≤ s^4/1024
  obs : sensitivity s ≤ Δ/2*s^4
  ds : bound s D ≤ Δ/5

theorem Rates.step (h : Rates s τ p q t a C H B D A Δ)
    (ho : OldBounds X (s^4) (sensitivity s) (hessian s D) (bound s D))
    (he : ∀ i j, Estimate (s^4) τ (error s) f i j (g j i))
    (hl : Low s τ C H B f)
    (hi : Window.SmallLinks (C*s) (StripOrbit.displacement (s^4) (scalar X)))
    (hp : |Perturb.product (rows X (s^4) τ g 0) (s^4) 4-1| ≤ A*s^4) :
    Step X (s^4) s τ p q t a (sensitivity s) (error s) (hessian s D)
      (amplitude s B) C H B (target s B) (bound s D) g f :=
  ⟨h.cfg,h.region,h.stable,ho,he,hl,hi,hp.trans h.product,h.mpos,h.msmall,
    h.lsmall,h.start,h.finish,h.arc,h.loss,h.transfer⟩

private theorem weak {r : ℝ} (hr : 0 < r) (hs : r ≤ 1)
    (hp : |p/r-1| ≤ r/2) (hq : |q/r-1| ≤ r/2) :
    r/2 ≤ p ∧ r/2 ≤ q ∧ q ≤ 2*r ∧ |r/p-1| ≤ r := by
  have ha (x : ℝ) (hx : |x/r-1| ≤ r/2) : r/2 ≤ x ∧ x ≤ 2*r := by
    rw [abs_le] at hx
    have h₁ := (le_div_iff₀ hr).mp (show 1/2 ≤ x/r by linarith)
    have h₂ := (div_le_iff₀ hr).mp (show x/r ≤ 2 by linarith)
    exact ⟨by linarith,h₂⟩
  have hl := (ha p hp).1
  have hpp : 0 < p := by linarith
  refine ⟨hl,(ha q hq).1,(ha q hq).2,?_⟩
  have he : r/p-1 = -(p/r-1)*(r/p) := by field_simp; ring
  rw [he,abs_mul,abs_neg,abs_of_pos (div_pos hr hpp)]
  have ht : r/p ≤ 2 := (div_le_iff₀ hpp).mpr (by linarith)
  exact (mul_le_mul hp ht (div_pos hr hpp).le (half_pos hr).le).trans_eq (by ring)

private theorem tiny {r μ : ℝ} (hr : 0 < r) (hs : 147456*r ≤ 1)
    (hp : r/2 ≤ p) (hm : r ≤ μ) (hd : r ≤ Δ/2) :
    r^32 ≤ r^28 ∧ r^28 ≤ 1/256 ∧ r^28 + 2*span (r^28) (r^32) ≤ r^2/2 ∧
    (64*r^32+81*r^28)/p ≤ μ*r/2 ∧ r^28 ≤ r/1024 ∧ r^28 ≤ Δ/2*r := by
  have hh : r ≤ 1 := by linarith
  have he : r^32 ≤ r^28 := pow_le_pow_of_le_one hr.le hh (by decide)
  have h₂ : r^28 ≤ r^2 := pow_le_pow_of_le_one hr.le hh (by decide)
  have h₃ : r^28 ≤ r^3 := pow_le_pow_of_le_one hr.le hh (by decide)
  have h₄ : r^28 ≤ r^4 := pow_le_pow_of_le_one hr.le hh (by decide)
  have hb : r^28 ≤ r/1024 := by
    linarith only [h₂,hr,mul_le_mul_of_nonneg_right hs hr.le]
  refine ⟨he,by linarith,?_,?_,hb,h₂.trans ?_⟩
  · unfold span
    linarith only [h₃,he,mul_le_mul_of_nonneg_right hs (sq_nonneg r),sq_nonneg r]
  · apply (div_le_iff₀ (show 0 < p by linarith)).mpr
    have hu : r*r/2 ≤ μ*r/2 := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hr.le) (by norm_num)
    have hμ := hr.trans_le hm
    have hv := mul_le_mul hu hp (half_pos hr).le (by positivity)
    linarith only [h₄,he,hv,mul_le_mul_of_nonneg_right hs (pow_pos hr 3).le,(pow_pos hr 3).le]
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hd hr.le

theorem rates (hτ : 0 < τ) (hC : 0 ≤ C) (hH : 7 + 7*C ≤ H) (hB : 0 ≤ B)
    (hΔ : 0 < Δ) (hD : 147456*(2*B+2) ≤ D) (A : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p q t a : ℝ, |p/s^4-1| ≤ s^4/2 → |q/s^4-1| ≤ s^4/2 →
      0 ≤ t → 512*t ≤ s^4 → 12*s^4 ≤ a → Rates s τ p q t a C H B D A Δ := by
  have hN : 0 < D := by linarith
  have hP : 0 < H := by linarith
  have ev (b c : ℝ) (n : ℕ) (hn : n ≠ 0) (hc : 0 < c) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, b*s^n ≤ c := by
    have ht : Tendsto (fun s : ℝ => b*s^n) (𝓝[>] 0) (𝓝 0) := by
      have hc' : ContinuousAt (fun s : ℝ => b*s^n) 0 := by fun_prop
      have hh : Tendsto (fun s : ℝ => b*s^n) (𝓝 0) (𝓝 (b*0^n)) := hc'
      rw [zero_pow hn,mul_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    exact ht.eventually (ge_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin,ev 147456 1 4 (by decide) (by norm_num),
    ev 1 (Δ/2) 4 (by decide) (by positivity),ev 1 1 1 (by decide) (by norm_num),
    ev H (1/4) 1 (by decide) (by norm_num),ev H τ 1 (by decide) hτ,
    ev D (1/10) 2 (by decide) (by norm_num),ev D (Δ/5) 3 (by decide) (by positivity),
    ev A 1 1 (by decide) (by norm_num)] with s hs hsmall hδ hh hτ₁ hτ₂ hk hl ha p q t a hp hq ht hts has
  simp only [pow_one,one_mul] at hδ hh hτ₁ hτ₂ ha
  have hs : 0 < s := hs
  have hr : 0 < s^4 := by positivity
  have hs₂ : s^4 ≤ s^2 := pow_le_pow_of_le_one hs.le hh (by decide)
  have hs₃ : s^4 ≤ s^3 := pow_le_pow_of_le_one hs.le hh (by decide)
  have hs₄ : s^4 ≤ s := by simpa using pow_le_pow_of_le_one hs.le hh (show 1 ≤ 4 by decide)
  have hs₅ : s^3 ≤ s^2 := pow_le_pow_of_le_one hs.le hh (by decide)
  have hm : s^3 ≤ target s B := by
    unfold target
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hm' := hs₃.trans hm
  obtain ⟨hpl,hql,hqu,hf⟩ := weak hr (hs₄.trans hh) hp hq
  obtain ⟨he,hη,hmargin,htransfer,halign,hobs⟩ := tiny hr hsmall hpl hm' hδ
  have hk' : hessian s D*(s^4)^2 = D*s^2 := by unfold hessian;field_simp
  have he' : (s^4)^32 ≤ 1 := by linarith
  have hsup := (half_le_self hr.le)
  refine ⟨⟨hr,hsmall,hpl,hql,hqu,ht,hts,by unfold error; positivity,he,hη,hk'.trans_le hk,
      ?_,hmargin⟩,⟨hs,hC,hB,hq.trans hsup,?_,hτ₁,hτ₂,?_⟩,by linarith,hr.trans_le hm',?_,?_,
      hq.trans (hsup.trans hm'),hf.trans hm',?_,?_,htransfer,?_,halign,hobs,hl⟩
  · rw [hk']
    have hM : s^4*amplitude s B = 2*B*s^2 := by unfold amplitude;field_simp
    have hu : s^4*error s ≤ s^2 := (mul_le_of_le_one_right hr.le he').trans hs₂
    linarith only [hM,hu,mul_le_mul_of_nonneg_right hD (sq_nonneg s)]
  · linarith only [hs₄,mul_le_mul_of_nonneg_right hH hs.le]
  · unfold amplitude
    exact le_of_eq (by field_simp)
  · unfold target bound
    linarith only [mul_le_mul_of_nonneg_right (show 6001*(B+1) ≤ D by linarith) (pow_pos hs 3).le]
  · exact (mul_le_mul_of_nonneg_left hs₅ hN.le).trans hk
  · unfold target
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_pos hs 3).le
  · have hz : 2*D*s^3 ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hs₅ hN.le]
    calc
      2*hessian s D*(s^4)^3 = 2*D*s^3*s^3 := by unfold hessian;field_simp
      _ ≤ s^3 := mul_le_of_le_one_left (by positivity) hz
      _ ≤ _ := hm
  · calc
      A*s^4 = A*s*s^3 := by ring
      _ ≤ s^3 := mul_le_of_le_one_left (by positivity) ha
      _ ≤ _ := hm

/-- Select the shared nominal plan with room in its scale inequalities
to allow variation of the weak rates and the mark. -/
theorem plans {b R δ : ℝ} {K : Set Concrete.V} (d : Switch.Data Δ) (A : Nominal.Arcs d) (hb : 0 < b) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ m : Family d b R s σ l δ K, ∃ u : Plan m, 512*u.t ≤ s^4 ∧ 12*s^4 ≤ u.a ∧
          m.r.σ*u.t < u.v ∧ m.r.lam*u.t < u.v ∧ u.η = sensitivity s ∧ u.ε = error s := by
  obtain ⟨M,H,hM,hH,hu⟩ := nominal_setup A
  filter_upwards [hu,self_mem_nhdsWithin] with s hs hs'
  have hsp : 0 < s := hs'
  obtain ⟨hB,hS,hE,hR,hC⟩ := hs
  obtain ⟨κ,hsolve,hκ⟩ := (hC.and (show ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ from self_mem_nhdsWithin)).exists
  have hκ' : 0 < κ := hκ
  let t := s^4/512
  let v := κ/4
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v; positivity
  have he (a : ℝ) (ha : 0 < a) : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  filter_upwards [he (b^2) (by positivity),he (κ*t) (by positivity),
    he (v/t) (by positivity)] with σ hb' hs hv' l hl m
  have hσ : m.r.σ*t < v := by rw [m.transverse];exact (lt_div_iff₀ ht).mp hv'
  have hlm : m.r.lam*t < v := by rw [m.contraction];exact (lt_div_iff₀ ht).mp (hl.2.trans hv')
  have hr := pow_pos hsp 4
  refine ⟨⟨A,M,H,(s^4)^28,(s^4)^32,t,12*s^4,v,κ,by linarith [hS.small],hH,ht,
    by unfold t;linarith,by linarith,by linarith [hS.small],hv,by unfold v;linarith,
    ?_,?_,?_,hσ.le,hlm.le,hS,hE,hB,hR,hsolve⟩,?_,le_rfl,hσ,hlm,rfl,rfl⟩
  · rw [m.contraction,m.rate]
    exact (hl.2.trans hb').le
  · rw [m.transverse,div_lt_iff₀ ht]
    exact hs
  · rw [m.contraction,div_lt_iff₀ ht]
    exact hl.2.trans hs
  · change 512*t ≤ s^4
    unfold t
    linarith

#print axioms rates
#print axioms Rates.step
#print axioms plans
end Closing.Fold.Perturb
