module

public import ClosingVerification.PassageNormalizedJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The strict margins in the saddle estimates have a common open
neighborhood for the two weak rates and the nonlinear perturbation. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open Local.Split Passage
open scoped NNReal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
variable {b A Λ σ a t R M C H K ω : ℝ}

def jetCost (R : ℝ) := R+3
def jetMass (M R : ℝ) := 4*M+2*M*R+1
def jetBound (M R : ℝ) := (2*M)^2*R*R+2

structure Strict (b A Λ σ a t R M ω : ℝ) : Prop where
  hb : 0 < b
  hA : 1 < A
  hΛ : 0 < Λ
  hR : 1 ≤ R
  hM : 1 ≤ M
  ha : 0 ≤ a
  ht : 0 < t
  order : a < b
  ds : a^2 ≤ t
  du : b^2/A < t
  gs : a^2 < b/A
  slope : A*(2*σ) < b
  low : 2*Λ < b^2
  high : 2*σ ≤ t
  fastS : (2*Λ/b^2)*(2*M*R) < ω
  fastU : (2*σ/t)*(2*M*R) ≤ ω
  hw : 0 < ω

private abbrev RatesAt := ℝ≥0 × ℝ × ℝ

theorem Strict.budgets (h : Strict b A Λ σ a t R M ω) :
    ∀ᶠ ε : ℝ≥0 in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (b,A),
      BoxForm.Budget z.1 z.2 Λ σ a t R M (jetCost R) (jetMass M R) (jetBound M R) ω ε := by
  let x : RatesAt := (0,b,A)
  have hb := h.hb
  have hA := zero_lt_one.trans h.hA
  have hR := zero_le_one.trans h.hR
  have hM := zero_le_one.trans h.hM
  have hgap : 1-A⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ h.hA)).ne'
  have hs : 1-A*(2*σ)/b ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hb).mpr h.slope)).ne'
  have he (u v : RatesAt → ℝ) (hu : ContinuousAt u x) (hv : ContinuousAt v x) (ht : u x < v x) :
      ∀ᶠ y in 𝓝 x, u y < v y := hu.eventually_lt hv ht
  have ho := he (fun y => a) (fun y => y.2.1)
    continuousAt_const (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) (h.order)
  have hd := he (fun y => y.2.1^2/y.2.2) (fun y => t)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (h.du)
  have hg := he (fun y => a^2) (fun y => y.2.1/y.2.2)
    continuousAt_const (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) (h.gs)
  have ha := he (fun y => y.2.2⁻¹*(y.1:ℝ)*R) (fun y => 1/2)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by norm_num [x])
  have hl := he (fun y => 2*(y.1:ℝ)*R) (fun y => Λ)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simpa [x] using h.hΛ)
  have ht := he (fun y => σ*(2*(y.1:ℝ)*R)) (fun y => 1/2)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by norm_num [x])
  have hpp := he (fun y => y.2.2*(2*σ)) (fun y => y.2.1)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) (h.slope)
  have hs₁ := he (fun y => 2*Λ) (fun y => y.2.1^2)
    continuousAt_const (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) (h.low)
  have hk := he (fun y => (2*M)^2*stableFactor (y.1:ℝ) y.2.1 R*R) (fun y => jetBound M R)
    (by unfold stableFactor; fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simp [x,stableFactor,jetBound])
  have hj := he (fun y => 2*(y.1:ℝ)*(jetBound M R)*(2*M*R)) (fun y => 1/2)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by norm_num [x])
  have hc := he (fun y => unstableFactor (y.1:ℝ) y.2.2⁻¹ R) (fun y => jetCost R)
    (by unfold unstableFactor; fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simp [x,unstableFactor,jetCost])
  have hc₁ := he (fun y => 1/(1-(1/2+2*(y.1:ℝ)))) (fun y => jetCost R)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by norm_num [x,jetCost]; linarith)
  have hh := he (fun y => (2*M)/(1-(1/2+2*(y.1:ℝ)))) (fun y => jetMass M R)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by norm_num [x,jetMass]; linarith [mul_nonneg hM hR])
  have hh₁ := he (fun y => mixedFactor (y.1:ℝ) y.2.2⁻¹ y.2.1 R*M + unstableFactor (y.1:ℝ) y.2.2⁻¹ R*(2*M)) (fun y => jetMass M R)
    (by unfold mixedFactor stableFactor unstableFactor; fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simp [x,mixedFactor,unstableFactor,jetMass]; linarith)
  have hw := he (fun y => 2*M*(((y.1:ℝ)*stableFactor (y.1:ℝ) y.2.1 R)/y.2.1*R)) (fun y => ω)
    (by unfold stableFactor; fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simpa [x] using h.hw)
  have hw₁ := he (fun y => Real.exp (2*(2*(y.1:ℝ)*jetBound M R)*(2*M*R))*(2*(2*(y.1:ℝ)*jetBound M R)*((2*M*R)*M + ((y.2.2*(2*σ)/y.2.1)/(1-y.2.2*(2*σ)/y.2.1))))) (fun y => ω)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simpa [x] using h.hw)
  have hf := he (fun y => (2*Λ/y.2.1^2)*(2*M*R)) (fun y => ω)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (h.fastS)
  have hh₂ := he (fun y => (2*(y.1:ℝ)*(2/(1-(1/2+2*(y.1:ℝ))))^2/(1-(1/2+2*(y.1:ℝ))))*(2*M)^2) (fun y => ω)
    (by fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simpa [x] using h.hw)
  have hh₃ := he (fun y => Real.exp (2*(y.1:ℝ)*R/y.2.2⁻¹)*(jetCost R*(2*(y.1:ℝ))*(jetCost R*(2*(y.1:ℝ))+2/(1-y.2.2⁻¹))*((stableFactor (y.1:ℝ) y.2.1 R*M)^2 + jetMass M R^2))) (fun y => ω)
    (by unfold stableFactor; fun_prop (disch := norm_num [x,hb.ne',hA.ne',hgap,hs])) continuousAt_const (by simpa [x] using h.hw)
  have hk' : 1 ≤ jetBound M R := by
    unfold jetBound
    linarith [show 0 ≤ (2*M)^2*R*R by positivity]
  have hc' : 1 ≤ jetCost R := by unfold jetCost;linarith
  have hh' : ∀ᶠ y in 𝓝 x, BoxForm.Budget y.2.1 y.2.2 Λ σ a t R M
      (jetCost R) (jetMass M R) (jetBound M R) ω y.1 := by
    filter_upwards [ho,hd,hg,ha,hl,ht,hpp,hs₁,hk,hj,hc,hc₁,hh,hh₁,hw,hw₁,hf,hh₂,hh₃] with y ho hd hg ha hl ht hpp hs₁ hk hj hc hc₁ hh hh₁ hw hw₁ hf hh₂ hh₃
    exact ⟨hR,hM,h.ha,h.ht,ho.le,h.hM,h.ds,hd.le,hg.le,ha.le,hl.le,ht.le,hpp,hs₁.le,h.high,
      hk',hk.le,hj.le,hc',hc.le,hc₁.le,hh.le,hh₁.le,hw.le,hw₁.le,hf.le,h.fastU,hh₂.le,hh₃.le⟩
  rw [show x = (0,b,A) by rfl, nhds_prod_eq] at hh'
  exact hh'.curry


theorem small_strict (hb : 0 < b) (hb' : b ≤ 1/100000) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ M R ω : ℝ, 1 ≤ M → 1 ≤ R → 0 < ω →
      ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
        Strict b (b/s^4) (2*l) (2*σ) (12*s^4) (s^4/512) R M ω := by
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, 12*s^4 < b :=
    ((show Continuous (fun s : ℝ => 12*s^4) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,self_mem_nhdsWithin] with s hsb hpos M R ω hM hR hw
  have hs : 0 < s := hpos
  have hr := pow_pos hs 4
  have ht : 0 < s^4/512 := by positivity
  have hA : 1 < b/s^4 := (lt_div_iff₀ hr).mpr (by linarith)
  have hds : (12*s^4)^2 ≤ s^4/512 := by
    linarith only [mul_le_mul_of_nonneg_right (hsb.le.trans hb') hr.le, hr]
  have hdu : b^2/(b/s^4) < s^4/512 := by
    rw [show b^2/(b/s^4) = b*s^4 by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hb' hr.le, hr]
  have hgs : (12*s^4)^2 < b/(b/s^4) := by
    rw [show b/(b/s^4) = s^4 by field_simp]
    linarith
  have ev (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : f 0 < c) :
      ∀ᶠ σ : ℝ in 𝓝[>] 0, f σ < c :=
    (hf.continuousAt.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [
    ev (fun σ => (b/s^4)*(2*(2*σ))) (by fun_prop) b (by simpa),
    ev (fun σ => 2*(2*σ)) (by fun_prop) (b^2) (by simp; positivity),
    ev (fun σ => 2*(2*σ)) (by fun_prop) (s^4/512) (by simpa),
    ev (fun σ => (2*(2*σ)/b^2)*(2*M*R)) (by fun_prop) ω (by simpa),
    ev (fun σ => (2*(2*σ)/(s^4/512))*(2*M*R)) (by fun_prop) ω (by simpa)]
    with σ hsl hlo hh hfs hfu l hl
  have hlt : 2*(2*l) < 2*(2*σ) := by linarith [hl.2]
  exact ⟨hb,hA,mul_pos (by norm_num) hl.1,hR,hM,by positivity,ht,hsb,hds,hdu,hgs,hsl,
    hlt.trans hlo,hh.le,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlt.le (sq_nonneg _))
      (by have := zero_le_one.trans hM; have := zero_le_one.trans hR; positivity)) hfs,hfu.le,hw⟩

#print axioms Strict.budgets
#print axioms small_strict
end Closing.Fold.Perturb
