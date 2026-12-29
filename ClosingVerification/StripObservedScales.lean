module

public import ClosingVerification.StripObservedSharp
public import ClosingVerification.StripTerminal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Three enlarged scales for the *same* mixed switch and a fourth
terminal estimate. There is no assumption on a later link or level. -/
noncomputable section
namespace Closing.StripObserved
open Filter Topology Function Carry Filtration DigitsReal StripOrbit
open StripGate StripPeriodic Angular Global Local Local.Escape Local.Escape.FilterData Mixed Center
set_option maxHeartbeats 1700000

section Raw
variable {Δ s A B β γ E U V t v : ℝ} {d : Switch.Data Δ}
    {P Q : Model} {n m k : ℕ}

/-- Signed translation of both observables. -/
def SharpRaw (d : Switch.Data Δ) (s E β ρ U V : ℝ) (k : ℕ) (P Q : Model) : Prop :=
  |ρ^k-1| ≤ 7*s^9 ∧ ∃ (x : Concrete.V) (u : Angular.U),
    ((-β)^k)⁻¹ • Center.observe (s^4) (axis u) = s^5 • (U,V) ∧
    P.1.1 = (-β)^k*x.1 ∧ zRead Q.1.2.1 = (-β)^k • x.2.1 ∧
    pair P Q = switchPair (s^4) (axis u + (-β)^k • Sample.inputs x) ∧
    ‖Global.equations d x‖ ≤ E*s^9*(1+‖x‖+‖x‖^2)

theorem centered (u : Angular.U) (x : Concrete.V) {h : ℝ} (hh : h ≠ 0)
    (hs : h⁻¹ • Center.observe (s^4) (axis u) = s^5 • (U,V))
    (hc : pair P Q = switchPair (s^4) (axis u + h • Sample.inputs x))
    (ht : |t - h⁻¹ * P.1.2.2.1| ≤ E) (hv : |v - h⁻¹ * Q.1.2.2.1| ≤ E) :
    ‖(1-t-s^5*U,v-s^5*V) - Closing.Gate.read (s^4) x‖ ≤ E := by
  have hu := congrArg (fun p : ℝ × ℝ => h⁻¹ • p) hc
  rw [switch_linear,smul_add,inv_smul_smul₀ hh] at hu
  have hu' := congrArg Prod.fst hu
  have hv' := congrArg Prod.snd hu
  have hs' := congrArg Prod.fst hs
  have hs'' := congrArg Prod.snd hs
  change h⁻¹*(0-(switchPair (s^4) (axis u)).1) = s^5*U at hs'
  change h⁻¹*(switchPair (s^4) (axis u)).2 = s^5*V at hs''
  change h⁻¹*P.1.2.2.1 = h⁻¹*(switchPair (s^4) (axis u)).1 +
    (switchPair (s^4) (Sample.inputs x)).1 at hu'
  change h⁻¹*Q.1.2.2.1 = h⁻¹*(switchPair (s^4) (axis u)).2 +
    (switchPair (s^4) (Sample.inputs x)).2 at hv'
  rw [Prod.norm_def]
  apply max_le
  · change |1-t-s^5*U - (1-(switchPair (s^4) (Sample.inputs x)).1)| ≤ _
    rw [abs_le];constructor <;> linarith only [abs_le.mp ht,hu',hs']
  · change |v-s^5*V - (switchPair (s^4) (Sample.inputs x)).2| ≤ _
    rw [abs_le];constructor <;> linarith only [abs_le.mp hv,hv',hs'']

theorem SharpRaw.gate (h : SharpRaw d s E β (γ/β) U V k P Q)
    (hs : 0 < s) (hE : 35 ≤ E) (he : 7*s^9 ≤ 1/16)
    (hb : 0 < β) (hb' : β ≤ 1/16) (hg : 0 < γ) (hg' : γ ≤ 1/16)
    (hA : 0 < A) (hB : 0 < B) (hn : k ≤ n) (hm : k ≤ m)
    (hend : Endpoints β γ A B (s^9) n m k P Q t v) :
    SharpGate d s (E*s^9) U V (n,m) k (1-t/(β/A)^k) (v/(β/B)^k) := by
  obtain ⟨hr,x,u,hu,hp,hq,hc,hf⟩ := h
  obtain ⟨h₁,⟨z,h₂⟩,h₃⟩ := hend
  have he' : s^9 ≤ 7*s^9 := by linarith [pow_pos hs 9]
  have hd : 5*(7*s^9) ≤ E*s^9 := by linarith only [mul_le_mul_of_nonneg_right hE (pow_pos hs 9).le]
  have hd' : s^9 ≤ E*s^9 := by linarith
  have ht := scalar_gate hb hb' hn (he'.trans he) hd' h₁
  have hz := plane_gate z hb hg hg' hm he hd hr (h₂.trans he')
  have hβ : (-β)^k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  rw [hp,inv_mul_cancel_left₀ hβ] at ht
  simp only [hq,inv_smul_smul₀ hβ] at hz
  refine ⟨x,ht,hz.1,hf,?_⟩
  intro hn' hm'
  obtain ⟨ht',hv'⟩ := h₃ hn' hm'
  exact ⟨⟨z,hz.2 hm'⟩,(centered u x hβ hu hc
    (weak_scalar hb hA ht') (weak_scalar hb hB hv')).trans hd'⟩


theorem SharpRaw.coarse (h : SharpRaw d s E β (γ/β) U V k P Q)
    (hs : 0 < s) (he : 7*s^4 ≤ 1) (he' : E*s^4 ≤ 5) (hu : |U| ≤ 1) (hv : |V| ≤ 1) :
    RawSwitch d (5*s) (s^4) β (s^5) (γ/β) k P Q := by
  obtain ⟨hr,x,u,hshift,hp,hq,hc,hf⟩ := h
  refine ⟨hr.trans ?_,x,u,?_,hp,hq,hc,hf.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he (pow_pos hs 5).le]
  · rw [hshift,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hs 5)]
    exact mul_le_of_le_one_right (pow_pos hs 5).le (by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact max_le hu hv)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right he' (pow_pos hs 5).le]

def FourDepths (d : Switch.Data Δ) (b δ D : ℝ) : Prop :=
    ∀ {t r ε β γ : ℝ} {n m k : ℕ} {P Q : Model},
    0 ≤ r → r ≤ 1 → t*r ≤ δ → ε ≤ 1/16 → 5*ε ≤ t*r →
    b/2 ≤ β → β ≤ 1/16 → 0 < γ → γ ≤ 1/16 → k ≤ n → k ≤ m →
    |((-β)^n)⁻¹ * P.1.1 - 1| ≤ ε →
    (∃ z : Direction, ‖((-γ)^m)⁻¹ • Q.1.2.1 - z.val‖ ≤ ε) →
    RawSwitch d t r β ε (γ/β) k P Q →
    ∀ j, j ≤ k+3 → |P.1.2.2.1| ≤ D*β^j ∧ |Q.1.2.2.1| ≤ D*β^j

theorem four_depths (d : Switch.Data Δ) {b : ℝ} (hb : 0 < b) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ FourDepths d b δ D := by
  obtain ⟨δ,D,hδ,hD,htm⟩ := terminal_bound d
  have hd := zero_lt_one.trans_le hD
  refine ⟨δ,D/(b/2)^3,hδ,by positivity,?_⟩
  intro t r ε β γ n m k P Q hr hr' ht he hc hβ hβ' hg hg' hn hm hp hq h j hj
  have hβ₀ : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hP,hQ⟩ := htm hr hr' ht he hc hβ₀ hβ' hg hg' hn hm hp hq h
  have hle : β^k*(b/2)^3 ≤ β^j := by
    have h' : (b/2)^3 ≤ β^3 := pow_le_pow_left₀ (by positivity) hβ _
    refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ β^k)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hβ₀.le (by linarith) hj
  have hd' : D*β^k ≤ D/(b/2)^3*β^j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hle hd.le
  exact ⟨hP.trans hd',hQ.trans hd'⟩

theorem next_modulus {ρ ε η : ℝ} (hr : |ρ-1| ≤ ε) (he : ε ≤ 1)
    (hk : |ρ^k-1| ≤ η) : |ρ^(k+1)-1| ≤ η*2+ε := by
  have hp : |ρ| ≤ 2 := by rw [abs_le];constructor <;> linarith [abs_le.mp hr]
  rw [pow_succ,show ρ^k*ρ-1 = (ρ^k-1)*ρ+(ρ-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add (mul_le_mul hk hp (abs_nonneg _) ((abs_nonneg _).trans hk)) hr

theorem modulus {ρ ε : ℝ} (hr : |ρ-1| ≤ ε) (he : ε ≤ 1)
    (hk : |ρ^k-1| ≤ ε) (j : ℕ) (hj : k ≤ j) (hj' : j ≤ k+2) : |ρ^j-1| ≤ 7*ε := by
  have h₁ := next_modulus hr he hk
  have h₂ := next_modulus hr he h₁
  have h₀ := (abs_nonneg _).trans hr
  rcases (by omega : j = k ∨ j = k+1 ∨ j = k+1+1) with rfl|rfl|rfl <;> linarith

theorem deep_fraction {D ε : ℝ} (ha : 1 ≤ A) (hb : 0 < β) (hn : k+1 ≤ n)
    (hT : |(-A)^n*t - v| ≤ β^(k+1)*ε) (hV : |v| ≤ D*β^(k+1))
    (hs : (β/A)*(D+ε) ≤ Δ) : |t/(β/A)^k| ≤ Δ := by
  have hA : 0 < A := by linarith
  have h : |(-A)^n*t| ≤ β^(k+1)*ε + D*β^(k+1) := by
    linarith [abs_sub_abs_le_abs_sub ((-A)^n*t) v]
  rw [abs_mul,abs_pow,abs_neg,abs_of_pos hA] at h
  have hu := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hn) (abs_nonneg t)).trans h
  have hl : |t| ≤ (β/A)^(k+1)*(D+ε) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hu]
  rw [pow_succ,mul_assoc] at hl
  rw [abs_div,abs_of_pos (by positivity : 0 < (β/A)^k), div_le_iff₀ (by positivity),mul_comm Δ]
  exact hl.trans (mul_le_mul_of_nonneg_left hs (by positivity))

#print axioms SharpRaw.gate
#print axioms four_depths
end Raw


section Test
variable {Δ b s F E D C β γ A B U V : ℝ} {d : Switch.Data Δ}

structure Budget (d : Switch.Data Δ) (b s F E D C : ℝ) : Prop where
  shifts : 1 ≤ F
  other : 1 ≤ (b/2)^2 * F
  margins : Margins Δ s F C
  residual_size : 35 ≤ E
  radial : 7*s^9 ≤ 1/16
  coarse : s^5 ≤ 1/16
  tiny : E*s^4 ≤ 5
  base : 0 < b
  terminal : ∃ δ, 5*s*s^4 ≤ δ ∧ FourDepths d b δ D
  low : ∀ {u v : ℝ} {a : Visit} {k : ℕ} {x y : ℝ},
    k ≤ a.1 → k ≤ a.2 → high k a = false → SharpGate d s (E*s^9) u v a k x y →
    a.1 = k ∧ a.2 = k ∧ LowAt d s C u v x y
  residual : ∀ {X : Type} [TopologicalSpace X] {p : X} {f : X → Angular.V → Angular.Y}
      {K : Set Angular.V} (a : Center.Result d p f), Center.Domain d p f K →
      ∀ᶠ q in 𝓝 p, ∀ (h : ℝ) (x : Concrete.V), h ≠ 0 → a.input q h x ∈ K →
        a.Fits q h x (2*s^9) →
        ‖Global.equations d x‖ ≤ E*s^9*((b/2)^2)^2*(1+‖x‖+‖x‖^2)
  deep : s^4*(D+s^9) < Δ

theorem budget (d : Switch.Data Δ) (hb : 0 < b) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1/1024) :
    ∃ F E D C : ℝ, 0 < D ∧ 1 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, Budget d b s F E D C := by
  obtain ⟨τ,D,hτ,hD,hd⟩ := four_depths d hb
  obtain ⟨η,L,hη,hL,hl⟩ := sharp_tolerance d
  obtain ⟨J,hJ,hj⟩ := uniform_residual d
  let F := max 1 (1/(b/2)^2)
  let E := max 35 (2*J/((b/2)^2)^2)
  have hb' : 0 < (b/2)^2 := by positivity
  have hf : 1 ≤ F := le_max_left _ _
  have hf' : 1 ≤ (b/2)^2*F := by
    rw [mul_comm,← div_le_iff₀ hb']; exact le_max_right _ _
  have he : 35 ≤ E := le_max_left _ _
  have he' : 2*J ≤ E*((b/2)^2)^2 :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have he₀ : 0 < E := by linarith
  have hc : 1 ≤ L*E := one_le_mul_of_one_le_of_one_le hL (by linarith)
  refine ⟨F,E,D,L*E,hD,hc,?_⟩
  have small (f : ℝ → ℝ) (h : Continuous f) (t : ℝ) (ht : f 0 < t) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s < t :=
    (h.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    small (fun s => s^4) (by fun_prop) (1/1024) (by norm_num),
    small (fun s => s^4+F*s+L*E*s^5) (by fun_prop) Δ (by simpa using hΔ),
    small (fun s => 10*s^4) (by fun_prop) Δ (by simpa using hΔ),
    small (fun s => 7*s^9) (by fun_prop) (1/16) (by norm_num),
    small (fun s => s^5) (by fun_prop) (1/16) (by norm_num),
    small (fun s => E*s^4) (by fun_prop) 5 (by norm_num),
    small (fun s => 5*s*s^4) (by fun_prop) τ (by simpa using hτ),
    small (fun s => E*s^9) (by fun_prop) η (by simpa using hη),
    small (fun s => s^4*(D+s^9)) (by fun_prop) Δ (by simpa using hΔ)]
    with s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  change 0 < s at hs
  refine ⟨hf,hf',⟨hs,h₁.le,hΔ',h₂.le,h₃.le⟩,he,h₄.le,h₅.le,h₆.le,hb,
    ⟨τ,h₇.le,hd⟩,fun {_ _ _ _ _ _} => hl hs h₁.le he₀ h₈.le,?_,h₉⟩
  intro X inst p f K a ha
  have hh : J*(2*s^9) ≤ E*s^9*((b/2)^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right he' (pow_pos hs 9).le]
  filter_upwards [hj a ha (E*s^9*((b/2)^2)^2) (by positivity)] with q hq h x hz hx hf
  refine (hq h x _ hz hx hf).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+‖x‖ by positivity)]


def RawAt (d : Switch.Data Δ) (s F E β ρ U V : ℝ) (i : ℕ) (P Q : Model) : Prop :=
  |U| ≤ 1 ∧ |V| ≤ 1 ∧ |ρ^(i+1)-1| ≤ s^9 ∧ SharpRaw d s E β ρ U V (i+1) P Q ∧
  ∀ k, i+1+1 ≤ k → k ≤ i+1+1+1 → ∃ u v, |u| ≤ F ∧ |v| ≤ F ∧ SharpRaw d s E β ρ u v k P Q

structure RatesAt (s b Δ D β γ A B : ℝ) : Prop where
  bp : b/2 ≤ β
  bq : β ≤ 1/16
  gp : 0 < γ
  gq : γ ≤ 1/16
  ha : 1 ≤ A
  hb : 1 ≤ B
  ratio : |γ/β-1| ≤ s^9
  prate : |(β/A)/s^4-1| ≤ s^4/4
  qrate : |(β/B)/s^4-1| ≤ s^4/4
  deepP : (β/A)*(D+s^9) ≤ Δ
  deepQ : (β/B)*(D+s^9) ≤ Δ

theorem Budget.precise (h : Budget d b s F E D C) (hr : RatesAt s b Δ D β γ A B)
    {X : Type} {g : X → X} {c : Filtration.Readings X} {x : Node X} {i : ℕ}
    {P Q : ℕ → Model} (hn : i+1 ≤ x.2.1) (hm : i+1 ≤ x.2.2)
    (ht : c.t (g x.1) = (P 0).1.2.2.1) (hv : c.v (exit g x) = (Q 0).1.2.2.1)
    (hstep : PassageSteps P Q β γ A B D (s^9) x.2.1 x.2.2)
    (hraw : RawAt d s F E β (γ/β) U V i (P x.2.1) (Q x.2.2)) :
    Precise d g c s (β/A) (β/B) F C U V i x := by
  obtain ⟨hu,hw,hρ,hfirst,hlate⟩ := hraw
  obtain ⟨δ,hδ,hdepth⟩ := h.terminal
  have hs := h.margins.pos
  have hb := h.base
  have hβ := lt_of_lt_of_le (by positivity : 0 < b/2) hr.bp
  have hγ := hr.gp
  have hA := zero_lt_one.trans_le hr.ha
  have hB := zero_lt_one.trans_le hr.hb
  have h₀ : s^9 ≤ s^5 := by
    linarith only [mul_le_mul_of_nonneg_right h.margins.size (pow_pos hs 5).le, pow_pos hs 5]
  obtain ⟨hp,hq⟩ := hstep.clocks.clocks hβ hγ
  have hT := hdepth (pow_pos hs 4).le (by linarith [h.margins.size]) hδ h.coarse
    (by apply le_of_eq;ring) hr.bp hr.bq hγ hr.gq hn hm (hp.trans h₀)
    (by obtain ⟨z,hz⟩ := hq; exact ⟨z,hz.trans h₀⟩)
    (hfirst.coarse hs (by linarith [h.margins.size]) h.tiny hu hw)
  have weak (j : ℕ) (_hj : i+1 ≤ j) (hj' : j ≤ i+1+3)
      (hn' : j ≤ x.2.1) (hm' : j ≤ x.2.2) (hmod : (γ/β)^j ≤ 2) :=
    And.intro
      (hstep.forward.propagate hr.ha hβ hβ (by linarith [hr.bq]) hn'
        (by rw [div_self hβ.ne',one_pow]; norm_num) (hT j hj').1)
      (hstep.backward.propagate hr.hb hβ hγ (by linarith [hr.gq]) hm' hmod (hT j hj').2)
  have low {u v : ℝ} {k : ℕ} (hi : i+1 ≤ k) (hk : k ≤ i+1+2)
      (hn' : k ≤ x.2.1) (hm' : k ≤ x.2.2) (hshort : high k x.2 = false)
      (raw : SharpRaw d s E β (γ/β) u v k (P x.2.1) (Q x.2.2)) :
      x.2.1 = k ∧ x.2.2 = k ∧ LowAt d s C u v (enter g c (β/A) k x.1)
        (leave c (β/B) k (exit g x)) := by
    apply h.low hn' hm' hshort
    unfold enter leave
    rw [ht,hv]
    refine raw.gate hs h.residual_size h.radial hβ hr.bq hγ hr.gq hA hB hn' hm' ⟨hp,hq,?_⟩
    intro hn'' hm''
    obtain ⟨hw₁,hw₂⟩ := weak k hi (by omega) hn' hm'
      (by linarith [abs_le.mp raw.1,h.radial])
    exact ⟨by simpa only [hn''] using hw₁,by simpa only [hn'',hm''] using hw₂⟩
  refine ⟨h.margins,by positivity,by positivity,hr.prate,hr.qrate,hu.trans h.shifts,
    hw.trans h.shifts,fun hsh => low le_rfl (by omega) hn hm hsh hfirst,?_,?_⟩
  · intro k hi hk hn' hm' hshort
    obtain ⟨a,b,ha,hb,raw⟩ := hlate k hi hk
    exact ⟨a,b,ha,hb,(low (by omega) hk hn' hm' hshort raw).2.2⟩
  · intro hh
    simp only [high,decide_eq_true_eq] at hh
    have hmod := next_modulus hr.ratio (show s^9 ≤ 1 by linarith [h.radial])
      (modulus hr.ratio (by linarith [h.radial]) hρ (i+1+2) (by omega) le_rfl)
    have hρ' : (γ/β)^(i+1+2+1) ≤ 2 := by linarith [abs_le.mp hmod,h.radial]
    obtain ⟨h₁,h₂⟩ := weak _ (by omega) le_rfl (by omega) (by omega) hρ'
    obtain ⟨h₃,h₄⟩ := hT _ le_rfl
    unfold enter leave
    rw [ht,hv,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact ⟨deep_fraction hr.ha hβ (by omega) h₁ h₃ hr.deepP,
      deep_fraction hr.hb hβ (by omega) h₂ h₄ hr.deepQ⟩

#print axioms budget
#print axioms Budget.precise
end Test


section Actual
open StripDomain
variable {Δ b R s σ l δ F E D L : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (c : Solution a p C)

/-- The point entering the homogeneous gate is the centered mixed
input of the actual switch. Its scale may be moved forward twice
even when only the initial level is good. -/
theorem periodic_raw_signed (h : Budget d b s F E D L)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (β θ ratio : Global.Diff → ℝ) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    ∀ (y : M), SwitchArrow a p g y →
    let P := C.P g (recover false y)
    let Q := C.Q g (recover true (g y))
    ∀ (i : ℕ) (v : Switch.Tail),
      c.good β θ ratio g i v →
      ‖Q.1.2.2.2‖ + 2*‖P.2‖ ≤ s^9*((-β g)^(i+1))^2 →
      let X := Switch.atLevel s (c.recentered.seed (s^4) β θ ratio g) i v
      RawAt d s F E (β g) (ratio g) (Window.U X) (Window.W X) i P Q := by
  obtain ⟨e,w,r,_,hD,hw,hJ,he⟩ := switch_domain a p C hP c
  filter_upwards [he,h.residual w hD] with g hg hf
  intro hβ hβ' hratio y hy P Q i v hgood htail X
  obtain ⟨z,hz,hq,_,hK,hf'⟩ := hg.2 y hy
  change prep z = P at hz
  have hz' : Q = C.read g z := hq.symm
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb₂ : 0 < b/2 := by positivity
  have hβ₀ := hb₂.trans_le hβ
  have hs := h.margins.pos
  have hE : 0 < E := by linarith [h.residual_size]
  have hF : 0 < F := by linarith [h.shifts]
  have ht : 0 ≤ E*s^9 := by positivity
  have hr := (shifts c β θ ratio hβ₀ hgood).1
  have hw' : |Window.U X| + |Window.W X| ≤ 1 := (le_max_right _ _).trans
    (show Window.mass X ≤ 1 from hgood)
  have hu : |Window.U X| ≤ 1 := by linarith [abs_nonneg (Window.W X)]
  have hv : |Window.W X| ≤ 1 := by linarith [abs_nonneg (Window.U X)]
  have ho := c.recentered.observe_depth (s^4) β θ ratio g s hs.ne' hβ₀.ne' i v 0
  simp only [Center.Result.input,map_zero,smul_zero,add_zero,Center.observe_zero] at ho
  have hnz (j : ℕ) : (-β g)^j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ₀.ne')
  have hraw (k : ℕ) (hi : i+1 ≤ k) (hk : k ≤ i+1+2) :
      ∃ u v, |u| ≤ F ∧ |v| ≤ F ∧ (k = i+1 → u = Window.U X ∧ v = Window.W X) ∧
        SharpRaw d s E (β g) (ratio g) u v k P Q := by
    let j := k - (i+1)
    let α := (-β g)^j
    have hj : j ≤ 2 := by unfold j; omega
    have hα : (b/2)^2 ≤ |α| ∧ |α| ≤ 1 := by
      unfold α
      rw [abs_pow,abs_neg,abs_of_pos hβ₀]
      exact ⟨(pow_le_pow_left₀ hb₂.le hβ 2).trans
        (pow_le_pow_of_le_one hβ₀.le (by linarith) hj),pow_le_one₀ hβ₀.le (by linarith)⟩
    have hab (x : ℝ) (hx : |x| ≤ 1) : |α⁻¹*x| ≤ F := by
      rw [abs_mul,abs_inv,inv_mul_le_iff₀ ((pow_pos hb₂ 2).trans_le hα.1)]
      exact (hx.trans h.other).trans (mul_le_mul_of_nonneg_right hα.1 hF.le)
    have hshift : ((-β g)^k)⁻¹ • Center.observe (s^4) (axis (c.recentered.shift g)) =
        s^5 • (α⁻¹*Window.U X,α⁻¹*Window.W X) := by
      rw [show (-β g)^k = (-β g)^(i+1)*α by unfold α; rw [← pow_add,show i+1+j = k by unfold j;omega],
        mul_inv_rev,← smul_smul,ho,smul_comm]
      rfl
    have hrad := modulus hratio (by linarith [h.radial]) hr k hi hk
    refine ⟨_,_,hab _ hu,hab _ hv,?_,?_⟩
    · intro heq
      have hα₀ : α = 1 := by simp [α,j,heq]
      simp [hα₀]
    obtain ⟨x,hx⟩ := scaled_input (hnz k) (c.recentered.shift g) (mixedInput C g (s^4) z)
    have hphys : (C.replace g z).1 =
        Local.physical (s^4) (axis (c.recentered.shift g) + (-β g)^k • Sample.inputs x) := by
      rw [← hx]
      exact (Local.physical_inverse (by linarith [a.scale.shift]) _).symm
    obtain ⟨h₁,h₂,h₃⟩ := mixed_components hz.symm hz' hphys
    refine ⟨hrad,x,c.recentered.shift g,hshift,h₁,h₂,h₃,?_⟩
    apply move_scale ht (pow_pos hb₂ 2) hα.1 hα.2
    have hinput : w.input g ((-β g)^(i+1)) (α • x) = mixedInput C g (s^4) z := by
      rw [hx,Center.Result.input,hw]
      unfold α
      rw [← scaled_input_add, show i+1+j = k by unfold j; omega]
    refine hf _ _ (hnz (i+1)) (by rw [hinput]; exact hK) ?_

    have h₄ : ‖e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9*((-β g)^(i+1))^2 := by
      rw [hz'] at htail
      rw [← hz] at htail
      exact hf'.trans htail
    obtain ⟨hμ,hj⟩ := c.coefficients β θ ratio hgood
    let H := (-β g)^(i+1)
    have h₅ : ‖(H^2)⁻¹ • e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9 := by
      have hp : 0 < H^2 := sq_pos_of_ne_zero (hnz (i+1))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
      exact h₄
    unfold Center.Result.Fits
    rw [hinput,hg.1,hJ]
    exact ⟨(add_le_add h₅ hμ).trans_eq (by ring),
      hj.trans (by linarith [pow_pos hs 9])⟩
  obtain ⟨u,v,_,_,he,hg₀⟩ := hraw _ le_rfl (by omega)
  obtain ⟨rfl,rfl⟩ := he rfl
  refine ⟨hu,hv,hr,hg₀,?_⟩
  intro k hk hk'
  obtain ⟨u,v,hu,hv,_,hg₀⟩ := hraw k (by omega) hk'
  exact ⟨u,v,hu,hv,hg₀⟩

#print axioms periodic_raw_signed
end Actual

end Closing.StripObserved
