module

public import Nominal
public import OvalProperties
public import SlopeBounds
public import MovingMatch
public import ClosingVerification.DesignSeparation

@[expose] public section
/-! Choose the independent real coefficients of Sections 2 and 9
in a single open neighborhood, after fixing the separation scale. -/
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Analytic.Parameters Filter Topology
open Closing.ExplicitOval (data)
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false

def first4 (x : Pars) : Fin 4 → ℝ := ![x .c₀,x .c₁,x .c₂,x .lam]

theorem first4_cont : Continuous first4 := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [first4] <;> fun_prop

theorem first4_indep (x : Pars) (hi : AlgebraicIndependent ℚ (lifts x)) :
    AlgebraicIndependent ℚ (first4 x) := by
  let f : Fin 4 → Param := ![.c₀,.c₁,.c₂,.lam]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
  have he : first4 x = x ∘ f := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (independence_transfer (x := x) hi).1.comp f hf

theorem matching_first4 (x : Pars) (hx : AlgebraicIndependent ℚ (first4 x))
    (hn : Design.Nearby (first4 x)) :
    @Matching (Design.ofTuple (first4 x) hx hn) (lifts x) (x .g) (x .del) (x .tau) (x .nu) := by
  let := Design.ofTuple (first4 x) hx hn
  refine ⟨fun k => by simp [lifts],?_,rfl,rfl,rfl,rfl,rfl⟩
  intro e
  cases e with
  | a | b | c => rfl
  | d =>
    change -((x .c₀ : ℂ) + x .c₁ + x .c₂) = ↑(-x .c₀ - x .c₁ - x .c₂)
    push_cast
    ring

def part (x : Pars) : ExplicitOval.Params := (first4 x,x .g,x .tau)

theorem part_cont : Continuous part :=
  first4_cont.prodMk ((continuous_apply _).prodMk (continuous_apply _))

theorem choose_near (a : Pars) {Q : Pars → Prop} (h : ∀ᶠ x in 𝓝 a, Q x) :
    ∃ x, AlgebraicIndependent ℚ (lifts x) ∧ Q x := by
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp h
  obtain ⟨x,hx,hi,_⟩ := choose_open ℚ ho ⟨a,hm⟩
  exact ⟨x,hi,hU hx⟩

theorem choose_parameters (P : ℝ → Pars → Prop)
    (h : ∀ Δ τ ρ c L : ℝ, 0 < Δ → 100*Δ < 1/10000 → 0 < τ → τ ≤ 1/1073741824 →
      0 < ρ → ρ ≤ 1/128 → 0 ≤ c →
      Starting.Geometric Δ τ ρ (Starting.Homogeneous.system ρ τ c 150 L) →
      ∀ᶠ x in 𝓝 (base τ ρ c L), P Δ x) :
    ∃ (Δ : ℝ) (x : Pars) (des : Design), 0 < Δ ∧ 100*Δ < 1/10000 ∧
      @CarryImprovement.Separated des Δ ∧
      @Matching des (lifts x) (x .g) (x .del) (x .tau) (x .nu) ∧
      AlgebraicIndependent ℚ (lifts x) ∧
      0 < x .tau ∧ 0 < x .nu ∧ lifts x .del ≠ 0 ∧ Moving.Slopes (lifts x) ∧
      (∀ i, @Oval.Properties des (@data des (x .g) (x .del)) Δ (x .tau) i) ∧ P Δ x := by
  obtain ⟨Δ,hΔ,he,hsep⟩ := Design.uniform_delta
  have ht : Tendsto (fun t : ℝ => (Design.nominal,(17:ℝ)/16,t)) (𝓝[>] 0)
      (𝓝 (Design.nominal,(17:ℝ)/16,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ a :=
    ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hov := ht.eventually (eventually_eventually_nhds.mpr (ExplicitOval.properties_near Δ hΔ))
  obtain ⟨τ,hτ,ht',htΔ,hne⟩ := (hpos.and ((hsmall (1/1073741824) (by norm_num)).and
    ((hsmall (Δ^2/8388608) (by positivity)).and hov))).exists
  let ρ : ℝ := 1/128
  have hr : 0 < ρ := by norm_num [ρ]
  obtain ⟨c,L,hc,_,_,hg⟩ := Starting.geometric_for_small hΔ hτ ht' htΔ hr (le_refl ρ)
  let b := base τ ρ c L
  have hpart : Tendsto part (𝓝 b) (𝓝 (Design.nominal,17/16,τ)) := part_cont.tendsto b
  have hf : Tendsto first4 (𝓝 b) (𝓝 Design.nominal) := first4_cont.tendsto b
  have hp := h Δ τ ρ c L hΔ he hτ ht' hr le_rfl hc hg
  have hs := slopes_near τ ρ c L hτ.le ht' hr.le le_rfl
  have htp : ∀ᶠ x in 𝓝 b, 0 < x .tau :=
    tendsto_const_nhds.eventually_lt ((continuous_apply Param.tau).tendsto b) hτ
  have hrp : ∀ᶠ x in 𝓝 b, 0 < x .nu :=
    tendsto_const_nhds.eventually_lt ((continuous_apply Param.nu).tendsto b) hr
  have hδp : ∀ᶠ x in 𝓝 b, 0 < x .del :=
    tendsto_const_nhds.eventually_lt ((continuous_apply Param.del).tendsto b)
      (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨x,hi,hp',hs',htp',hrp',hd,hns,hse,ho⟩ :=
    choose_near b (hp.and (hs.and (htp.and (hrp.and (hδp.and
      ((hf.eventually Design.nearby_eventually).and
      ((hf.eventually hsep).and (hpart.eventually hne))))))))
  have hx := first4_indep x hi
  let des := Design.ofTuple (first4 x) hx hns
  have hde : des.params = first4 x := by funext i; fin_cases i <;> rfl
  have hd' : lifts x .del ≠ 0 := by unfold lifts; exact_mod_cast hd.ne'
  exact ⟨Δ,x,des,hΔ,he,hse hx hns,matching_first4 x hx hns,hi,htp',hrp',hd',hs',
    ho htp' des hde (x .del),hp'⟩

#print axioms choose_parameters
end C2.Transfer.Nominal
