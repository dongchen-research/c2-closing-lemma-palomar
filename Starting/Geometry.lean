module

public import Starting.ConcreteInfinity
public import Starting.Twelve

@[expose] public section
/-! The explicit real system of Proposition 2.2, before the rank argument.
The same coefficients work at every clock direction and all twelve labels. -/

open Filter Topology
noncomputable section
namespace Starting.Geometry
open Concrete Infinity Quadrics Oval DigitsReal

/-- Projection to the thirteen U coordinates in the order of the lift. -/
def pack (l : Lift ℝ) : U := WithLp.toLp 2
  ![l.x,l.y,l.X,l.Y,l.a,l.b,l.R₀,l.Z,l.TC,l.TD,l.Ta,l.Tb,l.TP]

def param (τ ρ : ℝ) (z : Z) (i : Label) (y : Plane) : U :=
  pack (point τ ρ (z 0) (z 1) i y)

theorem pack_entries (z : Z) (w : U) : pack (entries z w) = w := by
  ext k
  fin_cases k <;> rfl

theorem entries_param (τ ρ : ℝ) (z : Z) (i : Label) (y : Plane) :
    entries z (param τ ρ z i y) = point τ ρ (z 0) (z 1) i y := by
  rfl

theorem param_inj (τ ρ : ℝ) (z : Z) {i j : Label} {y y' : Plane}
    (h : param τ ρ z i y = param τ ρ z j y') : i = j ∧ y = y' := by
  have he := congrArg (entries z) h
  rw [entries_param,entries_param] at he
  exact disjoint_lifts τ ρ (z 0) (z 1) he

set_option maxHeartbeats 1200000 in
theorem param_cont (τ ρ : ℝ) (z : Z) (i : Label) : Continuous (param τ ρ z i) := by
  unfold param pack
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 13 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k <;> simp [point,planeLift,lift,A₁,A₂,planeP,K] <;> fun_prop

/-- The four observations evaluated directly on U. -/
def readings (i : Label) (y : Plane) (w : U) : Prop :=
  let E := digit i.2 + y.1
  w 0/8 + w 1/2 = digit i.1.castSucc ∧
  (1+3*w 0+7*w 1)/8 = digit i.1.succ ∧
  M₁ (w 4) (w 5) + 13/32 * width i.1.castSucc = width i.1.castSucc * E ∧
  M₂ (w 4) (w 5) + 13/32 * width i.1.succ = width i.1.succ * E + y.2

/-- For every positive Δ one system satisfies the global estimates and
has exactly the twelve indicated plane ovals lifted into U at unit clocks.
The parameter is (E - cₑ, H). The statement includes the quartic contact
and the quantitative estimates in Oval.Properties for every label. -/
theorem geometry {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ τ ρ N t d e L C : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < C ∧
      (∀ s : Concrete.V, modified ρ τ N t d e L s → Bound C s ∧ (s ≠ 0 → Strict C s)) ∧
      (∀ i : Label, Properties Δ τ i) ∧
      (∀ z : Z, ∀ i : Label, Continuous (param τ ρ z i)) ∧
      (∀ z : Z, ∀ i j : Label, ∀ y y' : Plane,
        param τ ρ z i y = param τ ρ z j y' → i = j ∧ y = y') ∧
      (∀ z : Z, ∀ i : Label, ∀ y : Plane, readings i y (param τ ρ z i y)) ∧
      (∀ z : Z, ‖z‖ = 1 → ∀ w : U,
        modified ρ τ N t d e L (1,z,w) ↔
        ∃ i : Label, ∃ y ∈ component τ i, w = param τ ρ z i y) := by
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1/1073741824 := gt_mem_nhds (by norm_num)
  obtain ⟨τ,hov,ht,hτ⟩ := ((common_parameter hΔ).and
    ((hsmall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < τ at hτ
  let ρ : ℝ := 1/128
  have hr : 0 < ρ := by unfold ρ; norm_num
  obtain ⟨t,d,e,L,C,hT,_,_,_,hc,hb,_⟩ := construction ρ τ 150 hr le_rfl
    hτ.le (by linarith) le_rfl
  refine ⟨τ,ρ,150,t,d,e,L,C,hτ,hr,hc,hb,hov,param_cont τ ρ,
    fun z _ _ _ _ => param_inj τ ρ z,fun z i y => observations τ ρ (z 0) (z 1) i y,?_⟩
  intro z hz w
  have hu : (entries z w).u^2 + (entries z w).v^2 = 1 := by
    simpa [Fin.sum_univ_two,hz,entries] using (EuclideanSpace.real_norm_sq_eq z).symm
  have hs := mul_nonneg hr.le (inv_nonneg.mpr (zero_le_one.trans hT))
  have hs' := mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ hT)
  rw [modified_iff ρ τ 150 t d e L hr z w hz,
    component_iff (entries z w) hu hτ ht.le hr le_rfl hs hs' le_rfl]
  constructor
  · rintro ⟨i,y,hy,he⟩
    exact ⟨i,y,hy,(pack_entries z w).symm.trans (congrArg pack he)⟩
  · rintro ⟨i,y,hy,rfl⟩
    exact ⟨i,y,hy,entries_param τ ρ z i y⟩

#print axioms geometry
end Starting.Geometry
