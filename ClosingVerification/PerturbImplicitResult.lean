module

public import ClosingVerification.PerturbArcComparison
public import ClosingVerification.PerturbImplicitBox

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform conclusion for a comparison family on a low scalar arc. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 120000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Angular.V →L[ℝ] F} {P : Point F → Point F} {D : Point F → Ends}

def tolerance (s N M δ : ℝ) :=
  min (allowance N M * s^8) (δ / (2*(70*M^3*(N/s^4)^5)))

theorem tolerance_bounds (hs : 0 < s) (hn : 1 ≤ N) (hm : 1 ≤ M) (hd : 0 < δ) :
    0 < tolerance s N M δ ∧ tolerance s N M δ ≤ allowance N M * s^8 ∧
    70*M^3*(N/s^4)^5*tolerance s N M δ < δ := by
  have hn' : 0 < N := by linarith
  have hm' : 0 < M := by linarith
  have hh := allowance_pos hn hm
  refine ⟨by unfold tolerance; positivity,min_le_left _ _,?_⟩
  have hh' : tolerance s N M δ ≤ δ / (2*(70*M^3*(N/s^4)^5)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hh'
  linarith only [hh',hd]

structure BranchResult (a : Arc d i j) (z : Direction) (s U K r τ δ : ℝ)
    (H : Angular.V →L[ℝ] F) (P : Point F → Point F) (D : Point F → Ends)
    (f : Perturb.Arcs) (G : Arguments → Point F) : Prop where
  solves : ∀ x, Perturb.Branch (s^4) τ i j x → P (G x) = keep x
  estimate : Perturb.Estimate (s^4) τ δ f i j (D ∘ G)
  actual : ∀ x : Point F, Perturb.Branch (s^4) τ i j x.1 →
    Located a z H r s U K x → P x = keep x.1 → x = G x.1

theorem uniform_cell (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a : Arc d i j) (hc : 1 ≤ C) (ht : 0 < τ') (ha : 0 ≤ A) (hk : 0 ≤ K) :
    ∃ r τ W : ℝ, 0 < r ∧ 0 < τ ∧ 0 < W ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ (z : Direction) (φ : Switch.Params) (U V : ℝ) (E J : ℝ → ℝ)
        (H : Angular.V →L[ℝ] F) (P : Point F → Point F) (D : Point F → Ends) (f : Perturb.Arcs),
      ‖φ‖ ≤ 1 → |U| ≤ 1 → Normal a s U V C τ' z φ E J →
      ‖H‖ ≤ A → inBox d z φ s U V W ε H P D → f i j = low a s U V E J →
      ∃ G, BranchResult a z s U K r τ δ H P D f G := by
  obtain ⟨r,L,τ,N,hr,hl,hτ,hn,hh⟩ := uniform_ready a hc ht
  obtain ⟨B,hb⟩ := arc_bound a
  let W := totalBound i j τ A C (L*r+B)
  let M := max 1 (max ‖(hessian d : Point F →L[ℝ] Point F →L[ℝ] Point F)‖
    (‖outputZero‖+‖outputOne‖))
  have hn' : 1 ≤ bound A N := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_mul_of_one_le_of_one_le hn (by simp))
  have hm : 1 ≤ M := le_max_left _ _
  have hv := radius_pos hn' hm
  have hw : 0 < W := by
    have hp : 0 < inputBound i j τ := by unfold inputBound; positivity
    exact add_pos (hp.trans_le (le_max_left _ _)) one_pos
  refine ⟨r,τ/2,W,hr,by positivity,hw,?_⟩
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, 8*(1+A)*C*s^5 ≤ radius (bound A N) M :=
    tiny (by fun_prop) (by simpa using hv)
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, jointCost K C L A*s ≤ radius (bound A N) M :=
    tiny (by fun_prop) (by simpa using hv)
  filter_upwards [hs,h₁,h₂,hh] with s hs h₁ h₂ h δ hd
  obtain ⟨hε,hε₁,hε₂⟩ := tolerance_bounds hs hn' hm hd
  refine ⟨_,hε,fun z φ U V E J H P D f hφ hu hR hH hB hf => ?_⟩
  have hx := h z φ U V E J hφ hu hR
  have hS : Small d H s C N M A (tolerance s (bound A N) M δ) := by
    refine ⟨hH,hm,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _),?_,hε₁⟩
    unfold widthAt
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s^4 by positivity)]
  have hC := hx.cover hS (hb r L hx.lip) hB
  refine ⟨selected a z φ s U E H A N M P,?_,hx.estimate hS hC hf (by linarith) hε₂,?_⟩
  · intro x hx'
    exact (hx.out (x := x) hS hC (le_trans hx'.1 (by linarith)) (hx'.2.trans (by norm_num))).1
  · intro x hx'
    exact hx.actual hS hC hk h₂ x (le_trans hx'.1 (by linarith)) (hx'.2.trans (by norm_num))

#print axioms uniform_cell
end Closing.PerturbImplicit
/-! All twelve regular comparison branches, with a single domain,
a single tolerance, and a common interval radius. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Angular.V →L[ℝ] F} {P : Point F → Point F} {D : Point F → Ends}

theorem Error.weaken {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X}
    (h : Error f g x ε) (he : ε ≤ δ) : Error f g x δ :=
  ⟨h.smooth,h.value.trans he,h.first.trans he,h.hess.trans he⟩

theorem inBox.weaken {W W' : ℝ}
    (h : inBox d z φ s U V W ε H P D) (hw : W' ≤ W) (he : ε ≤ δ) :
    inBox d z φ s U V W' δ H P D := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p (hp.trans hw)
  exact ⟨h₁.weaken he,h₂.weaken he⟩

theorem BranchResult.restrict {G : Arguments → Point F} {r' : ℝ}
    (h : BranchResult a z s U K r τ δ H P D f G) (hr : r' ≤ r) (ht : τ' ≤ τ) :
    BranchResult a z s U K r' τ' δ H P D f G := by
  have sub {x} (hx : Perturb.Branch (s^4) τ' i j x) : Perturb.Branch (s^4) τ i j x :=
    ⟨le_trans hx.1 ht,hx.2⟩
  refine ⟨fun x hx => h.solves x (sub hx),
    ⟨fun x hx => h.estimate.smooth x (sub hx),fun x hx => h.estimate.jets x (sub hx)⟩,?_⟩
  intro x hx hy
  obtain ⟨u,hu,hq⟩ := hy.graph
  exact h.actual x (sub hx) ⟨⟨u,hu.trans hr,hq⟩,hy.aux,hy.observation⟩

theorem common_pos {u : Fin 3 → Fin 4 → ℝ} (hu : ∀ i j, 0 < u i j) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, r ≤ u i j := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, t ≤ u i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_le_nhds (hu i j)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem uniform_arcs (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (R : Arcs d) (hc : 1 ≤ C) (ht : 0 < τ') (ha : 0 ≤ A) (hk : 0 ≤ K) :
    ∃ r τ W : ℝ, 0 < r ∧ 0 < τ ∧ 0 < W ∧ τ ≤ τ' ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ (z : Direction) (φ : Switch.Params) (U V : ℝ) (E J : Perturb.Arcs)
        (H : Angular.V →L[ℝ] F) (P : Point F → Point F) (D : Point F → Ends),
      ‖φ‖ ≤ 1 → |U| ≤ 1 →
      (∀ i j, Normal (R i j) s U V C τ' z φ (E i j) (J i j)) →
      ‖H‖ ≤ A → inBox d z φ s U V W ε H P D →
      ∃ G : Fin 3 → Fin 4 → Arguments → Point F, ∀ i j,
        BranchResult (R i j) z s U K r τ δ H P D (family R s U V E J) (G i j) := by
  choose r t w hr ht' hw h using fun i j => uniform_cell F (R i j) hc ht ha hk
  obtain ⟨r₀,hr₀,hr₁⟩ := common_pos hr
  obtain ⟨t₀,ht₀,ht₁⟩ := common_pos ht'
  have hW : ∀ᶠ W in atTop, ∀ i j, w i j ≤ W :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨W,hW⟩ := hW.exists
  refine ⟨r₀,min t₀ τ',W,hr₀,by positivity,(hw 0 0).trans_le (hW 0 0),min_le_right _ _,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)]
    with s hs δ hd
  choose u hu hh using fun i j => hs i j δ hd
  obtain ⟨ε,he,he'⟩ := common_pos hu
  refine ⟨ε,he,fun z φ U V E J H P D hφ hU hN hH hB => ?_⟩
  choose G hg using fun i j => hh i j z φ U V (E i j) (J i j) H P D
    (family R s U V E J) hφ hU (hN i j) hH (hB.weaken (hW i j) (he' i j)) rfl
  exact ⟨G,fun i j => (hg i j).restrict (hr₁ i j) ((min_le_left _ _).trans (ht₁ i j))⟩

#print axioms uniform_arcs
end Closing.PerturbImplicit
