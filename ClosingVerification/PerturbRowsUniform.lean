module

public import ClosingVerification.PerturbRowsSolution
public import ClosingVerification.MainRounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! All parameters for the recursive construction can be selected in
the order needed for the compact trapping family. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripObserved
set_option maxHeartbeats 1800000

variable {Δ b R δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}

theorem small_plans {b R δ : ℝ} {K : Set Concrete.V} (d : Switch.Data Δ) (A : Nominal.Arcs d) (hb : 0 < b) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ m : Family d b R s σ l δ K, ∃ u : Plan m, Shared u ∧
          u.κ = κ ∧ u.v = κ/4 ∧ u.t = s^4/512 ∧ u.a = 12*s^4 ∧ u.A = A := by
  obtain ⟨M,H,hM,hH,hu⟩ := nominal_setup A
  filter_upwards [hu,self_mem_nhdsWithin] with s hs hs'
  have hsp : 0 < s := hs'
  obtain ⟨hB,hS,hE,hR,hC⟩ := hs
  filter_upwards [hC,self_mem_nhdsWithin] with κ hsolve hκ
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
    ?_,?_,?_,hσ.le,hlm.le,hS,hE,hB,hR,hsolve⟩,⟨?_,le_rfl,hσ,hlm,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · rw [m.contraction,m.rate]
    exact (hl.2.trans hb').le
  · rw [m.transverse,div_lt_iff₀ ht]
    exact hs
  · rw [m.contraction,div_lt_iff₀ ht]
    exact hl.2.trans hs
  · change 512*t ≤ s^4
    unfold t
    linarith


def LocalCells (d : Switch.Data Δ) (b R δ : ℝ) (K : Set Concrete.V) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ arc : Nominal.Arcs d,
    ∀ᶠ P : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ k : Scale arc s L P, ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ (m : Family d b R s σ l δ K) (u : Rect s)
      (C : Frame (nominal m u)) (S : ClockSeed m u) (F Q : Global.Diff → ℝ) (t : ℝ),
      0 < t → Values m u C S F Q t → ∀ z : Plan m, Shared z →
      z.κ = κ → z.v = κ/4 → z.t = s^4/512 → z.a = 12*s^4 → z.A = arc →
      Solved k z C S F Q

theorem LocalCells.rounds (h : LocalCells d b R δ K)
    (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ) (hΔ' : 2*Δ ≤ 1/1024) :
    ∀ᶠ P : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ (m : Family d b R s σ l δ K) (u : Rect s)
      (C : Frame (nominal m u)) (S : ClockSeed m u) (F Q : Global.Diff → ℝ),
      (∃ t, 0 < t ∧ Values m u C S F Q t) → Fold.Rounds m u C S F Q P := by
  obtain ⟨B,L,hL,hp⟩ := uniform_precise d hb hb' hΔ (by linarith) R δ K
  obtain ⟨arc,ha⟩ := h L hL
  filter_upwards [ha] with P hP
  filter_upwards [hP,hp,small_plans (R := R) (δ := δ) (K := K) d arc hb] with s h₁ h₂ h₃
  obtain ⟨k,hκ⟩ := h₁
  obtain ⟨κ,hk,hz⟩ := (hκ.and h₃).exists
  filter_upwards [hk,hz,h₂] with σ hc hz' hprec
  obtain ⟨l,hl,hu⟩ := hc
  refine ⟨l,hl,?_⟩
  rintro m u C S F Q ⟨t,ht,v⟩
  obtain ⟨z,h₀,he,hv,hf,hh,ha⟩ := hz' l hl m
  exact (hu m u C S F Q t ht v z h₀ he hv hf hh ha).rounds h₀ hΔ' v
    (hprec l hl m u C S F Q t v)

theorem round_inputs (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ)
    (hΔ' : 2*Δ ≤ 1/1024)
    (h : ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
      ∀ δ : ℝ, Tolerance (equations d) K δ → LocalCells d b R δ K) : RoundInputs d := by
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [h] with R hR K hK δ hδ
  exact (hR K hK δ hδ).rounds hb hb' hΔ hΔ'

#print axioms small_plans
#print axioms round_inputs
end Closing.Fold.Perturb
