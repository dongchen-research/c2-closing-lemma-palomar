module

public import ClosingVerification.PerturbRowsOrbit
public import ClosingVerification.BoxOrbits

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform bounds for the two fast ends of every retained visit. -/
noncomputable section
open Filter Set Topology Function
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved
set_option maxHeartbeats 1800000

variable {Δ b R s σ l δ L P t a h p q τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e j : Fin 4} {x y : Node M} {vs : List Visit}


section Backwards
open Angular Saddle Local.Split Passage
open scoped NNReal
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Space E Y ℝ W → Space E Y ℝ W} {O : E ≃ₗᵢ[ℝ] E}
    {β A Λ T : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ T ε}
    {n : ℕ} {w : ℕ → Space E Y ℝ W}

theorem backwards (B : BoxForm G O β A Λ σ T ε) {x : Space E Y ℝ W} (hx : ‖x‖ ≤ T) :
    ‖x.2.2‖ ≤ (2*σ)*‖(G x).2.2‖ := by
  have hσ := (norm_nonneg _).trans B.dm.le
  have he : σ*ε ≤ 1/2 := by
    have h₀ : σ ≤ 1 := by linarith [B.speed,B.unstable]
    exact (mul_le_of_le_one_left (by positivity) h₀).trans (by linarith [B.gap])
  have hh : B.M.symm ((G x).2.2 - (B.u x).2.2) = x.2.2 := by
    rw [B.step x hx,Prod.snd_add,Prod.snd_add,add_sub_cancel_right,B.M.symm_apply_apply]
  have hv := B.M.symm.toContinuousLinearMap.le_opNorm ((G x).2.2 - (B.u x).2.2)
  rw [ContinuousLinearEquiv.coe_coe,hh] at hv
  have ha := (norm_sub_le (G x).2.2 (B.u x).2.2).trans
    (add_le_add le_rfl (B.hc.fast_global B.hp x))
  have hu := hv.trans (mul_le_mul B.dm.le ha (norm_nonneg _) hσ)
  linarith only [hu,mul_le_mul_of_nonneg_right he (norm_nonneg x.2.2)]

theorem fast_bound (B : BoxForm G O β A Λ σ T ε)
    (hw : ∀ i ≤ n, ‖w i‖ ≤ T) (he : ∀ i < n, w (i+1) = G (w i)) (j : ℕ) (hj : j ≤ n) :
    ‖(w 0).2.2‖ ≤ (2*σ)^j * ‖(w j).2.2‖ := by
  have hσ := (norm_nonneg _).trans B.dm.le
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := backwards B (hw j (by omega))
    rw [← he j hj] at hh
    rw [pow_succ,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem absorb_fast {H : ℝ} (hH : 1 ≤ H) (hs : 4*σ*H ≤ t)
    (hp : 0 ≤ σ) {z : ℝ} (h : z ≤ H) (i : ℕ) :
    (2*(2*σ))^(i+1)*z ≤ t^(i+1) := by
  have hw : z ≤ H^(i+1) := h.trans (by simpa using pow_le_pow_right₀ hH (show 1 ≤ i+1 by omega))
  calc
    _ ≤ (2*(2*σ))^(i+1) * H^(i+1) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (4*σ*H)^(i+1) := by rw [← mul_pow,show 2*(2*σ)*H = 4*σ*H by ring]
    _ ≤ _ := pow_le_pow_left₀ (by have := zero_le_one.trans hH; positivity) hs _

end Backwards

open scoped NNReal
open Local.Split

theorem actual_fast {γ A B T H η : ℝ} {ε : ℝ≥0}
    (h : Boundary m u₀ C S g γ A B T ε)
    (hx : root ∈ (m.member u₀).regions.O)
    (ho : OrbitList (g : M → M) (m.member u₀).regions root vs)
    (he : ∀ i x v, Retained (g : M → M) (m.member u₀).regions i root x v →
      VisitBounds C g H η x v)
    (hH : 1 ≤ H) (hs : 4*σ*H ≤ t) :
    Fast C g (m.member u₀).regions root t := by
  intro i x hx'
  have hn := hx'.2.1
  simp only [Carry.high,decide_eq_true_eq] at hn
  obtain ⟨ha,hb,ha',hb'⟩ := h.follows root hx vs ho i x.1 x.2 hx'
  have hu := he i _ _ hx'
  have hp := fast_bound h.first ha ha' (i+1) hn.1
  have hq := fast_bound h.second hb hb' (i+1) hn.2
  have h₁ := hu.p (i+1) hn.1
  have h₂ := hu.q (i+1) hn.2
  have h₃ : ‖(traceP C g x.1 (i+1)).2.2‖ ≤ H := by
    change ‖((pPath C g x.1 (i+1)).1.2.1,(pPath C g x.1 (i+1)).1.2.2.2)‖ ≤ _
    simp only [Prod.norm_def,max_le_iff] at h₁ ⊢
    exact ⟨h₁.1.2.1,h₁.1.2.2.2⟩
  have h₄ : ‖(traceQ C g x.1 x.2 (i+1)).2.2‖ ≤ H := by
    change ‖((qPath C g x.1 x.2 (i+1)).1.1,(qPath C g x.1 x.2 (i+1)).2)‖ ≤ _
    simp only [Prod.norm_def,max_le_iff] at h₂ ⊢
    exact ⟨h₂.1.1,h₂.2⟩
  have hσ : 0 ≤ σ := by linarith [h.first.dm,norm_nonneg h.first.M.symm.toContinuousLinearMap]
  exact ⟨hq.trans (absorb_fast hH hs hσ h₄ i),
    hp.trans (absorb_fast hH hs hσ h₃ i)⟩

def EveryFast (m : Family d b R s σ l δ K) (u₀ : Rect s) (C : Frame (nominal m u₀))
    (t : ℝ) : Prop :=
  ∀ᶠ g : Global.Diff in 𝓝 (nominal m u₀), ∀ root ∈ (m.member u₀).regions.O, ∀ vs,
    OrbitList (g : M → M) (m.member u₀).regions root vs →
    Fast C g (m.member u₀).regions root t

theorem every_fast {H : ℝ} (v : Values m u₀ C S F Q h)
    (hH : 1 ≤ H) (he : Entrances m u₀ C H 1)
    (hs : 4*σ*H ≤ t) : EveryFast m u₀ C t := by
  obtain ⟨γ,A,B,T,_,_,_,_,_,_,_,hb⟩ := v.boundary
  have hv := hb T le_rfl (1/16) (by norm_num) (by norm_num)
  filter_upwards [he,hv] with g hg hbg root hx vs ho
  obtain ⟨B⟩ := hbg
  exact actual_fast B hx ho (hg root hx vs ho) hH hs

theorem uniform_fast (R : ℝ) (ht : 0 < t) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ {Δ b s l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
      (m : Family d b R s σ l δ K) (u₀ : Rect s) (C : Frame (nominal m u₀))
      (S : ClockSeed m u₀) (F Q : Global.Diff → ℝ) (h : ℝ),
      Values m u₀ C S F Q h → EveryFast m u₀ C t := by
  obtain ⟨H,hH,hh⟩ := all_entrances R
  have hu : ∀ᶠ σ : ℝ in 𝓝 0, 4*σ*H ≤ t :=
    (show Continuous (fun σ : ℝ => 4*σ*H) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hh 1 one_pos]
    with σ hs h Δ b s l δ K d m u₀ C S F Q t v
  exact every_fast v hH (h m u₀ C v.hp) hs

#print axioms uniform_fast
end Closing.Fold.Perturb
