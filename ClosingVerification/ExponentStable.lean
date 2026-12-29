module

public import ClosingVerification.ExponentLimits

@[expose] public section
/-! Pull the terminal contracting plane back to time zero. The resulting
graphs lie in a compact ball. Nested finite collections of contraction
bounds therefore hold on a single limiting graph. -/
noncomputable section
namespace Closing.Fold.Exponent
open Filter Function Set
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {P : ℕ → Prop} {L : ℕ → Ends →L[ℝ] Ends}

private theorem terminal_graph {A : Ends →L[ℝ] Ends} (ho : Surjective A)
    (hg : ∀ v, Minus (A v) → Minus v) :
    ∃ T : Left →L[ℝ] Ends, ‖T‖ ≤ 1 ∧ (∀ x, (T x).2.1 = x) ∧
      ∀ x, Minus (A (T x)) := by
  let F := LinearEquiv.ofBijective A.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr ho,ho⟩
  let i := (LinearMap.inr ℝ ℝ (Left × Right)).comp (LinearMap.inl ℝ Left Right)
  let t := F.symm.toLinearMap.comp i
  have hit (x : Left) : Minus (A (t x)) := by
    change Minus (F (F.symm (i x)))
    rw [F.apply_symm_apply]
    change Minus ((0,x,0) : Ends)
    simp [Minus,Prod.norm_def]
  let a := ((LinearMap.fst ℝ Left Right).comp (LinearMap.snd ℝ ℝ (Left × Right))).comp t
  have hi : Injective i := LinearMap.inr_injective.comp LinearMap.inl_injective
  have ht : Injective t := F.symm.injective.comp hi
  have ha : Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h : ‖t x‖ ≤ ‖a x‖ := hg _ (hit x)
    rw [hx,norm_zero] at h
    apply ht
    rw [map_zero]
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let e := LinearEquiv.ofInjectiveEndo a ha
  let T := LinearMap.toContinuousLinearMap (t.comp e.symm.toLinearMap)
  have he (x : Left) : (T x).2.1 = x := e.apply_symm_apply x
  have hm (x : Left) : Minus (A (T x)) := hit (e.symm x)
  refine ⟨T,?_,he,hm⟩
  apply T.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact (hg _ (hm x)).trans_eq (congrArg norm (he x))

theorem stable_plane (hp : ∃ᶠ n in atTop, P n)
    (ho : ∀ n, P n → Surjective (L n))
    (hg : ∀ n, P n → ∀ v, Minus (L n v) → Minus v ∧ 2^n * ‖L n v‖ ≤ ‖v‖)
    (hij : ∀ i, P i → ∀ j, P j → i ≤ j → ∀ v, Minus (L j v) → Minus (L i v)) :
    ∃ S : Submodule ℝ Ends, Module.finrank ℝ S = 13 ∧
      ∀ n, P n → ∀ v ∈ S, 2^n * ‖L n v‖ ≤ ‖v‖ := by
  let G (N : ℕ) : Set (Left →L[ℝ] Ends) :=
    Metric.closedBall 0 1 ∩ {T | (∀ x, (T x).2.1 = x) ∧
      ∀ n ≤ N, P n → ∀ x, 2^n * ‖L n (T x)‖ ≤ ‖T x‖}
  have compact (N : ℕ) : IsCompact (G N) := by
    apply (isCompact_closedBall _ _).inter_right
    have he (x : Left) : Continuous (fun T : Left →L[ℝ] Ends => T x) :=
      continuous_id.clm_apply continuous_const
    simp only [Set.ofPred_and,Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter (fun x => isClosed_eq (he x).snd.fst continuous_const)
    · exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun x =>
          isClosed_le (continuous_const.mul ((L n).continuous.comp (he x)).norm) (he x).norm
  have nested (N : ℕ) : G (N+1) ⊆ G N := by
    rintro T ⟨hT,he,h⟩
    exact ⟨hT,he,fun n hn => h n (by omega)⟩
  have nonempty (N : ℕ) : (G N).Nonempty := by
    obtain ⟨j,hj,hp'⟩ := frequently_atTop.mp hp N
    obtain ⟨T,hT,he,hm⟩ := terminal_graph (ho j hp') (fun v hv => (hg j hp' v hv).1)
    refine ⟨T,by simpa only [Metric.mem_closedBall,dist_zero_right] using hT,he,?_⟩
    intro i hi hpi x
    exact (hg i hpi _ (hij i hpi j hp' (hi.trans hj) _ (hm x))).2
  obtain ⟨T,hT⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    G nested nonempty (compact 0) (fun N => (compact N).isClosed)
  have ht : Injective T.toLinearMap :=
    LeftInverse.injective (g := fun v : Ends => v.2.1) (mem_iInter.mp hT 0).2.1
  refine ⟨T.toLinearMap.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj ht]
    simp [Left,Angular.Y,Module.finrank_prod]
  · rintro n hn v ⟨x,rfl⟩
    exact (mem_iInter.mp hT n).2.2 n le_rfl hn x

#print axioms stable_plane
end Closing.Fold.Exponent

