module

public import ClosingVerification.ExponentLimits

@[expose] public section
/-! Transfer from finite labelled marks to all returns on the support
of a physical empirical limit. Only the openness of the mark neighborhood
is needed when passing the positive labels to the limit. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal
namespace Closing.Fold.Exponent
open Global Mane
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

variable {g : M ≃ₜ M} {K : Set Ends} {enc : Ends → M} {dec : M → Ends}
    {F R : Derivs} {B : ℝ → ℝ} {O L : Set M} {x : M}

def position (g : M ≃ₜ M) (z : ℤ) : M → M :=
  if 0 ≤ z then g^[z.toNat] else g.symm^[z.natAbs]

theorem position_forward (g : M ≃ₜ M) (n : ℕ) :
    position g n = g^[n] := by simp [position]

theorem position_backward (g : M ≃ₜ M) (n : ℕ) :
    position g (-(n : ℤ)) = g.symm^[n] := by
  cases n with
  | zero => simp [position]
  | succ n =>
    rw [position,ite_eq_right (by omega),Int.natAbs_neg,Int.natAbs_natCast]

theorem position_cont (g : M ≃ₜ M) (z : ℤ) : Continuous (position g z) := by
  unfold position
  split
  · exact g.continuous.iterate _
  · exact g.symm.continuous.iterate _

def actual (g : M ≃ₜ M) (O : Set M) (x : M) : Tagged := by
  classical
  exact (x,fun z => decide (position g z x ∈ O))

theorem actual_label (g : M ≃ₜ M) (O : Set M) (x : M) (z : ℤ) :
    (actual g O x).2 z = true ↔ position g z x ∈ O := by
  classical
  simp [actual]

def Accurate (g : M ≃ₜ M) (O : Set M) (N : ℕ) (p : Tagged) : Prop :=
  ∀ z : ℤ, z.natAbs ≤ N → position g z p.1 ∈ O → p.2 z = true

def WindowSet (g : M ≃ₜ M) (O : Set M) (P : Set Tagged) (N : ℕ) : Set Tagged :=
  P ∩ {p | Accurate g O N p}

def Approximated (g : M ≃ₜ M) (O : Set M) (P : Set Tagged) (x : M) : Prop :=
  ∀ N : ℕ, x ∈ closure (Prod.fst '' WindowSet g O P N)


theorem compact_window {P : Set Tagged} (hP : IsCompact P)
    (hO : IsOpen O) (g : M ≃ₜ M) (N : ℕ) :
    IsCompact (WindowSet g O P N) := by
  apply hP.inter_right
  refine isClosed_iff_forall_filter.mpr ?_
  intro p l hl hh ht z hz hy
  have h1 : ∀ᶠ q in l, Accurate g O N q := le_principal_iff.mp hh
  have h2 : ∀ᶠ q in l, position g z q.1 ∈ O := by
    have hcont : Continuous (fun q : Tagged => position g z q.1) :=
      (position_cont g z).comp continuous_fst
    exact ht ((hcont.continuousAt (x := p)).preimage_mem_nhds (hO.mem_nhds hy))
  have hev : Continuous (fun q : Tagged => q.2 z) :=
    (continuous_apply z).comp continuous_snd
  have hu : Tendsto (fun q : Tagged => q.2 z) l (𝓝 (p.2 z)) :=
    hev.continuousAt.tendsto.mono_left ht
  exact isClosed_singleton.mem_of_tendsto hu
    ((h1.and h2).mono fun q hq => hq.1 z hz hq.2)

theorem actual_marked (H : Coordinates g K enc dec F R) (hO : IsOpen O)
    (hx : x ∈ O) (ha : Approximated g O (Marked g (enc '' K) dec F R B) x) :
    actual g O x ∈ Marked g (enc '' K) dec F R B := by
  let P := Marked g (enc '' K) dec F R B
  let T (N : ℕ) := WindowSet g O P N ∩ {p | p.1 = x}
  have hW (N : ℕ) := compact_window (compact_marked H B) hO g N
  have ht (N : ℕ) : IsCompact (T N) :=
    (hW N).inter_right (isClosed_eq continuous_fst continuous_const)
  have hn (N : ℕ) : (T N).Nonempty := by
    have hy := (hW N).image (show Continuous (Prod.fst : Tagged → M) from continuous_fst)
    obtain ⟨p,hp,he⟩ := hy.isClosed.closure_subset (ha N)
    exact ⟨p,hp,he⟩
  have hd (N : ℕ) : T (N+1) ⊆ T N := by
    rintro p ⟨⟨hp,hq⟩,he⟩
    exact ⟨⟨hp,fun z hz => hq z (by omega)⟩,he⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hd hn (ht 0) (fun n => (ht n).isClosed)
  have he : p.1 = x := (mem_iInter.mp hp 0).2
  have htag (z : ℤ) (hz : (actual g O x).2 z = true) : p.2 z = true := by
    apply (mem_iInter.mp hp z.natAbs).1.2 z le_rfl
    rw [he]
    exact (actual_label _ _ _ _).mp hz
  obtain ⟨v,hv⟩ := (mem_iInter.mp hp 0).1.1
  have hz : (actual g O x).2 0 = true := (actual_label _ _ _ _).mpr (by simpa [position])
  refine ⟨v,hz,?_,hv.2.2.1,?_,?_⟩
  · change x ∈ enc '' K
    exact he ▸ hv.2.1
  · intro n h
    change Passage _ _ _ _ _ _ _ _ x (g^[n] x) _
    rw [← he]
    exact hv.2.2.2.1 n (htag _ h)
  · intro n h
    change Passage _ _ _ _ _ _ _ _ x (g.symm^[n] x) _
    rw [← he]
    exact hv.2.2.2.2 n (htag _ h)


/-- On an interior window a finite run labelled at all visits to O
is accurate for that window. -/
theorem accurate_of_visits {N k i : ℕ} {I : Finset ℕ}
    (h : ∀ j < N, g^[j] x ∈ O → j ∈ I) (hl : k ≤ i) (hr : i+k < N) :
    Accurate g O k ((shift g)^[i] (x,labels I)) := by
  rw [shift_iter]
  intro z hz hy
  change position g z (g^[i] x) ∈ O at hy
  change labels I (z+i) = true
  have hle : 0 ≤ z+i := by omega
  have ht : position g z (g^[i] x) = g^[(z+i).toNat] x := by
    unfold position
    split
    · rw [←iterate_add_apply,show z.toNat+i = (z+i).toNat by omega]
    · have he : g^[z.natAbs] (g^[(z+i).toNat] x) = g^[i] x := by
        rw [←iterate_add_apply,show z.natAbs+(z+i).toNat = i by omega]
      rw [←he]
      exact (show LeftInverse g.symm g from g.symm_apply_apply).iterate _ _
  rw [ht] at hy
  exact decide_eq_true ⟨hle,h _ (by omega) hy⟩

/-- At actual visits of the physical orbit to O, in both time
directions, the slow space is precisely a line. The planes U and S
test the other 27 exponents. -/
def Physical (g : M ≃ₜ M) (O L : Set M) (dec : M → Ends) (F R : Derivs)
    (B : ℝ → ℝ) (x : M) : Prop :=
  (∃ᶠ n : ℕ in atTop, g^[n] x ∈ O) ∧
  (∃ᶠ n : ℕ in atTop, g.symm^[n] x ∈ O) ∧
  (∃ v, Central g L dec F R B (actual g O x) v ∧ v.1 ≠ 0 ∧
    ∀ u, Slow dec F R (actual g O x) u ↔ ∃ t : ℝ, u = t • v) ∧
  (∃ U S : Submodule ℝ Ends,
    Module.finrank ℝ U = 14 ∧ Module.finrank ℝ S = 13 ∧
    (∀ n : ℕ, g^[n] x ∈ O → ∀ u ∈ U, 2^n * ‖u‖ ≤ ‖F n (dec x) u‖) ∧
    (∀ n : ℕ, g.symm^[n] x ∈ O → ∀ u ∈ S, 2^n * ‖u‖ ≤ ‖R n (dec x) u‖))


theorem physical_of_marked_ae {ν : ProbabilityMeasure M}
    (hO : IsOpen O) (hν : Ergodic (g : M → M) (ν : Measure M)) :
    ∀ᵐ x ∂(ν : Measure M), x ∈ O → actual g O x ∈ Marked g L dec F R B →
      Physical g O L dec F R B x := by
  have hr : MeasurePreserving (g.symm : M → M) (ν : Measure M) ν :=
    MeasurePreserving.symm g.toMeasurableEquiv hν.toMeasurePreserving
  filter_upwards [hν.toMeasurePreserving.conservative.ae_frequently_mem_of_mem_nhds,
    hr.conservative.ae_frequently_mem_of_mem_nhds] with x h₁ h₂ ho hm
  obtain ⟨v,hv⟩ := hm
  have h1 := h₁ O (hO.mem_nhds ho)
  have h2 := h₂ O (hO.mem_nhds ho)
  have hf (n : ℕ) (hn : g^[n] x ∈ O) : (actual g O x).2 n = true :=
    (actual_label _ _ _ _).mpr (by rw [position_forward]; exact hn)
  have hb (n : ℕ) (hn : g.symm^[n] x ∈ O) : (actual g O x).2 (-(n : ℤ)) = true :=
    (actual_label _ _ _ _).mpr (by rw [position_backward]; exact hn)
  obtain ⟨U,S,hd,he,hf',hb'⟩ := hv.plane_counts
  exact ⟨h1,h2,⟨v,hv,hv.unique_line ⟨h1.mono hf,h2.mono hb⟩⟩,
    ⟨U,S,hd,he,fun n hn => hf' n (hf n hn),fun n hn => hb' n (hb n hn)⟩⟩

theorem physical_ae {μ ν : ProbabilityMeasure M}
    (H : Coordinates g K enc dec F R) (hO : IsOpen O)
    (ha : ∀ x ∈ (μ : Measure M).support, x ∈ O →
      Approximated g O (Marked g (enc '' K) dec F R B) x)
    (hν : Ergodic (g : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support) :
    ∀ᵐ x ∂(ν : Measure M), x ∈ O → Physical g O (enc '' K) dec F R B x := by
  have hs' : ∀ᵐ x ∂(ν : Measure M), x ∈ (ν : Measure M).support := Measure.support_mem_ae
  filter_upwards [hs',physical_of_marked_ae (L := enc '' K) (dec := dec) (F := F)
    (R := R) (B := B) hO hν] with x hx h ho
  exact h ho (actual_marked H hO ho (ha x (hs hx) ho))

#print axioms actual_marked
#print axioms physical_ae
end Closing.Fold.Exponent

