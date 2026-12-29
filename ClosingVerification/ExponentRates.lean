module

public import ClosingVerification.ExponentLimits
public import ClosingVerification.ExponentInverse
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
/-! Return times, and exponential growth along the full orbit. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal
namespace Closing.Fold.Exponent
open Global Mane
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

section Visits
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : X → X} {A : Set X}

private def hit (f : X → X) (A : Set X) (m : ℕ) : Set X :=
  {x | ∃ i : ℕ, i < m ∧ f^[i] x ∈ A}

private theorem hit_meas (hf : Measurable f) (ha : MeasurableSet A) (m : ℕ) :
    MeasurableSet (hit f A m) := by
  have h : hit f A m = ⋃ i : ℕ, ⋃ _ : i < m, f^[i] ⁻¹' A := by
    ext x
    simp only [hit,mem_iUnion,mem_ofPred_eq,mem_preimage,exists_prop]
  rw [h]
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun _ => hf.iterate i ha)

private def missed (f : X → X) (A : Set X) (m : ℕ) : Set X :=
  A \ (f ⁻¹' hit f A m)

/-- The mass of points in A missing their next m visits is the increase
of the mass of points that hit A in a window of length m. -/
private theorem missed_sum (hf : MeasurePreserving f μ μ) (ha : MeasurableSet A) :
    ∑' m, μ (missed f A m) ≠ ∞ := by
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, μ (missed f A i) = μ (hit f A n) := by
    induction n with
    | zero =>
      simp [show hit f A 0 = ∅ by ext; simp [hit]]
    | succ n ih =>
      have hd : Disjoint (f ⁻¹' hit f A n) (missed f A n) :=
        disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁
      have he : (f ⁻¹' hit f A n) ∪ missed f A n = hit f A (n+1) := by
        ext x
        constructor
        · rintro (⟨i,hi,hi'⟩|⟨hx,_⟩)
          · exact ⟨i+1,by omega,hi'⟩
          · exact ⟨0,by omega,hx⟩
        · rintro ⟨i,hi,hi'⟩
          by_cases h : f x ∈ hit f A n
          · exact Or.inl h
          · right
            cases i with
            | zero => exact ⟨hi',h⟩
            | succ i => exact (h ⟨i,by omega,hi'⟩).elim
      have hm := hit_meas hf.measurable ha n
      rw [Finset.sum_range_succ,ih,← hf.measure_preimage hm.nullMeasurableSet,
        ← measure_union hd (ha.diff (hf.measurable hm)),he]
  refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => (hsum n).trans_le (measure_mono (subset_univ _))

private theorem short_gap (hf : MeasurePreserving f μ μ) (ha : MeasurableSet A)
    (d : ℕ) (hd : 0 < d) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, f^[n] x ∈ A →
      ∃ k : ℕ, n < k ∧ d * (k-n) ≤ n ∧ f^[k] x ∈ A := by
  let E (i : Fin d) (m : ℕ) := f^[d*m+i.val] ⁻¹' missed f A m
  have hm (m : ℕ) : MeasurableSet (missed f A m) :=
    ha.diff (hf.measurable (hit_meas hf.measurable ha m))
  have hh (i : Fin d) : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, x ∉ E i m := by
    apply ae_eventually_notMem
    have he (m : ℕ) : μ (E i m) = μ (missed f A m) :=
      (hf.iterate _).measure_preimage (hm m).nullMeasurableSet
    simp_rw [he]
    exact missed_sum hf ha
  filter_upwards [ae_all_iff.mpr hh] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hx)
  filter_upwards [eventually_ge_atTop (N*d)] with n hn h
  have hni := hN (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn) ⟨n%d,Nat.mod_lt n hd⟩
  change f^[d*(n/d)+n%d] x ∉ missed f A (n/d) at hni
  rw [Nat.div_add_mod] at hni
  have hh : f (f^[n] x) ∈ hit f A (n/d) := by
    by_contra ht
    exact hni ⟨h,ht⟩
  obtain ⟨i,hi,hi'⟩ := hh
  refine ⟨(i+1)+n,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hi
  · rw [iterate_add_apply]
    exact hi'

/-- Arbitrarily small relative windows eventually contain a visit. -/
def Nonlacunary (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, n ≤ k ∧
    (k : ℝ) ≤ n + ε * n ∧ P k

theorem ae_nonlacunary (hf : MeasurePreserving f μ μ) (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, (∃ᶠ n : ℕ in atTop, f^[n] x ∈ A) → Nonlacunary (fun n => f^[n] x ∈ A) := by
  filter_upwards [ae_all_iff.mpr (fun d => short_gap hf ha (d+1) (Nat.succ_pos _))]
    with x hx hfreq ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 1 < (↑(d+1 : ℕ) : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hd.trans (by simp))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx d)
  obtain ⟨m,hm,hv⟩ := frequently_atTop.mp hfreq N
  have hv' : ∀ n ≥ m, ∃ k : ℕ, n ≤ k ∧ (d+1)*(k-n) ≤ n ∧ f^[k] x ∈ A := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨m,le_rfl,by simp,hv⟩
    | succ n hn ih =>
      obtain ⟨k,hk,hkn,hk'⟩ := ih
      rcases hk.eq_or_lt with rfl|hlt
      · obtain ⟨j,hj,hjn,hj'⟩ := hN _ (hm.trans hn) hk'
        exact ⟨j,hj,le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega) j))
          (hjn.trans (Nat.le_succ _)),hj'⟩
      · exact ⟨k,hlt,le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega) k))
          (hkn.trans (Nat.le_succ _)),hk'⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,hk,hkn,hkv⟩ := hv' n hn
  refine ⟨k,hk,?_,hkv⟩
  have hkn' : (↑(d+1 : ℕ) : ℝ) * ((k : ℝ) - n) ≤ n := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast hkn
  have hs := mul_le_mul_of_nonneg_left hkn' hε.le
  have hp := mul_le_mul_of_nonneg_right hd'.le (sub_nonneg.mpr (Nat.cast_le.mpr hk : (n : ℝ) ≤ k))
  linarith

/-- Ergodicity makes the forward sweep of a positive-measure set conull. -/
theorem ergodic_nonlacunary (hf : Ergodic f μ) (ha : MeasurableSet A) (ha' : 0 < μ A) :
    ∀ᵐ x ∂μ, Nonlacunary (fun n => f^[n] x ∈ A) := by
  let U := ⋃ i : ℕ, f^[i] ⁻¹' A
  have hu : MeasurableSet U :=
    MeasurableSet.iUnion (fun i => hf.measurable.iterate i ha)
  have hu' : f ⁻¹' U ≤ᵐ[μ] U := by
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show f x ∈ U from hx)
    exact mem_iUnion.mpr ⟨i+1,hi⟩
  have hu'' : ∀ᵐ x ∂μ, x ∈ U := by
    rcases hf.ae_empty_or_univ_of_preimage_ae_le hu.nullMeasurableSet hu' with he|he
    · exact False.elim (ha'.ne' (measure_mono_null
        (show A ⊆ U from fun x hx => mem_iUnion.mpr ⟨0,hx⟩) (ae_eq_empty.mp he)))
    · exact ae_iff.mpr (ae_eq_univ.mp he)
  filter_upwards [ae_nonlacunary hf.toMeasurePreserving ha,ae_all_iff.mpr
    (fun n => (hf.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hu'')] with x hx h
  apply hx
  apply frequently_atTop.mpr
  intro n
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h n)
  refine ⟨i+n,by omega,?_⟩
  rw [iterate_add_apply]
  exact hi

theorem ergodic_nonlacunary_both {e : X ≃ᵐ X} (hf : Ergodic e μ)
    (ha : MeasurableSet A) (ha' : 0 < μ A) :
    ∀ᵐ x ∂μ, Nonlacunary (fun n => e^[n] x ∈ A) ∧ Nonlacunary (fun n => e.symm^[n] x ∈ A) :=
  (ergodic_nonlacunary hf ha ha').and (ergodic_nonlacunary hf.symm ha ha')

end Visits

variable {g : M ≃ₜ M}

theorem tagged_nonlacunary {ν : ProbabilityMeasure Tagged}
    (hν : Ergodic (shift g) (ν : Measure Tagged)) :
    ∀ᵐ p ∂(ν : Measure Tagged), p.2 0 = true →
      Nonlacunary (fun n => p.2 n = true) ∧ Nonlacunary (fun n => p.2 (-(n : ℤ)) = true) := by
  have hs : MeasurePreserving (shiftEquiv g).symm (ν : Measure Tagged) ν :=
    MeasurePreserving.symm (shiftEquiv g).toMeasurableEquiv hν.toMeasurePreserving
  let U : Set Tagged := {p | p.2 0 = true}
  have heval : Continuous (fun p : Tagged => p.2 0) :=
    (continuous_apply (0 : ℤ)).comp continuous_snd
  have hU : IsOpen U := (isOpen_discrete ({true} : Set Bool)).preimage heval
  filter_upwards [ae_nonlacunary hν.toMeasurePreserving hU.measurableSet,
    ae_nonlacunary hs hU.measurableSet,frequent_ae hν] with p h₁ h₂ h₃ hp
  have he (n : ℕ) : ((shiftEquiv g).symm^[n] p).2 0 = p.2 (-(n : ℤ)) := by
    have ht : (shift g)^[n] ((shiftEquiv g).symm^[n] p) = p :=
      (show LeftInverse (shift g) (shiftEquiv g).symm from (shiftEquiv g).apply_symm_apply).iterate n p
    rw [shift_iter] at ht
    simpa using congrArg (fun q : Tagged => q.2 (-(n : ℤ))) ht
  simp only [U,mem_ofPred_eq,shift_iter,zero_add] at h₁
  simp only [U,mem_ofPred_eq,he] at h₂
  exact ⟨h₁ (h₃ hp).1,h₂ (h₃ hp).2⟩

private theorem log_distance {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : Within C x y) :
    |Real.log x - Real.log y| ≤ Real.log C := by
  have hc' : 0 < C := pos_of_mul_pos_left (hx.trans_le hc.1) hy.le
  have h₁ := Real.log_le_log hx hc.1
  have h₂ := Real.log_le_log hy hc.2
  rw [Real.log_mul hc'.ne' hy.ne'] at h₁
  rw [Real.log_mul hc'.ne' hx.ne'] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem log_dist_iter {w : ℕ → ℝ} {C : ℝ} (hw : ∀ n, 0 < w n)
    (hs : ∀ n, Within C (w n) (w (n+1))) {n k : ℕ} (hn : n ≤ k) :
    |Real.log (w n) - Real.log (w k)| ≤ ((k : ℝ) - n) * |Real.log C| := by
  induction k,hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    refine (abs_sub_le _ (Real.log (w k)) _).trans ?_
    have h := (log_distance (hw k) (hw (k+1)) (hs k)).trans (le_abs_self _)
    rw [Nat.cast_succ]
    linarith

def ZeroRate (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 0)

theorem ZeroRate.root {w : ℕ → ℝ} (hw : ZeroRate w) :
    Tendsto (fun n : ℕ => w n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp hw.2
  simpa only [Function.comp_def,Real.exp_zero,Real.rpow_def_of_pos (hw.1 _),div_eq_mul_inv] using h

/-- Bounded one-step distortion extends the two-sided estimates at
nonlacunary marked times to zero logarithmic growth at every time. -/
theorem nonlacunary_zero {w : ℕ → ℝ} {C : ℝ} {P : ℕ → Prop}
    (hp : Nonlacunary P) (hw : ∀ n, 0 < w n) (hs : ∀ n, Within C (w n) (w (n+1)))
    (hmark : ∀ α : ℝ, 1 < α → ∃ D : ℝ, ∀ k, P k → Within (D * α^k) 1 (w k)) :
    ZeroRate w := by
  refine ⟨hw,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := min 1 ((ε/4) / (|Real.log C| + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ * |Real.log C| ≤ ε/4 := by
    have h : δ ≤ ε/4 / (|Real.log C| + 1) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < |Real.log C| + 1)).mp h
    linarith
  have hα : 1 < Real.exp (ε/4) := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨D,hD⟩ := hmark _ hα
  filter_upwards [hp δ hδ,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (|Real.log D| / (ε/4))), eventually_gt_atTop 0] with n h hn hn0
  obtain ⟨k,hk,hk',hm⟩ := h
  have hdp : 0 < D * Real.exp (ε/4)^k := pos_of_mul_pos_left
    (one_pos.trans_le (hD k hm).1) (hw _).le
  have hd : 0 < D := pos_of_mul_pos_left hdp (by positivity)
  have h₁ := log_distance one_pos (hw k) (hD k hm)
  rw [Real.log_one,zero_sub,abs_neg,Real.log_mul hd.ne' (by positivity),Real.log_pow,
    Real.log_exp] at h₁
  have h₂ := log_dist_iter hw hs hk
  have h₃ := abs_sub_le (Real.log (w n)) (Real.log (w k)) 0
  simp only [sub_zero] at h₃
  have hlim := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp hn
  have hkn : (k : ℝ) ≤ 2*n := by
    have hl : δ ≤ 1 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h₄ := mul_le_mul_of_nonneg_right hkn (by positivity : 0 ≤ ε/4)
  have h₅ := mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h₆ := mul_le_mul_of_nonneg_right hk' (abs_nonneg (Real.log C))
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn',div_lt_iff₀ hn']
  linarith [le_abs_self (Real.log D)]

theorem ZeroRate.scale {w : ℕ → ℝ} (hw : ZeroRate w) {a : ℝ} (ha : 0 < a) :
    ZeroRate (fun n => a * w n) := by
  refine ⟨fun n => mul_pos ha (hw.1 n),?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log a / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Real.log_mul ha.ne' (hw.1 _).ne',add_div,zero_add] using ht.add hw.2

theorem ZeroRate.upper {w : ℕ → ℝ} (hw : ZeroRate w) {α : ℝ} (ha : 1 < α) :
    ∃ D : ℝ, ∀ n, w n ≤ D * α^n := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.2.eventually (gt_mem_nhds (Real.log_pos ha)))
  obtain ⟨D,hD⟩ := ((finite_Iic (N+1)).image (fun n => w n / α^n)).bddAbove
  refine ⟨max 1 D,fun n => ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < α^n)).mp
  rcases le_or_gt n (N+1) with h|h
  · exact (hD (mem_image_of_mem _ (show n ∈ Iic (N+1) from h))).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_one (by positivity),← Real.log_le_log_iff (hw.1 _) (by positivity), Real.log_pow,
      mul_comm]
    exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).mp (hN n (by omega))).le

theorem Nonlacunary.frequent {P : ℕ → Prop} (h : Nonlacunary P) : ∃ᶠ n in atTop, P n := by
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hn,k,hk,_,hP⟩ := ((eventually_ge_atTop N).and (h 1 one_pos)).exists
  exact hN k (hn.trans hk) hP

#print axioms ergodic_nonlacunary_both
#print axioms nonlacunary_zero
end Closing.Fold.Exponent

