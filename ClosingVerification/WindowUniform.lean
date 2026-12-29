module

public import ClosingVerification.WindowLimit

@[expose] public section
/-! Closed conditions on a compact product give a tolerance independent
of both the first depth of failure and the number of marked visits. -/
noncomputable section
namespace Closing.Window
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {F : Variation M J} {b θ C : ℝ} {L : ℕ} {x y : Record M J} {f : Tape M J}

omit [NormedSpace ℝ M] [NormedSpace ℝ J] in
theorem disp_cont : Continuous (disp (M := M) (J := J)) := by
  apply continuous_pi
  intro i
  unfold disp displacement U W T
  split_ifs <;> fun_prop

theorem diff_cont (F : Variation M J) :
    Continuous (fun w : Record M J × Record M J => diff F w.1 w.2) := by
  have hc : Continuous (fun w : Record M J × Record M J => (z w.1, jet w.1)) := by
    unfold z jet; fun_prop
  have he : Continuous (fun w : Record M J × Record M J => err w.1) := by
    unfold err; fun_prop
  exact ((disp_cont.comp continuous_snd).sub (F.cont.comp hc)).sub he

theorem prior_closed (C : ℝ) :
    IsClosed {a : Rates × Record M J × Record M J | Prior C a.1 a.2.1 a.2.2} := by
  have ha : Continuous (fun a : Rates × Record M J × Record M J =>
      (a.1.2.2 : Direction)) := (AddCircle.continuous_mk' _).comp (by fun_prop)
  unfold Prior z jet U W
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

theorem proj_closed (C : ℝ) (F : Variation M J) :
    IsClosed {a : Rates × Record M J × Record M J | Projected F C a.1.1 a.2.1 a.2.2} := by
  have hw : Continuous (fun a : Rates × Record M J × Record M J =>
      row (diff F a.2.1 a.2.2)) :=
    row.continuous_of_finiteDimensional.comp ((diff_cont F).comp continuous_snd)
  have hp : Continuous (fun a : Rates × Record M J × Record M J =>
      second (diff F a.2.1 a.2.2)) :=
    second.continuous_of_finiteDimensional.comp ((diff_cont F).comp continuous_snd)
  unfold Projected T H err
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

theorem bad_closed (L : ℕ) (C : ℝ) (F : Variation M J) :
    IsClosed {a : Rates × Tape M J | Bad F L C a.1 a.2} := by
  unfold Bad
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => ?_) (isClosed_iInter fun i => isClosed_iInter fun _ => ?_))
  · unfold mass jet U W
    apply isClosed_le <;> fun_prop
  · exact (prior_closed (M := M) (J := J) C).preimage
      (show Continuous (fun a : Rates × Tape M J => (a.1,a.2 (i+1),a.2 i)) by fun_prop)
  · exact (proj_closed C F).preimage
      (show Continuous (fun a : Rates × Tape M J => (a.1,a.2 (i+2),a.2 (i+1))) by fun_prop)

def box (B : ℝ) : Set (Record M J) :=
  (univ ×ˢ Metric.closedBall 0 B) ×ˢ Metric.closedBall 0 B

theorem box_compact [FiniteDimensional ℝ M] [FiniteDimensional ℝ J] (B : ℝ) :
    IsCompact (box (M := M) (J := J) B) :=
  (isCompact_univ.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)

def Safe (F : Variation M J) (L : ℕ) (C B : ℝ) (p : Rates) : Prop :=
  ∀ f : Tape M J, (∀ i ≤ L+2, f i ∈ box B) → ¬ Bad F L C p f

theorem uniform [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
    (hb : 0 < b) (hL : 193 ≤ L) (hf : Faithful F L b θ) (C B : ℝ) :
    ∀ᶠ p : Rates in 𝓝 (0,b,θ), Safe F L C B p := by
  let K : Set (Tape M J) := Set.pi univ fun _ => box B
  have hk : IsCompact K := isCompact_univ_pi (fun _ => box_compact B)
  have hu : ∀ᶠ p : Rates in 𝓝 (0,b,θ), ∀ g ∈ K, ¬ Bad F L C p g := by
    apply hk.eventually_forall_of_forall_eventually
    intro g _
    exact (bad_closed L C F).isOpen_compl.mem_nhds
      (show ¬ Bad F L C (0,b,θ) g from no_limit hb hL hf)
  filter_upwards [hu] with p hp f hbound hbad
  let g := fun i => f (min i (L+2))
  have he (i) (hi : i ≤ L+2) : g i = f i := by simp [g,min_eq_left hi]
  apply hp g (fun i _ => hbound _ (min_le_right _ _))
  refine ⟨?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [he 0 (by omega)]; exact hbad.1
  · rw [he (i+1) (by omega),he i hi.le]
    exact hbad.2.1 i hi
  · rw [he (i+2) (by omega),he (i+1) (by omega)]
    exact hbad.2.2 i hi

theorem choose [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ) :
    ∃ L, 193 ≤ L ∧ ∀ C B : ℝ,
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (b,θ), Safe F L C B (s,p) := by
  obtain ⟨L,hL,hf⟩ := faithful hd hb h1 hθ
  refine ⟨L,hL,fun C B => ?_⟩
  have h := uniform hb hL hf C B
  rw [nhds_prod_eq] at h
  exact h.curry.filter_mono nhdsWithin_le_nhds
#print axioms uniform
#print axioms choose
end Closing.Window
