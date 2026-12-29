module

public import ClosingVerification.TuningMiranda
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section
/-! The two-dimensional tuning lemma for the original mark.

The index 0 is the first mark. At each finite depth we extend the two
bounded errors by Tietze, preserving their bounds. The extended recursion
points strictly out through every face. Once any coordinate has left
its interval, it stays outside. Applying the planar intermediate value
theorem to the terminal map therefore finds a parameter satisfying all
preceding bounds. We then intersect the compact nested sets. -/
noncomputable section
namespace Closing.Tuning

def prefixSet (a b : ℝ) (z : ℕ → Point → Point) (n : ℕ) : Set Point :=
  {p | p ∈ box a b ∧ ∀ i < n, z i p ∈ box a b}

variable {a b u v : ℝ} {z : ℕ → Point → Point} {n : ℕ}

@[simp] theorem prefix_zero (a b : ℝ) (z : ℕ → Point → Point) :
    prefixSet a b z 0 = box a b := by ext; simp [prefixSet]

theorem prefix_succ (a b : ℝ) (z : ℕ → Point → Point) (n : ℕ) :
    prefixSet a b z (n+1) = prefixSet a b z n ∩ z n ⁻¹' box a b := by
  ext p
  constructor
  · intro h
    exact ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 n (by omega)⟩
  · intro h
    refine ⟨h.1.1, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact h.1.2 _ h'
    · exact h.2

theorem prefix_closed (hc : ∀ n, ContinuousOn (z n) (prefixSet a b z n)) (n : ℕ) :
    IsClosed (prefixSet a b z n) := by
  induction n with
  | zero => rw [prefix_zero]; exact box_closed a b
  | succ n ih =>
    rw [prefix_succ]
    exact (hc n).preimage_isClosed_of_isClosed ih (box_closed a b)

private theorem extend_error {s : Set Point} (hs : IsClosed s)
    (f : Point → ℝ) (hf : ContinuousOn f s) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ s, |f p| ≤ c) :
    ∃ g : Point → ℝ, Continuous g ∧ (∀ p, |g p| ≤ c) ∧ ∀ p ∈ s, g p = f p := by
  let ff : C(s,ℝ) := ⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hff (x : s) : ff x ∈ Set.Icc (-c) c := abs_le.mp (h _ x.property)
  obtain ⟨g,hg,he⟩ := ff.exists_restrict_eq_forall_mem_of_closed
    hff ⟨0,neg_nonpos.mpr hc,hc⟩ hs
  refine ⟨g,g.continuous,fun p => abs_le.mpr (hg p),fun p hp => ?_⟩
  exact DFunLike.congr_fun he ⟨p,hp⟩

private theorem escape {x e : ℝ} (ha : 0 < a) (hu : 2 ≤ u) (he : |e| ≤ u * (a/5)) :
    (x ≤ -a → u*x + e < -a) ∧ (a ≤ x → a < u*x + e) := by
  have h : 2*a ≤ u*a := mul_le_mul_of_nonneg_right hu ha.le
  have hp : 0 ≤ u := by linarith
  rw [abs_le] at he
  constructor
  · intro hx
    have := mul_le_mul_of_nonneg_left hx hp
    nlinarith
  · intro hx
    have := mul_le_mul_of_nonneg_left hx hp
    nlinarith

private structure Extended (a b : ℝ) (z : ℕ → Point → Point) (n : ℕ)
    (F : Point → Point) : Prop where
  cont : Continuous F
  agree : ∀ p ∈ prefixSet a b z n, F p = z n p
  valid : ∀ p ∈ box a b, F p ∈ box a b → p ∈ prefixSet a b z n
  left : ∀ p : Point, p.1 = -a → (F p).1 ≤ -a
  right : ∀ p : Point, p.1 = a → a ≤ (F p).1
  bottom : ∀ p : Point, p.2 = -b → (F p).2 ≤ -b
  top : ∀ p : Point, p.2 = b → b ≤ (F p).2

private theorem extended (ha : 0 < a) (hb : 0 < b) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h0 : ∀ p ∈ box a b, z 0 p = p)
    (hc : ∀ n, ContinuousOn (z n) (prefixSet a b z n))
    (he : ∀ n, ∀ p ∈ prefixSet a b z (n+1),
      |(z (n+1) p).1 - u * (z n p).1| ≤ u * (a/5) ∧
      |(z (n+1) p).2 - v * (z n p).2| ≤ v * (b/5)) (n : ℕ) :
    ∃ F, Extended a b z n F := by
  induction n with
  | zero =>
    exact ⟨id,continuous_id,fun p hp => (h0 p hp.1).symm,
      fun p hp _ => by simpa only [prefix_zero] using hp,fun _ h => h.le,
      fun _ h => h.ge,fun _ h => h.le,fun _ h => h.ge⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have hmono : prefixSet a b z (n+1) ⊆ prefixSet a b z n := by
      rw [prefix_succ]; exact Set.inter_subset_left
    have hprev := (hc n).mono hmono
    obtain ⟨g,hg,hg',hge⟩ := extend_error (prefix_closed hc (n+1))
      (fun p => (z (n+1) p).1 - u * (z n p).1)
      ((hc _).fst.sub (continuousOn_const.mul hprev.fst)) (by positivity : 0 ≤ u * (a/5))
      (fun p hp => (he n p hp).1)
    obtain ⟨h,hh,hh',hhe⟩ := extend_error (prefix_closed hc (n+1))
      (fun p => (z (n+1) p).2 - v * (z n p).2)
      ((hc _).snd.sub (continuousOn_const.mul hprev.snd)) (by positivity : 0 ≤ v * (b/5))
      (fun p hp => (he n p hp).2)
    have ex (p : Point) := escape (x := (F p).1) ha hu (hg' p)
    have ey (p : Point) := escape (x := (F p).2) hb hv (hh' p)
    refine ⟨fun p => (u * (F p).1 + g p, v * (F p).2 + h p),
      ((continuous_const.mul hF.cont.fst).add hg).prodMk ((continuous_const.mul hF.cont.snd).add hh),
      ?_,?_,fun p hp => ((ex p).1 (hF.left p hp)).le,fun p hp => ((ex p).2 (hF.right p hp)).le,
      fun p hp => ((ey p).1 (hF.bottom p hp)).le,fun p hp => ((ey p).2 (hF.top p hp)).le⟩
    · intro p hp
      rw [hF.agree p (hmono hp),hge p hp,hhe p hp,add_sub_cancel,add_sub_cancel]
    · intro p hp hnew
      have hold : F p ∈ box a b :=
        ⟨⟨le_of_not_ge (fun t => (not_lt_of_ge hnew.1.1) ((ex p).1 t)),
          le_of_not_ge (fun t => (not_lt_of_ge hnew.1.2) ((ey p).1 t))⟩,
          le_of_not_ge (fun t => (not_lt_of_ge hnew.2.1) ((ex p).2 t)),
          le_of_not_ge (fun t => (not_lt_of_ge hnew.2.2) ((ey p).2 t))⟩
      have hp' := hF.valid p hp hold
      rw [prefix_succ]
      exact ⟨hp',show z n p ∈ box a b by rw [← hF.agree p hp']; exact hold⟩

/-- Joint tuning with no auxiliary parameters. The continuous recursion
needs to be available only where all previous pairs lie in the box. -/
theorem joint (ha : 0 < a) (hb : 0 < b) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (z : ℕ → Point → Point) (h0 : ∀ p ∈ box a b, z 0 p = p)
    (hc : ∀ n, ContinuousOn (z n) (prefixSet a b z n))
    (he : ∀ n, ∀ p ∈ prefixSet a b z (n+1),
      |(z (n+1) p).1 - u * (z n p).1| ≤ u * (a/5) ∧
      |(z (n+1) p).2 - v * (z n p).2| ≤ v * (b/5)) :
    ∃ p ∈ box a b, ∀ n, z n p ∈ box a b := by
  have hn (n : ℕ) : (prefixSet a b z n).Nonempty := by
    obtain ⟨F,hF⟩ := extended ha hb hu hv h0 hc he n
    obtain ⟨p,hp,hp'⟩ := miranda ha hb F hF.cont.continuousOn
      (fun p _ h => (hF.left p h).trans_lt (neg_neg_of_pos ha))
      (fun p _ h => ha.trans_le (hF.right p h))
      (fun p _ h => (hF.bottom p h).trans_lt (neg_neg_of_pos hb))
      (fun p _ h => hb.trans_le (hF.top p h))
    exact ⟨p,hF.valid _ hp (by rw [hp']; exact
      ⟨⟨neg_nonpos.mpr ha.le,neg_nonpos.mpr hb.le⟩,ha.le,hb.le⟩)⟩
  have hd (n : ℕ) : prefixSet a b z (n+1) ⊆ prefixSet a b z n := by
    rw [prefix_succ]; exact Set.inter_subset_left
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ hd hn (by rw [prefix_zero]; exact box_compact _ _) (prefix_closed hc)
  have hp' := Set.mem_iInter.mp hp
  exact ⟨p,(hp' 0).1, fun n => (hp' (n+1)).2 n (Nat.lt_succ_self n)⟩

/-- Specialization to the bounds of Lemma 6.1. Here S = ∑ ℓⱼ⁻¹
and ϱ is the scale r^(5/2). The proof only needs positivity of ϱ. -/
theorem mark {ϱ S r : ℝ} (hϱ : 0 < ϱ) (hr : 0 < r) (hS : 2*r ≤ S)
    (z : ℕ → Point → Point) (h0 : ∀ p ∈ box (1000*ϱ) (100*ϱ), z 0 p = p)
    (hc : ∀ n, ContinuousOn (z n) (prefixSet (1000*ϱ) (100*ϱ) z n))
    (he : ∀ n, ∀ p ∈ prefixSet (1000*ϱ) (100*ϱ) z (n+1),
      |(z (n+1) p).1 - S/r * (z n p).1| ≤ 200*S*ϱ/r ∧
      |(z (n+1) p).2 - 4 * (z n p).2| ≤ 5*4*ϱ) :
    ∃ p ∈ box (1000*ϱ) (100*ϱ), ∀ n, z n p ∈ box (1000*ϱ) (100*ϱ) := by
  refine joint (by positivity) (by positivity) ((le_div_iff₀ hr).mpr hS)
    (by norm_num : (2:ℝ) ≤ 4) z h0 hc ?_
  intro n p hp
  obtain ⟨h₁,h₂⟩ := he n p hp
  exact ⟨h₁.trans_eq (by ring),h₂.trans (by linarith)⟩

#print axioms joint
#print axioms mark
end Closing.Tuning

