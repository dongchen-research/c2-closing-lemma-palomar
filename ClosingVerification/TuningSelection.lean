module

public import ClosingVerification.TuningScalar
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Joint selection from the scalar comparison at one round.
The predicate OK records other propagated bounds, such as the Hessian
bound, which the one-round comparison must also preserve. -/
noncomputable section
namespace Closing.Tuning

def parameterBox (ϱ : ℝ) := box (1000*ϱ) (100*ϱ)

abbrev Sequence := ℕ → Point → Scalar

def pairs (D : Sequence) (n : ℕ) (p : Point) := jet (D n p)

def admissible (r ϱ : ℝ) (D : Sequence) (OK : ℕ → Point → Prop) (n : ℕ) : Set Point :=
  {p | p ∈ parameterBox ϱ ∧ ∀ i < n, pairs D i p ∈ parameterBox ϱ ∧
    Tangent r ϱ (D i p) ∧ OK i p}

private theorem affine_mark {r ϱ : ℝ} (hϱ : 0 < ϱ) {f : Scalar} {p : Point}
    (hf : ∀ x, f x = p.1 + p.2*x) :
    jet f = p ∧ Tangent r ϱ f := by
  have he : f = fun x => p.1 + p.2*x := funext hf
  have hd (x : ℝ) : deriv f x = p.2 := by
    rw [he]
    simp
  constructor
  · simp [jet,hf,hd]
  · intro x _
    simp [hf,hd,hϱ.le]

/-- Every new comparison is required only on the set where all earlier
links meet their estimates. No uniform modulus of continuity in n is assumed. -/
theorem select {r ϱ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10) (hϱ : 0 < ϱ)
    (D : Sequence) (OK : ℕ → Point → Prop)
    (h0 : ∀ p ∈ parameterBox ϱ, (∀ x, D 0 p x = p.1 + p.2*x) ∧ OK 0 p)
    (hc : ∀ n, ContinuousOn (pairs D n) (admissible r ϱ D OK n))
    (step : ∀ n, ∀ p ∈ admissible r ϱ D OK (n+1),
      Comparison r ϱ (D n p) (D (n+1) p) ∧ OK (n+1) p) :
    ∃ p ∈ parameterBox ϱ, ∀ n, pairs D n p ∈ parameterBox ϱ ∧
      Tangent r ϱ (D n p) ∧ OK n p := by
  let K := prefixSet (1000*ϱ) (100*ϱ) (pairs D)
  have initial (p) (hp : p ∈ parameterBox ϱ) :=
    affine_mark (r := r) hϱ (p := p) (h0 p hp).1
  have hprev (n : ℕ) : K n ⊆ admissible r ϱ D OK n ∧
      ∀ p ∈ K n, Tangent r ϱ (D n p) ∧ OK n p := by
    induction n with
    | zero =>
      exact ⟨fun p h => ⟨h.1, fun i hi => by omega⟩,
        fun p h => ⟨(initial p h.1).2,(h0 p h.1).2⟩⟩
    | succ n ih =>
      have hsub : K (n+1) ⊆ admissible r ϱ D OK (n+1) := by
        intro p hp
        have hpn : p ∈ K n := ⟨hp.1,fun i hi => hp.2 i (by omega)⟩
        refine ⟨hp.1,fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
        · exact (ih.1 hpn).2 _ h
        · exact ⟨hp.2 _ hi, ih.2 p hpn⟩
      refine ⟨hsub, ?_⟩
      intro p hp
      obtain ⟨hc',ho⟩ := step n p (hsub hp)
      obtain ⟨hb,ht,_⟩ := (hsub hp).2 n (Nat.lt_succ_self n)
      exact ⟨(parameter_step hr hr' hϱ hb ht hc').1,ho⟩
  have hS : 2*r ≤ Sstar := by rw [Sstar_eq]; linarith [DigitsReal.lam_pos]
  obtain ⟨p,hp,hz⟩ := mark hϱ hr hS (pairs D)
    (fun p hp => (initial p hp).1) (fun n => (hc n).mono (hprev n).1)
    (fun n p hp => by
      have hh := (hprev (n+1)).1 hp
      obtain ⟨hb,ht,_⟩ := hh.2 n (Nat.lt_succ_self n)
      exact (parameter_step hr hr' hϱ hb ht (step n p hh).1).2)
  exact ⟨p,hp,fun n => ⟨hz n,(hprev n).2 p ⟨hp,fun i _ => hz i⟩⟩⟩

#print axioms select
end Closing.Tuning

