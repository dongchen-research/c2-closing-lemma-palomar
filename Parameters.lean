module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Sections 2, 9 and 10. Choosing real parameters in prescribed
neighborhoods while keeping algebraic independence inside ℂ. -/
open Set
noncomputable section
namespace Closing.Analytic.Parameters

variable (F : Type) [Field F] [Algebra F ℂ]

/-- A real interval contains an element transcendental over any countable
field of complex coefficients. -/
theorem choose_one [Countable F] {a b : ℝ} (h : a < b) :
    ∃ x ∈ Ioo a b, Transcendental F (x : ℂ) := by
  let S : Set ℝ := Complex.ofReal ⁻¹' {z : ℂ | IsAlgebraic F z}
  have hs : S.Countable := (Algebraic.countable F ℂ).preimage Complex.ofReal_injective
  have hn : ¬ Ioo a b ⊆ S := fun he =>
    h.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hs.mono he))
  exact Set.not_subset.mp hn

theorem countable_adjoin [Countable F] {s : Set ℂ} (hs : s.Countable) :
    Countable (IntermediateField.adjoin F s) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (IntermediateField.cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 hs.le_aleph0) le_rfl)

theorem countable_alg [Countable F] : Countable (algebraicClosure F ℂ) := by
  have h : (algebraicClosure F ℂ : Set ℂ).Countable := by
    simpa only [show (algebraicClosure F ℂ : Set ℂ) = {z | IsAlgebraic F z} by
      ext; exact mem_algebraicClosure_iff] using Algebraic.countable F ℂ
  exact h.to_subtype

/-- The embedding of a real tuple into complex parameter space. -/
def embed {I : Type*} (x : I → ℝ) (i : I) : ℂ := x i

def push {I : Type*} (x : I → ℝ) (c : ℝ) (o : Option I) := o.elim c x

theorem embed_push {I : Type*} (x : I → ℝ) (c : ℝ) :
    embed (push x c) = fun o : Option I => o.elim (c : ℂ) (embed x) := by
  funext o
  cases o <;> rfl

theorem choose_box [Countable F] {I : Type*} [Finite I] (a b : I → ℝ)
    (h : ∀ i, a i < b i) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Ioo (a i) (b i)) ∧ AlgebraicIndependent F (embed x) := by
  revert a b
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro a b h
    obtain ⟨x,hx,hi⟩ := ih (a ∘ e) (b ∘ e) (fun i => h (e i))
    refine ⟨x ∘ e.symm,?_,hi.comp e.symm e.symm.injective⟩
    intro j
    simpa using hx (e.symm j)
  | h_empty =>
    intro a b _
    exact ⟨fun _ => 0,fun i => isEmptyElim i,algebraicIndependent_empty_type⟩
  | h_option ih =>
    intro a b h
    obtain ⟨x,hx,hi⟩ := ih (a ∘ some) (b ∘ some) (fun i => h (some i))
    have := countable_adjoin F (finite_range (embed x)).countable
    obtain ⟨c,hc,ht⟩ := choose_one (IntermediateField.adjoin F (range (embed x))) (h none)
    refine ⟨push x c,?_,?_⟩
    · rintro (_ | i)
      · exact hc
      · exact hx i
    · rw [embed_push]
      exact AlgebraicIndependent.option_iff.mpr
        ⟨hi,IntermediateField.transcendental_adjoin_iff.mp ht⟩

theorem choose_open [Countable F] {I : Type*} [Finite I]
    {U : Set (I → ℝ)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, AlgebraicIndependent F (embed x) ∧
      Countable (IntermediateField.adjoin F (range (embed x))) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨c,hc⟩ := hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  obtain ⟨x,hx,hi⟩ := choose_box F (fun i => c i - ε) (fun i => c i + ε)
    (fun i => by linarith)
  refine ⟨x,hb ?_,hi,countable_adjoin F (finite_range _).countable⟩
  apply Metric.mem_ball.mpr
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq,abs_lt]
  obtain ⟨h1,h2⟩ := hx i
  constructor <;> linarith

#print axioms choose_open
#print axioms countable_alg

/-- Add an arbitrary finite block after the earlier choices. The open
set may be determined by those choices, for instance the neighborhood
of admissible twelve-row projections after the ovals have been fixed. -/
theorem extend_open [Countable F] {I J : Type*} [Finite I] [Finite J] {x : I → ℝ}
    (hx : AlgebraicIndependent F (embed x)) {U : Set (J → ℝ)} (ho : IsOpen U)
    (hu : U.Nonempty) :
    ∃ z ∈ U,
      AlgebraicIndependent (IntermediateField.adjoin F (range (embed x))) (embed z) ∧
      AlgebraicIndependent F (Sum.elim (embed z) (embed x)) ∧
      Countable (IntermediateField.adjoin F (range (Sum.elim (embed z) (embed x)))) := by
  have := countable_adjoin F (finite_range (embed x)).countable
  obtain ⟨z,hz,hi,_⟩ := choose_open (IntermediateField.adjoin F (range (embed x))) ho hu
  exact ⟨z,hz,hi,hx.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp hi),
    countable_adjoin F (finite_range _).countable⟩

/-- Append a single parameter in an arbitrary interval. -/
theorem extend_interval [Countable F] {I : Type*} [Finite I] {x : I → ℝ}
    (hx : AlgebraicIndependent F (embed x)) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Ioo a b, AlgebraicIndependent F (embed (push x t)) := by
  have := countable_adjoin F (finite_range (embed x)).countable
  obtain ⟨t,ht,hi⟩ := choose_one (IntermediateField.adjoin F (range (embed x))) h
  refine ⟨t,ht,?_⟩
  rw [embed_push]
  exact AlgebraicIndependent.option_iff.mpr
    ⟨hx,IntermediateField.transcendental_adjoin_iff.mp hi⟩

variable {F}

/-- In particular τ is transcendental over all other parameters even
when some of those were chosen later. Algebraic coefficients may be
included in the ground field. -/
theorem any_coordinate {I : Type*} {x : I → ℂ} (hx : AlgebraicIndependent F x)
    (i : I) :
    Transcendental (IntermediateField.adjoin (algebraicClosure F ℂ) (x '' {i}ᶜ)) (x i) := by
  apply IntermediateField.transcendental_adjoin_iff.mpr
  exact hx.algebraicClosure.transcendental_adjoin (by simp)

/-- The same tuple is independent in the real field and over the
complex algebraic numbers, as required by the fourth-root specialization. -/
theorem independence_transfer {I : Type*} {x : I → ℝ}
    (hx : AlgebraicIndependent ℚ (embed x)) :
    AlgebraicIndependent ℚ x ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (embed x) :=
  ⟨AlgebraicIndependent.of_comp Complex.ofRealHom.toRatAlgHom hx,hx.algebraicClosure⟩

#print axioms extend_open
#print axioms extend_interval
#print axioms any_coordinate
#print axioms independence_transfer

/-- A choice on a nonempty open set containing a prescribed interval.
Earlier variables are kept fixed. -/
theorem extend_scalar [Countable F] {I : Type*} [Finite I] {x : I → ℝ}
    (hx : AlgebraicIndependent F (embed x)) {S : Set ℝ} (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ t ∈ S, AlgebraicIndependent F (embed (push x t)) := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hu)
  obtain ⟨t,⟨hl,hr⟩,h⟩ := extend_interval F hx (show u - ε < u + ε by linarith)
  refine ⟨t,hb (Metric.mem_ball.mpr ?_),h⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

abbrev First := Fin 4
abbrev Shape := Option (Option (Option (Option First)))
abbrev Rows := Fin 12 × Fin 22

def shape (x : First → ℝ) (g τ δ ν : ℝ) : Shape → ℝ :=
  push (push (push (push x g) τ) δ) ν

def allValues (x : First → ℝ) (g τ δ ν : ℝ) (p : Rows → ℝ) : Rows ⊕ Shape → ℂ :=
  Sum.elim (embed p) (embed (shape x g τ δ ν))

def tauIndex : Rows ⊕ Shape := Sum.inr (some (some none))

/-- Starting with C₀,C₁,C₂,λ₀, choose g₂,τ,δ,ν in that order,
and finally all twelve rows of the projection. The admissible open
sets may depend arbitrarily on the preceding choices. -/
theorem choose_shape_and_rows (x : First → ℝ) (hx : AlgebraicIndependent ℚ (embed x))
    (G : Set ℝ) (T : ℝ → Set ℝ) (D : ℝ → ℝ → Set ℝ)
    (V : ℝ → ℝ → ℝ → Set ℝ) (U : ℝ → ℝ → ℝ → ℝ → Set (Rows → ℝ))
    (hG : IsOpen G ∧ G.Nonempty)
    (hT : ∀ g ∈ G, IsOpen (T g) ∧ (T g).Nonempty)
    (hD : ∀ g ∈ G, ∀ τ ∈ T g, IsOpen (D g τ) ∧ (D g τ).Nonempty)
    (hV : ∀ g ∈ G, ∀ τ ∈ T g, ∀ δ ∈ D g τ, IsOpen (V g τ δ) ∧ (V g τ δ).Nonempty)
    (hU : ∀ g ∈ G, ∀ τ ∈ T g, ∀ δ ∈ D g τ, ∀ ν ∈ V g τ δ,
      IsOpen (U g τ δ ν) ∧ (U g τ δ ν).Nonempty) :
    ∃ g ∈ G, ∃ τ ∈ T g, ∃ δ ∈ D g τ, ∃ ν ∈ V g τ δ, ∃ p ∈ U g τ δ ν,
      let y := allValues x g τ δ ν p
      AlgebraicIndependent ℚ x ∧ AlgebraicIndependent ℚ y ∧
      AlgebraicIndependent (IntermediateField.adjoin ℚ (range (embed (shape x g τ δ ν))))
        (embed p) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) y ∧
      Transcendental (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (y '' {tauIndex}ᶜ))
        (τ : ℂ) ∧
      Countable (IntermediateField.adjoin ℚ (range y)) := by
  obtain ⟨g,hg,ig⟩ := extend_scalar hx hG.1 hG.2
  obtain ⟨τ,ht,it⟩ := extend_scalar ig (hT g hg).1 (hT g hg).2
  obtain ⟨δ,hd,id⟩ := extend_scalar it (hD g hg τ ht).1 (hD g hg τ ht).2
  obtain ⟨ν,hv,iv⟩ := extend_scalar id (hV g hg τ ht δ hd).1 (hV g hg τ ht δ hd).2
  obtain ⟨ho,hn⟩ := hU g hg τ ht δ hd ν hv
  obtain ⟨p,hp,ip,iy,hc⟩ := extend_open ℚ iv ho hn
  exact ⟨g,hg,τ,ht,δ,hd,ν,hv,p,hp,
    (independence_transfer hx).1,iy,ip,iy.algebraicClosure,any_coordinate iy tauIndex,hc⟩

#print axioms choose_shape_and_rows
end Closing.Analytic.Parameters
end
