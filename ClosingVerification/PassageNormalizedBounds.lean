module

public import ClosingVerification.PassageNormalizedJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Size of an affine two-scale family, including the two unscaled
endpoint Hessians. The second variation at the unstable mark uses
the mixed estimate before either of the small divisors is applied. -/

noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered StripDomain
open scoped NNReal
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X W E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R γ δ M C₁ H K ω : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}
    {s : E → X × Y} {u : E → ℝ × W} {x : E}


structure Prepared (F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W))
    (s : E → X × Y) (u : E → ℝ × W) (x : E)
    (β Λ σ R M : ℝ) (ε : ℝ≥0) : Prop where
  pair_smooth : ContDiff ℝ 2 (pair s u)
  pair_zero : j2 (pair s u) x = 0
  pair_small : j1 (pair s u) x ≤ 2*M
  pair_size : j1 (pair s u) x ≤ 2*M*β^n
  joint : j1 s x + j1 u x ≤ 2*M
  joint_size : j1 s x + j1 u x ≤ 2*M*β^n
  size : mass n (pathSize (sAt F) (uAt F) (pair s u x)) ≤ R
  curvature : j2 (sAt F n) (pair s u x) ≤
    2*ε*(2/(1-(1/2+2*ε)))^2/(1-(1/2+2*ε))
  decay : ∀ i ≤ n, ‖sAt F i (pair s u x)‖ + j1 (sAt F i) (pair s u x) ≤
    stableFactor ε β R * β^i
  left : ∀ i ≤ n, ‖jetAt (low ∘ curve F i) (pair s u x)‖ ≤ (2*Λ)^i*R
  right : ∀ i ≤ n, ‖jetAt (high ∘ curve F i) (pair s u x)‖ ≤ (2*σ)^(n-i)*R

theorem Solves.prepare (h : B.Solves F) (hf : ContDiff ℝ 2 F)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε) :
    Prepared F s u x β Λ σ R M ε := by
  have hw : solved (contracting O B.H β) (expanding B.M B.ha)
      (fun x => (B.u x).1) (fun x => (B.u x).2) F := h
  have hj' : j1 s x + j1 u x ≤ 2*M*β^n := by
    refine (add_le_add a.js a.ju).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.hγ b.order n) b.hM) le_rfl
  have hj := hj'.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) b.hM)
    (pow_le_one₀ B.hb.le (B.stable.trans (by norm_num))))
  obtain ⟨_,hp,hp'⟩ := pair_bounds a.cs a.cu x
  have hz := a.hs
  rw [hz,a.hu,zero_add] at hp'
  let z := pair s u x
  have hr : ‖z.1‖ + ‖z.2‖ + 2 ≤ (1-(1/2+2*ε))*R :=
    (add_le_add le_rfl (show 2 ≤ 2*M by linarith [b.small])).trans a.size
  have H' := B.blocks
  obtain ⟨h₀,h₁,h₂⟩ := derived_bounds (H'.stable.trans H'.bq)
    (H'.unstable.trans H'.aq) H'.small H'.gap H'.sf H'.ug hf hw z
  have hm : mass n (pathSize (sAt F) (uAt F) z) ≤ R := by
    unfold pathSize mass
    rw [sum_add_distrib]
    refine (add_le_add h₀ h₁).trans ?_
    rw [← add_div,div_le_iff₀ (sub_pos.mpr H'.gap),mul_comm R]
    exact hr
  obtain ⟨hl,hu⟩ := fast_tails h hf z hm b.he b.ht
  refine ⟨a.cs.prodMk a.cu,hp'.antisymm (j2_nonneg _ _),hp.trans hj,hp.trans hj',hj,hj',
    hm,?_,fun i hi => (hw.decay hf H' z hr b.ha i hi).1,hl,hu⟩
  refine (le_add_of_nonneg_right (j2_nonneg (uAt F n) z)).trans ?_
  exact (point_mass (x := fun i => j2 (sAt F i) z + j2 (uAt F i) z)
    (fun _ _ => add_nonneg (j2_nonneg _ _) (j2_nonneg _ _)) (le_refl n)).trans h₂


theorem Solves.stable_hessian (_h : B.Solves F) (hf : ContDiff ℝ 2 F)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε)
    (p : Prepared F s u x β Λ σ R M ε) :
    j2 (sAt F n ∘ pair s u) x ≤ ω*(β^2)^n := by
  have hc : ContDiff ℝ 2 (sAt F n) := (smooth_curve hf n).fst
  have hh := j2_comp hc p.pair_smooth x
  rw [p.pair_zero,mul_zero,zero_add] at hh
  have hβ := B.hb
  have hε := sub_pos.mpr B.gap
  refine hh.trans ((mul_le_mul p.curvature
    (pow_le_pow_left₀ (j1_nonneg _ _) p.pair_size 2) (sq_nonneg _) (by positivity)).trans ?_)
  rw [mul_pow, ← pow_mul β n 2,Nat.mul_comm n, pow_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.hessS (by positivity)

theorem Solves.unstable_hessian (h : B.Solves F) (hf : ContDiff ℝ 2 F)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε)
    (p : Prepared F s u x β Λ σ R M ε)
    {D : ℝ} (hd : γ^2 ≤ D) (hd' : β^2/A ≤ D) :
    j2 (uAt F 0 ∘ pair s u) x ≤ ω*D^n := by
  have hw : solved (contracting O B.H β) (expanding B.M B.ha)
      (fun x => (B.u x).1) (fun x => (B.u x).2) F := h
  have hβ := B.hb
  have hR := b.hR
  have ha := B.ha
  have hM := b.hM
  have hp := hw.precompose hf a.cs a.cu
  obtain ⟨h₁,h₂⟩ := endpoint_formulas hw
  have hs' : sAt F 0 ∘ pair s u = s := by rw [h₁]; rfl
  have hu' : uAt F n ∘ pair s u = u := by rw [h₂]; rfl
  have hr : ‖s x‖ + ‖u x‖ + 2 ≤ (1-(1/2+2*ε))*R :=
    (add_le_add le_rfl (show 2 ≤ 2*M by linarith [b.small])).trans a.size
  have ha' : A⁻¹ < 1 := B.unstable.trans_lt (by norm_num)
  have hg : (0:ℝ) < 1-(1/2+2*ε) := sub_pos.mpr B.gap
  have hm : 0 ≤ mixedFactor ε A⁻¹ β R := by
    have := sub_pos.mpr ha'
    unfold mixedFactor stableFactor unstableFactor
    positivity
  have hu : 0 ≤ unstableFactor ε A⁻¹ R := by unfold unstableFactor; positivity
  have hs : 0 ≤ stableFactor ε β R := by unfold stableFactor; positivity
  have hh : (j1 s x + j1 u x)/(1-(1/2+2*ε)) ≤ H*β^n := by
    refine (div_le_div_of_nonneg_right p.joint_size hg.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right b.hh (by positivity)
  have hh' : mixedFactor ε A⁻¹ β R*j1 u x + unstableFactor ε A⁻¹ R*(j1 s x+j1 u x) ≤ H*β^n := by
    refine (add_le_add (mul_le_mul_of_nonneg_left a.ju hm)
      (mul_le_mul_of_nonneg_left p.joint_size hu)).trans ?_
    rw [← mul_assoc,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right b.hh' (by positivity)
  have hg' : stableFactor ε β R*j1 s x ≤ stableFactor ε β R*M*γ^n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a.js hs
  have hess : j2 (uAt F 0 ∘ pair s u) x ≤
      Real.exp (2*ε*R/A⁻¹)*(C₁*(2*ε)*(C₁*(2*ε)+2/(1-A⁻¹))*
        ((stableFactor ε β R*M*γ^n)^2+(H*β^n)^2*(A⁻¹)^n)) := by
    apply mark_box B.blocks hp x _ b.ha b.hc b.hc' b.hc'' (by rw [hu',a.hu]) (by rw [hs',a.hs])
      (by rwa [hs',hu'])
    · intro i hi
      exact (hw.variation hf B.blocks a.cs a.cu x hr hR b.ha i hi.le).trans (add_le_add hg'
        (mul_le_mul_of_nonneg_right hh' (by positivity)))
    · rw [dataSize,hs',hu']
      exact (add_le_add le_rfl p.joint).trans a.size
  have hd₀ : 0 ≤ D := (sq_nonneg _).trans hd
  refine hess.trans (le_trans ?_ (mul_le_mul_of_nonneg_right b.hessU (pow_nonneg hd₀ n)))
  have hc := zero_le_one.trans b.hc
  have := sub_pos.mpr ha'
  rw [mul_assoc (Real.exp _),mul_assoc (C₁*(2*ε)*(C₁*(2*ε)+2/(1-A⁻¹))),add_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (by positivity)) (by positivity)
  · rw [mul_pow,← pow_mul γ, Nat.mul_comm n,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hd n) (sq_nonneg _)
  · rw [mul_pow,← pow_mul β, Nat.mul_comm n,pow_mul,mul_assoc,← mul_pow,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' n) (sq_nonneg _)

#print axioms Solves.prepare
#print axioms Solves.stable_hessian
#print axioms Solves.unstable_hessian

end Closing.Local.Split.BoxForm
