module

public import ClosingVerification.PassageBox
public import ClosingVerification.PassageMark

@[expose] public section
/-! The Hessian estimate at the mark, for an actual boundary solution
with affine inputs at the two scales. -/
noncomputable section
namespace Closing.Passage
open Real ContinuousLinearMap
set_option maxHeartbeats 1200000
variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a b q R γ h C : ℝ} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
    {s : E → S} {u : E → U} {n : ℕ} {W : S × U → Saddle.Path n S U}

theorem solved.precompose (hw : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) :
    Family A B.symm.toContinuousLinearMap f g n
      (fun i => sAt W i ∘ pair s u) (fun i => uAt W i ∘ pair s u) := by
  have hy : ContDiff ℝ 2 (pair s u) := hs.prodMk hu
  refine ⟨fun i hi => ((hw.family hc).cs i hi).comp hy,
    fun i hi => ((hw.family hc).cu i hi).comp hy,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := path_eq hw i hi
  exact ⟨congrArg (fun y => y ∘ pair s u) h₁,congrArg (fun y => y ∘ pair s u) h₂⟩

def mixedFactor (ε a b R : ℝ) :=
  exp (ε*R/b) * (ε * (stableFactor ε b R * unstableFactor ε a R) / b * (a/(1-a)))

theorem solved.variation (hw : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (H : Blocks A B.symm.toContinuousLinearMap f g a b q ε)
    (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u)
    (x : E) (hr : ‖s x‖ + ‖u x‖ + 2 ≤ (1-(q+2*ε))*R)
    (hR : 0 ≤ R) (ht : a*ε*R ≤ 1/2) (i : ℕ) (hi : i ≤ n) :
    j1 (sAt W i ∘ pair s u) x + j1 (uAt W i ∘ pair s u) x ≤
    stableFactor ε b R * j1 s x +
      (mixedFactor ε a b R * j1 u x + unstableFactor ε a R * (j1 s x + j1 u x)) * a^(n-i) := by
  have ha := H.apos
  have hb := H.bpos
  have he := H.small
  have ha' : a < 1 := by linarith [H.gap,H.aq]
  have hb' : b ≤ 1 := by linarith [H.gap,H.bq]
  have hu₁ := (hw.decay hc H (s x,u x) hr ht i hi).2
  have hu₂ := j1_comp ((hw.family hc).cu i hi) (show ContDiff ℝ 2 (pair s u) from hs.prodMk hu) x
  have hu₃ := hu₂.trans (mul_le_mul
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hu₁) (pair_bounds hs hu x).2.1
      (j1_nonneg _ _) (by unfold unstableFactor; positivity))
  have hs₁ := hw.scaled hc H hs hu x hr hR ht i hi
  rw [add_mul,← add_assoc]
  refine add_le_add (hs₁.trans (add_le_add ?_ ?_)) (hu₃.trans_eq (by ring))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by unfold stableFactor; positivity) (pow_le_one₀ hb.le hb'))
      (j1_nonneg _ _)
  · have hm : 0 ≤ mixedFactor ε a b R := by
      unfold mixedFactor stableFactor unstableFactor
      have := sub_pos.mpr ha'
      positivity
    have hm' := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hm (j1_nonneg u x))
      (pow_nonneg ha.le (n-i))) (pow_le_one₀ hb.le hb' (n := i))
    apply le_trans _ hm'
    unfold mixedFactor
    apply le_of_eq
    ring

theorem solved.second_at_mark (hw : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (H : Blocks A B.symm.toContinuousLinearMap f g a b q ε)
    (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u)
    (x : E) (hr : ‖s x‖ + ‖u x‖ + 2 ≤ (1-(q+2*ε))*R)
    (hR : 0 ≤ R) (ht : a*ε*R ≤ 1/2)
    (hc₁ : 1 ≤ C) (hc₂ : unstableFactor ε a R ≤ C) (hc₃ : 1/(1-(q+2*ε)) ≤ C)
    (hz : j2 u x = 0) (hz' : j2 s x = 0) (hj : j1 s x + j1 u x ≤ 2)
    (hg : stableFactor ε b R*j1 s x ≤ γ)
    (hh : (j1 s x + j1 u x)/(1-(q+2*ε)) ≤ h)
    (hh' : mixedFactor ε a b R * j1 u x + unstableFactor ε a R * (j1 s x + j1 u x) ≤ h) :
    j2 (uAt W 0 ∘ pair s u) x ≤
    exp (2*ε*R/a) * (C*(2*ε)*(C*(2*ε) + 2/(1-a))*(γ^2 + h^2*a^n)) := by
  have hp := hw.precompose hc hs hu
  obtain ⟨h₁,h₂⟩ := endpoint_formulas hw
  have hs' : sAt W 0 ∘ pair s u = s := by rw [h₁]; rfl
  have hu' : uAt W n ∘ pair s u = u := by rw [h₂]; rfl
  apply mark_box H hp x _ ht hc₁ hc₂ hc₃ (by rw [hu',hz]) (by rw [hs',hz']) (by rwa [hs',hu'])
  · intro i hi
    exact (hw.variation hc H hs hu x hr hR ht i hi.le).trans (add_le_add hg
      (mul_le_mul_of_nonneg_right hh' (pow_nonneg H.apos.le _)))
  · rw [dataSize,hs',hu']
    linarith

#print axioms solved.second_at_mark
end Closing.Passage
