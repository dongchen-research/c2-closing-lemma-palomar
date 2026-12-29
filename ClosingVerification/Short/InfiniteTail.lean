module

public import ClosingVerification.WindowLimit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Infinite backward tail of a first failure. The only angular input used here is
`Phase.pointwise`, which uses density for the nominal rotation. -/
noncomputable section
namespace Closing.Window
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {F : Variation M J} {b θ C : ℝ} {f : Tape M J}

/-- All normalized quantities in a limiting tail vanish, including the
two endpoint shifts. The direction of rotation is measured in turns. -/
theorem tail_vanishes
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ)
    (hp : ∀ i, Prior C (0,b,θ) (f (i+1)) (f i))
    (hq : ∀ i, Projected F C 0 (f (i+2)) (f (i+1))) :
    ∀ i, vanishes (f i) := by
  have evolve (j : ℕ) :
      z (f (3+j)) = backward θ j (z (f 3)) ∧
      (jet (f (3+j))).1 = b^(2*j) • (jet (f 3)).1 ∧
      (jet (f (3+j))).2.1 = (-b)^j • (jet (f 3)).2.1 ∧
      (jet (f (3+j))).2.2 = (jet (f 3)).2.2 ∧ S (f (3+j)) = (-b)^j * S (f 3) := by
    induction j with
    | zero => simp [backward]
    | succ j ih =>
      obtain ⟨hz,hm,hu,hr,hs⟩ := ih
      obtain ⟨hz',hm',hu',hr',hs'⟩ := prior_data (hp (3+j))
      rw [← Nat.add_assoc,hz',hm',hu',hr',hs',hz,hm,hu,hr,hs]
      simp only [backward,add_nsmul,one_nsmul,sub_sub,Nat.mul_add,Nat.mul_one,
        pow_add,pow_one,smul_smul]
      exact ⟨trivial,by rw [mul_comm],by rw [mul_comm],trivial,by ring⟩
  have obs (j : ℕ) : test F.A backward (b,θ) (z (f 3)) (pack (f 3)) j = 0 := by
    obtain ⟨hz,hm,hu,hr,hs⟩ := evolve j
    have hx := zero_test hb (hp (j+2)) (hq (j+1)) (flat (hq j)).1
    rw [show j+2+1 = 3+j by omega,hz,hm,hu,hr,hs] at hx
    rw [test_eq]
    exact hx
  have hx := pointwise F.A hd backward hb h1 θ (dense_subsequence hθ) _ _ obs
  have hj : jet (f 3) = 0 :=
    congrArg (fun a : Param M J => (a.1,a.2.1,a.2.2.1)) hx
  have hs : S (f 3) = 0 := congrArg (fun a => a.2.2.2) hx
  have hj4 : jet (f 4) = 0 := by
    obtain ⟨_,hm,hl,hr,_⟩ := prior_data (hp 3)
    rw [hj] at hm hl hr
    exact Prod.ext (hm.trans (smul_zero _)) (Prod.ext (hl.trans (smul_zero _)) hr)
  have h2 := side (hq 1) (flat (hq 0)).1 hj
  have h3 := side (hq 2) (flat (hq 1)).1 hj4
  have hv : W (f 3) = -b * W (f 2) := (hp 2).2.2.2.2.2
  have hw : W (f 3) = 0 := le_antisymm (hv.le.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) h2)) h3
  rw [S,hw] at hs
  have hzero : vanishes (f 3) := ⟨hj,signal_zero hs,hw⟩
  intro i
  induction i with
  | zero => exact forward hb (hp 0) (forward hb (hp 1) (forward hb (hp 2) hzero))
  | succ i ih =>
    obtain ⟨j,u,w⟩ := ih
    obtain ⟨_,hm,hl,hr,_⟩ := prior_data (hp i)
    obtain ⟨_,_,_,_,hu,hv⟩ := hp i
    rw [j] at hm hl hr
    rw [u] at hu
    rw [w] at hv
    exact ⟨Prod.ext (hm.trans (smul_zero _)) (Prod.ext (hl.trans (smul_zero _)) hr),
      hu.trans (mul_zero _),hv.trans (mul_zero _)⟩

#print axioms tail_vanishes
end Closing.Window
