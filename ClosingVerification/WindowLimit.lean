module

public import ClosingVerification.Window

@[expose] public section
/-! The index i runs backwards from the first failure. Index 3 is the
last of the L tests. One extra projection is needed at index 2. -/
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

def Bad (F : Variation M J) (L : ℕ) (C : ℝ) (p : Rates) (f : Tape M J) : Prop :=
  1 ≤ mass (f 0) ∧
  (∀ i < L+2, Prior C p (f (i+1)) (f i)) ∧
  (∀ i ≤ L, Projected F C p.1 (f (i+2)) (f (i+1)))

theorem flat (h : Projected F C 0 x y) : T x = 0 ∧ err x = 0 := by
  obtain ⟨ht,he,_,hp,_⟩ := h
  rw [zero_mul] at hp
  have hH := (mul_eq_zero.mp hp.symm).resolve_right second_pos.ne'
  rw [hH,zero_add,mul_zero] at ht
  have hT := pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0) |>.mp
    (le_antisymm ht (by positivity))
  have h0 := norm_eq_zero.mp hT
  simp [h0] at he
  exact ⟨h0,he⟩

def pack (x : Record M J) : Param M J :=
  ((jet x).1,(jet x).2.1,(jet x).2.2,S x)

theorem prior_data (h : Prior C (0,b,θ) x y) :
    z x = z y - (θ : Direction) ∧
    (jet x).1 = b^2 • (jet y).1 ∧
    (jet x).2.1 = -b • (jet y).2.1 ∧
    (jet x).2.2 = (jet y).2.2 ∧ S x = -b * S y := by
  obtain ⟨hz,hm,hj,hr,hu,hv⟩ := h
  change |(jet x).2.2 - (jet y).2.2| ≤ C * 0 at hr
  simp only [mul_zero,abs_nonpos_iff,sub_eq_zero] at hr
  refine ⟨hz,hm,hj,hr,?_⟩
  unfold S signal
  rw [hu,hv]
  dsimp only
  ring

theorem zero_test (hb : 0 < b) (hp : Prior C (0,b,θ) x y)
    (h : Projected F C 0 x y) (hy : T y = 0) :
    F.A.constant (z x) (jet x).1 + F.A.linear (z x) (jet x).2.1 +
    (jet x).2.2 * F.A.radial (z x) + b⁻¹ * S x = 0 := by
  have hw := h.2.2.1
  rw [diff,disp,hy,(flat h).2,sub_zero,map_sub,row_disp,F.weight] at hw
  rw [(prior_data hp).2.2.2.2, ← mul_assoc, mul_neg,inv_mul_cancel₀ hb.ne']
  unfold S
  linarith

theorem backwards (h : Bad F L C (0,b,θ) f) (j : ℕ) (hj : j < L) :
    z (f (3+j)) = backward θ j (z (f 3)) ∧
    (jet (f (3+j))).1 = b^(2*j) • (jet (f 3)).1 ∧
    (jet (f (3+j))).2.1 = (-b)^j • (jet (f 3)).2.1 ∧
    (jet (f (3+j))).2.2 = (jet (f 3)).2.2 ∧ S (f (3+j)) = (-b)^j * S (f 3) := by
  induction j with
  | zero => simp [backward]
  | succ j ih =>
    obtain ⟨hz,hm,hu,hr,hs⟩ := ih (by omega)
    obtain ⟨hz',hm',hu',hr',hs'⟩ := prior_data (h.2.1 (3+j) (by omega))
    rw [← Nat.add_assoc,hz',hm',hu',hr',hs',hz,hm,hu,hr,hs]
    simp only [backward,add_nsmul,one_nsmul,sub_sub,Nat.mul_add,Nat.mul_one,
      pow_add,pow_one,smul_smul]
    exact ⟨trivial,by rw [mul_comm],by rw [mul_comm],trivial,by ring⟩

theorem tests (hb : 0 < b) (h : Bad F L C (0,b,θ) f) (j : ℕ) (hj : j < L) :
    test F.A backward (b,θ) (z (f 3)) (pack (f 3)) j = 0 := by
  obtain ⟨hz,hm,hu,hr,hs⟩ := backwards h j hj
  have hy := (flat (h.2.2 j hj.le)).1
  have hx := h.2.2 (j+1) hj
  have hp := h.2.1 (j+2) (by omega)
  rw [show j+1+2 = 3+j by omega,show j+1+1 = j+2 by omega] at hx
  rw [show j+2+1 = 3+j by omega] at hp
  have hh := zero_test hb hp hx hy
  rw [hz,hm,hu,hr,hs] at hh
  rw [test_eq]
  exact hh

def Faithful (F : Variation M J) (L : ℕ) (b θ : ℝ) : Prop :=
  ∀ a x, (∀ j < L, test F.A backward (b,θ) a x j = 0) → x = 0

theorem faithful [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ) :
    ∃ L, 193 ≤ L ∧ Faithful F L b θ := by
  obtain ⟨L,hL,c,hc0,hc⟩ := lemma_7_1 F.A hd hb h1 hθ
  refine ⟨L,hL,fun a x hx => ?_⟩
  have hmax : maxTest F.A backward (b,θ) a x L hL ≤ 0 := by
    apply Finset.sup'_le
    intro j hj
    rw [hx j (Finset.mem_range.mp hj),abs_zero]
  have h := hc.self_of_nhds a x
  unfold sumNorm at h
  have h0 : c * maxTest F.A backward (b,θ) a x L hL ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hmax
  have q := h.trans h0
  have n₁ := norm_nonneg x.1
  have n₂ := norm_nonneg x.2.1
  have n₃ := abs_nonneg x.2.2.1
  have n₄ := abs_nonneg x.2.2.2
  exact Prod.ext (norm_eq_zero.mp (by change ‖x.1‖ = 0; linarith)) (Prod.ext
    (norm_eq_zero.mp (by change ‖x.2.1‖ = 0; linarith)) (Prod.ext
    (abs_eq_zero.mp (by change |x.2.2.1| = 0; linarith))
    (abs_eq_zero.mp (by change |x.2.2.2| = 0; linarith))))

theorem side (h : Projected F C 0 x y) (h0 : T y = 0) (hx : jet x = 0) :
    0 ≤ W y := by
  have hp := h.2.2.2.2
  rw [diff,disp,h0,hx,F.zero,(flat h).2,sub_zero,sub_zero,second_disp] at hp
  linarith

def vanishes (x : Record M J) := jet x = 0 ∧ U x = 0 ∧ W x = 0

theorem forward (hb : 0 < b) (hp : Prior C (0,b,θ) x y)
    (hx : vanishes x) : vanishes y := by
  obtain ⟨hj,hu,hv⟩ := hx
  obtain ⟨_,ha,hj',hr,_⟩ := prior_data hp
  obtain ⟨_,_,_,_,hU,hW⟩ := hp
  rw [hj] at ha hj' hr
  rw [hu] at hU
  rw [hv] at hW
  refine ⟨Prod.ext ?_ (Prod.ext ?_ hr.symm),?_,?_⟩
  · exact (smul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ hb.ne')
  · exact (smul_eq_zero.mp hj'.symm).resolve_left (neg_ne_zero.mpr hb.ne')
  · exact (mul_eq_zero.mp hU.symm).resolve_left (neg_ne_zero.mpr hb.ne')
  · exact (mul_eq_zero.mp hW.symm).resolve_left (neg_ne_zero.mpr hb.ne')

theorem no_limit (hb : 0 < b) (hL : 193 ≤ L) (hf : Faithful F L b θ) :
    ¬ Bad F L C (0,b,θ) f := by
  intro h
  have hx := hf _ _ (tests hb h)
  have hj : jet (f 3) = 0 :=
    congrArg (fun a : Param M J => (a.1,a.2.1,a.2.2.1)) hx
  have hs : S (f 3) = 0 := congrArg (fun a => a.2.2.2) hx
  have hj4 : jet (f 4) = 0 := by
    obtain ⟨_,hm,hl,hr,_⟩ := prior_data (h.2.1 3 (by omega))
    rw [hj] at hm hl hr
    exact Prod.ext (hm.trans (smul_zero _)) (Prod.ext (hl.trans (smul_zero _)) hr)
  have h2 := side (h.2.2 1 (by omega)) (flat (h.2.2 0 (by omega))).1 hj
  have h3 := side (h.2.2 2 (by omega)) (flat (h.2.2 1 (by omega))).1 hj4
  have hv : W (f 3) = -b * W (f 2) := (h.2.1 2 (by omega)).2.2.2.2.2
  have hw : W (f 3) = 0 := le_antisymm (hv.le.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) h2)) h3
  rw [S,hw] at hs
  have hzero : vanishes (f 3) := ⟨hj,signal_zero hs,hw⟩
  have hz := forward hb (h.2.1 0 (by omega)) (forward hb (h.2.1 1 (by omega))
    (forward hb (h.2.1 2 (by omega)) hzero))
  have hfail := h.1
  simp [mass,hz.1,hz.2.1,hz.2.2] at hfail
  linarith

#print axioms no_limit
end Closing.Window
