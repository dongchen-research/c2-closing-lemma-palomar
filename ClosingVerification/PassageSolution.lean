module

public import ClosingVerification.PassageEstimates
public import ClosingVerification.SaddlePassage

@[expose] public section
/-! Combine the actual implicit boundary solve with the operator-norm
estimates of Section 4. The conclusions apply at all parameter values,
for any length including n = 0. -/
namespace Closing.Passage
open Saddle ContinuousLinearMap
open scoped NNReal
noncomputable section

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ}
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}

def cut (n i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩

def sAt (W : S × U → Path n S U) (i : ℕ) := fun z => (W z (cut n i)).1
def uAt (W : S × U → Path n S U) (i : ℕ) := fun z => (W z (cut n i)).2

def solved (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) (f : S × U → S) (g : S × U → U)
    (W : S × U → Path n S U) : Prop :=
  ∀ z w, W z = w ↔ (w 0).1 = z.1 ∧ (w (Fin.last n)).2 = z.2 ∧
    ∀ i : Fin n, w i.succ = step A B f g (w i.castSucc)

theorem endpoint_formulas {W : S × U → Path n S U} (h : solved A B f g W) :
    sAt W 0 = ⇑(fst ℝ S U) ∧ uAt W n = ⇑(snd ℝ S U) := by
  have h0 : cut n 0 = 0 := Fin.ext (by simp [cut])
  have hn : cut n n = Fin.last n := Fin.ext (by simp [cut])
  constructor
  · funext z
    rw [sAt,h0]
    exact ((h z _).mp rfl).1
  · funext z
    rw [uAt,hn]
    exact ((h z _).mp rfl).2.1

theorem path_eq {W : S × U → Path n S U} (h : solved A B f g W)
    (i : ℕ) (hi : i < n) :
    sAt W (i+1) = (A ∘ sAt W i) + (f ∘ pair (sAt W i) (uAt W i)) ∧
      uAt W i = (B.symm : U →L[ℝ] U) ∘
        (uAt W (i+1) - g ∘ pair (sAt W i) (uAt W i)) := by
  have h0 : cut n i = (⟨i,hi⟩ : Fin n).castSucc := Fin.ext (by simp [cut,hi.le])
  have h1 : cut n (i+1) = (⟨i,hi⟩ : Fin n).succ := Fin.ext (by simp [cut,hi])
  constructor
  · funext z
    simp only [sAt,uAt,pair,Function.comp_apply,Pi.add_apply,h0,h1,Prod.mk.eta]
    exact congrArg Prod.fst (((h z _).mp rfl).2.2 ⟨i,hi⟩)
  · funext z
    simp only [sAt,uAt,pair,Function.comp_apply,Pi.sub_apply,h0,h1,Prod.mk.eta]
    rw [((h z _).mp rfl).2.2 ⟨i,hi⟩]
    simp [step]

theorem derived_bounds {W : S × U → Path n S U} {a ε : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ a)
    (he : 0 ≤ ε) (hlt : a+2*ε < 1) (hf : Remainder f ε) (hg : Remainder g ε)
    (hW : ContDiff ℝ 2 W) (hw : solved A B f g W) (z : S × U) :
    let q := 1-(a+2*ε)
    (mass n (fun i => ‖sAt W i z‖ + ‖uAt W i z‖) ≤ (‖z.1‖ + ‖z.2‖) / q) ∧
    (mass n (fun i => j1 (sAt W i) z + j1 (uAt W i) z) ≤ 2 / q) ∧
    (mass n (fun i => j2 (sAt W i) z + j2 (uAt W i) z) ≤ 2*ε*(2/q)^2 / q) := by
  intro q
  have hq : 0 < q := sub_pos.mpr hlt
  have hs (i) (_ : i ≤ n) : ContDiff ℝ 2 (sAt W i) := (contDiff_pi.mp hW (cut n i)).fst
  have hu (i) (_ : i ≤ n) : ContDiff ℝ 2 (uAt W i) := (contDiff_pi.mp hW (cut n i)).snd
  obtain ⟨h0,h1,h2⟩ := estimates ha hb he hlt hf hg hs hu (path_eq hw) z
  obtain ⟨hE,hF⟩ := endpoint_formulas hw
  rw [hE,hF] at h0 h1 h2
  have hfst : ‖fst ℝ S U‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro p
    rw [one_mul]
    exact le_max_left _ _
  have hsnd : ‖snd ℝ S U‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro p
    rw [one_mul]
    exact le_max_right _ _
  have hsum : (‖fst ℝ S U‖ + ‖snd ℝ S U‖) / q ≤ 2 / q :=
    div_le_div_of_nonneg_right (by linarith) hq.le
  rw [j1_linear,j1_linear] at h1
  rw [j2_linear,j2_linear,zero_add,zero_add,j1_linear,j1_linear] at h2
  refine ⟨h0,h1.trans hsum,h2.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)) hq.le

theorem solution [CompleteSpace S] [CompleteSpace U] (n : ℕ) {a ε : ℝ≥0}
    (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ a)
    (hlt : (a:ℝ)+2*ε < 1) (hf : Remainder f ε) (hg : Remainder g ε) :
    ∃ W : S × U → Path n S U, ContDiff ℝ 2 W ∧ solved A B f g W ∧
      ∀ z : S × U, let q := 1-((a:ℝ)+2*ε)
        (mass n (fun i => ‖sAt W i z‖ + ‖uAt W i z‖) ≤ (‖z.1‖ + ‖z.2‖) / q) ∧
        (mass n (fun i => j1 (sAt W i) z + j1 (uAt W i) z) ≤ 2 / q) ∧
        (mass n (fun i => j2 (sAt W i) z + j2 (uAt W i) z) ≤ 2*ε*(2/q)^2 / q) := by
  have hk : a+ε < 1 := by
    change (a:ℝ)+ε < 1
    linarith [ε.coe_nonneg]
  obtain ⟨W,hW,hw,_⟩ := Saddle.passage n ha hb hk hf.smooth hg.smooth hf.first hg.first
  exact ⟨W,hW,hw,derived_bounds ha hb ε.coe_nonneg hlt hf hg hW hw⟩

#print axioms derived_bounds
#print axioms solution
end
end Closing.Passage

