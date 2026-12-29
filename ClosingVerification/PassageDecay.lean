module

public import ClosingVerification.PassageRates

@[expose] public section
/-! Joint sharp rates and mixed derivatives for the actual saddle
boundary paths, with constants independent of passage length. -/
namespace Closing.Passage
open Real Finset
noncomputable section

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a b q R : ℝ} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U →L[ℝ] U}
    {s : ℕ → E → S} {u : ℕ → E → U} {n : ℕ}

structure Blocks (A : S →L[ℝ] S) (B : U →L[ℝ] U) (f : S × U → S) (g : S × U → U)
    (a b q ε : ℝ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  stable : ‖A‖ ≤ b
  unstable : ‖B‖ ≤ a
  aq : a ≤ q
  bq : b ≤ q
  small : 0 ≤ ε
  gap : q + 2*ε < 1
  sf : Remainder f ε
  ug : Remainder g ε
  planeS : Plane f ε
  planeU : Plane (fun p : U × S => g (p.2,p.1)) ε

structure Family (A : S →L[ℝ] S) (B : U →L[ℝ] U) (f : S × U → S) (g : S × U → U)
    (n : ℕ) (s : ℕ → E → S) (u : ℕ → E → U) : Prop where
  cs : ∀ i ≤ n, ContDiff ℝ 2 (s i)
  cu : ∀ i ≤ n, ContDiff ℝ 2 (u i)
  step : ∀ i < n, s (i+1) = (A ∘ s i) + (f ∘ pair (s i) (u i)) ∧
      u i = B ∘ (u (i+1) - g ∘ pair (s i) (u i))

def dataSize (n : ℕ) (s : ℕ → E → S) (u : ℕ → E → U) (x : E) :=
  ‖s 0 x‖ + ‖u n x‖ + (j1 (s 0) x + j1 (u n) x)

def pathSize (s : ℕ → E → S) (u : ℕ → E → U) (x : E) (j : ℕ) :=
  ‖s j x‖ + ‖u j x‖ + (j1 (s j) x + j1 (u j) x)

def stableFactor (ε a R : ℝ) := exp (ε*R/a) * R
def unstableFactor (ε a R : ℝ) := exp (2*a*ε*R) * R

variable (H : Blocks A B f g a b q ε) (W : Family A B f g n s u)
include H W

theorem mass_bound (x : E) (hr : dataSize n s u x ≤ (1-(q+2*ε))*R) :
    mass n (pathSize s u x) ≤ R := by
  obtain ⟨hs,hu,_⟩ := estimates (H.stable.trans H.bq) (H.unstable.trans H.aq)
    H.small H.gap H.sf H.ug W.cs W.cu W.step x
  unfold pathSize mass
  rw [sum_add_distrib]
  refine (add_le_add hs hu).trans ?_
  rw [← add_div,div_le_iff₀ (sub_pos.mpr H.gap),mul_comm R]
  exact hr

theorem decay (x : E) (hr : dataSize n s u x ≤ (1-(q+2*ε))*R)
    (ht : a*ε*R ≤ 1/2) (i : ℕ) (hi : i ≤ n) :
    ‖s i x‖ + j1 (s i) x ≤ stableFactor ε b R * b^i ∧
    ‖u i x‖ + j1 (u i) x ≤ unstableFactor ε a R * a^(n-i) := by
  have hm := mass_bound H W x hr
  have hs : mass n (fun j => ‖(s j x,u j x)‖ + j1 (u j) x) ≤ R := by
    refine le_trans (sum_le_sum (s := range (n+1)) ?_) hm
    intro j _
    unfold pathSize
    rw [Prod.norm_def]
    exact add_le_add (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) (le_add_of_nonneg_left (j1_nonneg _ _))
  have hu : mass n (fun j => ‖(u j x,s j x)‖ + j1 (s j) x) ≤ R := by
    refine le_trans (sum_le_sum (s := range (n+1)) ?_) hm
    intro j _
    unfold pathSize
    rw [Prod.norm_def]
    exact add_le_add (max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_right (j1_nonneg _ _))
  have hp (j) (_ : j ≤ n) : 0 ≤ pathSize s u x j :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _))
  have h0 := (point_mass hp (by omega : 0 ≤ n)).trans hm
  have hn := (point_mass hp le_rfl).trans hm
  unfold pathSize at h0 hn
  have ha := H.apos
  have hb := H.bpos
  constructor
  · refine (H.planeS.cross H.bpos H.stable H.small W.cs W.cu
      (fun j hj => (W.step j hj).1) x hs hi).trans ?_
    unfold stableFactor
    rw [mul_assoc,mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (u 0 x),j1_nonneg (u 0) x]) (by positivity)) (by positivity)
  · refine (H.planeU.backward H.apos H.unstable H.small W.cs W.cu
      (fun j hj => (W.step j hj).2) x hu ht hi).trans ?_
    unfold unstableFactor
    rw [mul_assoc _ R (a^(n-i)),mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (s n x),j1_nonneg (s n) x]) (by positivity)) (by positivity)

/-- Vary just the exit. The stable initial derivative vanishes. -/
theorem mixed_boundary (x : E) (hr : dataSize n s u x ≤ (1-(q+2*ε))*R)
    (hR : 0 ≤ R) (ht : a*ε*R ≤ 1/2) (hzero : j1 (s 0) x = 0) (i : ℕ) (hi : i ≤ n) :
    j1 (s i) x ≤ exp (ε*R/b) *
      (ε * (stableFactor ε b R * unstableFactor ε a R) / b *
        b^i * (a^(n-i) * (a/(1-a)))) := by
  have he := H.small
  have ha := H.apos
  have hb := H.bpos
  have hsf : 0 ≤ stableFactor ε b R := by unfold stableFactor; positivity
  have huf : 0 ≤ unstableFactor ε a R := by unfold unstableFactor; positivity
  have hA : a < 1 := by linarith [H.gap,H.aq]
  let X := fun j => ‖(s j x,u j x)‖
  have hm : mass n X ≤ R := by
    refine le_trans (sum_le_sum (s := range (n+1)) ?_) (mass_bound H W x hr)
    intro j _
    unfold X pathSize
    rw [Prod.norm_def]
    exact le_trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
      (le_add_of_nonneg_right (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)))
  refine (mixed (v := fun j => j1 (s j) x) (x := X) ha hA hb he (by positivity)
    (fun _ _ => norm_nonneg _) (fun _ _ => j1_nonneg _ _) hzero hm ?_ hi).2
  intro j hj
  obtain ⟨hs,hu⟩ := decay H W x hr ht j hj.le
  have hp := mul_le_mul (show ‖s j x‖ ≤ stableFactor ε b R * b^j by
    linarith [j1_nonneg (s j) x]) (show j1 (u j) x ≤ unstableFactor ε a R * a^(n-j) by
      linarith [norm_nonneg (u j x)]) (j1_nonneg _ _) (by positivity)
  have cs := W.cs j hj.le
  have cu := W.cu j hj.le
  have cp : ContDiff ℝ 2 (f ∘ pair (s j) (u j)) := H.sf.smooth.comp (cs.prodMk cu)
  rw [(W.step j hj).1]
  refine (j1_add (A.contDiff.comp cs) cp x).trans ?_
  have h₁ := (j1_left A cs x).trans (mul_le_mul_of_nonneg_right H.stable (j1_nonneg _ _))
  have h₂ := H.planeS.boundary he cs cu x
  unfold X
  linarith [mul_le_mul_of_nonneg_left hp he]

#print axioms mass_bound
#print axioms decay
#print axioms mixed_boundary
end
end Closing.Passage

