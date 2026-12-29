module

public import ClosingVerification.PassageDifferential

@[expose] public section
/-! Local estimates for the position, derivative and Hessian of a
C² family of boundary-value solutions. -/
namespace Closing.Passage
noncomputable section
open ContinuousLinearMap
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def pair (f : E → F) (g : E → G) : E → F × G := fun y => (f y,g y)

theorem pair_bounds {f : E → F} {g : E → G}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖pair f g x‖ ≤ ‖f x‖ + ‖g x‖ ∧
    j1 (pair f g) x ≤ j1 f x + j1 g x ∧
    j2 (pair f g) x ≤ j2 f x + j2 g x := by
  let L : F →L[ℝ] F × G := inl ℝ F G
  let R : G →L[ℝ] F × G := inr ℝ F G
  have hL : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ (by norm_num) (fun y => ?_)
    change ‖(y,(0:G))‖ ≤ _
    simp [Prod.norm_def]
  have hR : ‖R‖ ≤ 1 := by
    refine opNorm_le_bound _ (by norm_num) (fun y => ?_)
    change ‖((0:F),y)‖ ≤ _
    simp [Prod.norm_def]
  have he : pair f g = (L ∘ f) + (R ∘ g) := by
    funext y
    change (f y,g y) = (f y,0) + (0,g y)
    simp
  refine ⟨?_,?_,?_⟩
  · rw [pair,Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · rw [he]
    apply (j1_add (L.contDiff.comp hf) (R.contDiff.comp hg) x).trans
    exact add_le_add ((j1_left L hf x).trans (mul_le_of_le_one_left (j1_nonneg _ _) hL))
      ((j1_left R hg x).trans (mul_le_of_le_one_left (j1_nonneg _ _) hR))
  · rw [he]
    apply (j2_add (L.contDiff.comp hf) (R.contDiff.comp hg) x).trans
    exact add_le_add ((j2_left L hf x).trans (mul_le_of_le_one_left (j2_nonneg _ _) hL))
      ((j2_left R hg x).trans (mul_le_of_le_one_left (j2_nonneg _ _) hR))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Remainder (f : F → G) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  small : ∀ x, ‖f x‖ ≤ ε * ‖x‖
  first : ∀ x, j1 f x ≤ ε
  second : ∀ x, j2 f x ≤ ε

theorem remainder_bounds {f : E → F} {g : E → G} {u : F × G → H} {ε : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hu : Remainder u ε) (he : 0 ≤ ε) (x : E) :
    ‖(u ∘ pair f g) x‖ ≤ ε * (‖f x‖ + ‖g x‖) ∧
    j1 (u ∘ pair f g) x ≤ ε * (j1 f x + j1 g x) ∧
    j2 (u ∘ pair f g) x ≤ ε * (j2 f x + j2 g x) + ε * (j1 f x+j1 g x)^2 := by
  have hp : ContDiff ℝ 2 (pair f g) := hf.prodMk hg
  obtain ⟨a,b,c⟩ := pair_bounds hf hg x
  exact ⟨(hu.small _).trans (mul_le_mul_of_nonneg_left a he),
    (j1_comp hu.smooth hp x).trans (mul_le_mul (hu.first _) b (j1_nonneg _ _) he),
    (j2_comp hu.smooth hp x).trans (add_le_add (mul_le_mul (hu.first _) c (j2_nonneg _ _) he)
      (mul_le_mul (hu.second _) (pow_le_pow_left₀ (j1_nonneg _ _) b 2) (by positivity) he))⟩

variable {a ε : ℝ} {s : E → F} {v : E → G} {w : E → G}
    {f : F × G → F} {g : F × G → G}
    {A : F →L[ℝ] F} {B : G →L[ℝ] G}

theorem stable_bounds (ha : ‖A‖ ≤ a) (hf : Remainder f ε) (he : 0 ≤ ε)
    (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (x : E) :
    let y := (A ∘ s) + (f ∘ pair s v)
    ‖y x‖ ≤ a*‖s x‖ + ε*(‖s x‖ + ‖v x‖) ∧
    j1 y x ≤ a*j1 s x + ε*(j1 s x + j1 v x) ∧
    j2 y x ≤ a*j2 s x + (ε*(j2 s x + j2 v x) + ε*(j1 s x + j1 v x)^2) := by
  obtain ⟨h0,h1,h2⟩ := remainder_bounds hs hv hf he x
  have hp : ContDiff ℝ 2 (f ∘ pair s v) := hf.smooth.comp (hs.prodMk hv)
  exact ⟨(norm_add_le _ _).trans (add_le_add ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) h0),
    (j1_add (A.contDiff.comp hs) hp x).trans (add_le_add ((j1_left A hs x).trans
      (mul_le_mul_of_nonneg_right ha (j1_nonneg _ _))) h1),
    (j2_add (A.contDiff.comp hs) hp x).trans (add_le_add ((j2_left A hs x).trans
      (mul_le_mul_of_nonneg_right ha (j2_nonneg _ _))) h2)⟩

private theorem distribute {r x y m z : ℝ} (hr : 0 ≤ r) (ha : r ≤ a)
    (ha' : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m ≤ x+y) (hz : z ≤ r*m) :
    z ≤ a*x + y := by
  have h := mul_le_mul_of_nonneg_left hm hr
  linarith [mul_le_mul_of_nonneg_right ha hx,mul_le_of_le_one_left hy (ha.trans ha')]

theorem unstable_bounds (ha : ‖B‖ ≤ a) (ha' : a ≤ 1) (hg : Remainder g ε)
    (he : 0 ≤ ε) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    let y := B ∘ (w - g ∘ pair s v)
    ‖y x‖ ≤ a*‖w x‖ + ε*(‖s x‖ + ‖v x‖) ∧
    j1 y x ≤ a*j1 w x + ε*(j1 s x + j1 v x) ∧
    j2 y x ≤ a*j2 w x + (ε*(j2 s x + j2 v x) + ε*(j1 s x + j1 v x)^2) := by
  obtain ⟨h0,h1,h2⟩ := remainder_bounds hs hv hg he x
  have hp : ContDiff ℝ 2 (g ∘ pair s v) := hg.smooth.comp (hs.prodMk hv)
  have hp' : ContDiff ℝ 2 (w - g ∘ pair s v) := hw.sub hp
  exact ⟨(distribute (norm_nonneg B) ha ha' (norm_nonneg (w x)) (norm_nonneg _) (norm_sub_le _ _) (B.le_opNorm _)).trans
      (add_le_add le_rfl h0),
    (distribute (norm_nonneg B) ha ha' (j1_nonneg w x) (j1_nonneg _ _) (j1_sub hw hp x) (j1_left B hp' x)).trans
      (add_le_add le_rfl h1),
    (distribute (norm_nonneg B) ha ha' (j2_nonneg w x) (j2_nonneg _ _) (j2_sub hw hp x) (j2_left B hp' x)).trans
      (add_le_add le_rfl h2)⟩

#print axioms stable_bounds
#print axioms unstable_bounds
end
end Closing.Passage

