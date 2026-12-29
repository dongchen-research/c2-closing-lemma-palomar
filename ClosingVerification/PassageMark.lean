module

public import ClosingVerification.PassageSecond

@[expose] public section
/-! The initial unstable Hessian on a two-scale mark box. -/
namespace Closing.Passage
open Real Finset
noncomputable section

private theorem absorb {v a ε X y z r t C : ℝ}
    (ha : 0 < a) (hl : a ≤ 1) (he : 0 ≤ ε) (hx : 0 ≤ X)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v) (ht : a*ε*X ≤ 1/2)
    (hc : 1 ≤ C) (hr : 0 ≤ r)
    (hs : v ≤ a * (y + (ε * X * v + ε * (C*r) * z + ε * t^2))) :
    v ≤ (a + 2*ε*X)*y + C*(2*ε)*(r*z + t^2) := by
  have hn : 0 ≤ C := by linarith
  have h := implicit_step (by positivity) ht hv
    (a := a) (w := y + (ε * (C*r) * z + ε * t^2)) (by linarith)
  rw [mul_add] at h
  have h1 : a + 2*a*(a*ε*X) ≤ a + 2*ε*X := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le hl (n:=2))
      (show 0 ≤ ε*X by positivity)]
  have h2 : a + 2*a*(a*ε*X) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left ht ha.le]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hy) ?_)
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ ε*t^2 by positivity)]

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a b q R γ h C : ℝ} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U →L[ℝ] U}
    {s : ℕ → E → S} {u : ℕ → E → U} {n : ℕ}

variable (H : Blocks A B f g a b q ε) (W : Family A B f g n s u)
include H W

theorem mark_step (x : E) (i : ℕ) (hi : i < n) (hc : 1 ≤ C)
    (hub : ‖u i x‖ ≤ C*a^(n-i))
    (ht : a*ε*‖(u i x,s i x)‖ ≤ 1/2)
    (hj : j1 (s i) x + j1 (u i) x ≤ γ + h*a^(n-i)) :
    j2 (u i) x ≤ (a + 2*ε*‖(u i x,s i x)‖)*j2 (u (i+1)) x +
      C*(2*ε)*(a^(n-i)*j2 (s i) x + (γ + h*a^(n-i))^2) := by
  have ha := H.apos
  have he := H.small
  have hu := W.cu (i+1) hi
  have hg : ContDiff ℝ 2 (g ∘ pair (s i) (u i)) :=
    H.ug.smooth.comp ((W.cs i hi.le).prodMk (W.cu i hi.le))
  have hu2 := j2_left B (hu.sub hg) x
  change j2 (B ∘ (u (i+1) - g ∘ pair (s i) (u i))) x ≤ _ at hu2
  rw [← (W.step i hi).2] at hu2
  apply absorb ha (by linarith [H.gap,H.aq]) he (norm_nonneg _) (j2_nonneg _ _)
    (j2_nonneg _ _) (j2_nonneg _ _) ht hc (by positivity)
  refine hu2.trans (mul_le_mul H.unstable ((j2_sub hu hg x).trans
    (add_le_add le_rfl ?_)) (j2_nonneg _ _) ha.le)
  have hp := H.planeU.second_boundary he (W.cu i hi.le) (W.cs i hi.le) x
  refine hp.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub he) (j2_nonneg _ _))) ?_)
  rw [add_comm (j1 (u i) x)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)) hj _) he

/-- On affine boundary data. C absorbs the inverse spectral gap and the
constant for the unstable part of the orbit. -/
theorem mark_box (x : E)
    (hr : dataSize n s u x ≤ (1-(q+2*ε))*R) (ht : a*ε*R ≤ 1/2)
    (hc : 1 ≤ C) (hc' : unstableFactor ε a R ≤ C)
    (hC : 1 / (1-(q+2*ε)) ≤ C)
    (hz : j2 (u n) x = 0) (hz' : j2 (s 0) x = 0)
    (hh : (j1 (s 0) x + j1 (u n) x)/(1-(q+2*ε)) ≤ h)
    (hj : ∀ i < n, j1 (s i) x + j1 (u i) x ≤ γ + h*a^(n-i)) :
    j2 (u 0) x ≤ exp (2*ε*R/a) * (C*(2*ε)*(C*(2*ε) + 2/(1-a))*(γ^2 + h^2*a^n)) := by
  have ha := H.apos
  have he := H.small
  have hq : 0 < 1-(q+2*ε) := sub_pos.mpr H.gap
  let X := fun j => ‖(u j x,s j x)‖
  have hp (j : ℕ) (_ : j ≤ n) : 0 ≤ X j := norm_nonneg _
  have hx : mass n X ≤ R := by
    refine le_trans (sum_le_sum (s := range (n+1)) ?_) (mass_bound H W x hr)
    intro j _
    unfold X pathSize
    rw [Prod.norm_def]
    exact le_trans (max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_right
      (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)))
  refine mark_hessian (x := X) (u := fun i => j2 (u i) x) (s := fun i => j2 (s i) x)
    ha (by linarith [H.gap,H.aq]) (by positivity) (by linarith)
    (fun j _ => norm_nonneg _) (fun j _ => j2_nonneg _ _) (fun j _ => j2_nonneg _ _)
    hz ((sub_mass hp (by omega : n ≤ n+1)).trans hx) ?_ ?_
  · have h2 := (estimates (H.stable.trans H.bq) (H.unstable.trans H.aq)
      he H.gap H.sf H.ug W.cs W.cu W.step x).2.2
    refine le_trans (sum_le_sum (s := range (n+1)) ?_) (h2.trans ?_)
    · exact fun i _ => le_add_of_nonneg_right (j2_nonneg _ _)
    rw [hz,hz',zero_add,zero_add,div_eq_mul_inv,mul_comm _ (1-(q+2*ε))⁻¹]
    rw [one_div] at hC
    rw [mul_assoc C]
    exact mul_le_mul hC (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)) hq.le) hh _) (by positivity))
      (by positivity) (by linarith)
  · intro i hi
    apply mark_step H W x i hi hc _ _ (hj i hi)
    · exact (le_add_of_nonneg_right (j1_nonneg _ _)).trans
        ((decay H W x hr ht i hi.le).2.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
    · exact (mul_le_mul_of_nonneg_left ((point_mass hp hi.le).trans hx) (by positivity)).trans ht

#print axioms mark_step
#print axioms mark_box
end
end Closing.Passage
