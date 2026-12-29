module

public import ClosingVerification.PassagePlanes

@[expose] public section
/-! Derive the exact inverse rate directly from the implicit unstable
step. This does not require derivative bounds for iterates of an
inverse map on a shrinking domain. -/
namespace Closing.Passage
open Finset Real
noncomputable section

theorem implicit_step {a b v w : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hv : 0 ≤ v) (h : v ≤ a*w + b*v) :
    v ≤ (a + 2*a*b)*w := by
  have h₁ := mul_le_mul_of_nonneg_left h hb
  have h₂ := mul_le_mul_of_nonneg_right hb' (mul_nonneg hb hv)
  linarith

theorem implicit_backward {n i : ℕ} {a ε R : ℝ} {x v : Seq}
    (ha : 0 < a) (he : 0 ≤ ε) (hx : ∀ j ≤ n, 0 ≤ x j)
    (hv : ∀ j ≤ n, 0 ≤ v j) (hr : mass n x ≤ R) (ht : a*ε*R ≤ 1/2)
    (hs : ∀ j < n, v j ≤ a*v (j+1) + a*ε*x j*v j)
    (hi : i ≤ n) : v i ≤ exp (2*a*ε*R) * (a^(n-i)*v n) := by
  let y := fun j => if j < n then x (n-1-j) else 0
  have hy (j) (_ : j ≤ n) : 0 ≤ y j := by
    unfold y
    split
    · exact hx _ (by omega)
    · exact le_rfl
  have hm : mass n y ≤ R := by
    rw [mass,sum_range_succ,show y n = 0 by simp [y],add_zero]
    have hh : ∑ j ∈ range n, y j = ∑ j ∈ range n, x j := by
      rw [← sum_range_reflect x n]
      exact sum_congr rfl fun j hj => by simp [y,mem_range.mp hj]
    rw [hh]
    exact (sub_mass hx (by omega : n ≤ n+1)).trans hr
  have hstep (j) (hj : j < n) :
      rev n v (j+1) ≤ (a + 2*a^2*ε*y j) * rev n v j := by
    let k := n-1-j
    have hk : k < n := by unfold k; omega
    have hm' := (point_mass hx hk.le).trans hr
    have hp : 0 ≤ a*ε*x k := mul_nonneg (by positivity) (hx _ hk.le)
    have hp' := (mul_le_mul_of_nonneg_left hm' (show 0 ≤ a*ε by positivity)).trans ht
    have hh := implicit_step hp hp' (hv k hk.le) (hs k hk)
    rw [rev,rev,show n-(j+1)=k by unfold k; omega,show n-j=k+1 by unfold k; omega,
      show y j = x k by simp [y,hj,k]]
    linarith
  have hh := cross ha (by positivity : 0 ≤ 2*a^2*ε) hy
    (fun j _ => hv (n-j) (by omega)) hstep hm (Nat.sub_le n i)
  rw [show 2*a^2*ε*R/a = 2*a*ε*R by field_simp] at hh
  simpa [rev,Nat.sub_sub_self hi] using hh

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem Plane.backward {s : ℕ → E → S} {u : ℕ → E → U} {B : U →L[ℝ] U}
    {n i : ℕ} {a ε R : ℝ} {g : U × S → U}
    (h : Plane g ε) (ha : 0 < a) (hB : ‖B‖ ≤ a) (he : 0 ≤ ε)
    (hs : ∀ j ≤ n, ContDiff ℝ 2 (s j)) (hu : ∀ j ≤ n, ContDiff ℝ 2 (u j))
    (hstep : ∀ j < n, u j = B ∘ (u (j+1) - g ∘ pair (u j) (s j))) (x : E)
    (hr : mass n (fun j => ‖(u j x,s j x)‖ + j1 (s j) x) ≤ R)
    (ht : a*ε*R ≤ 1/2) (hi : i ≤ n) :
    ‖u i x‖ + j1 (u i) x ≤ exp (2*a*ε*R) * (a^(n-i) * (‖u n x‖ + j1 (u n) x)) := by
  refine implicit_backward (v := fun j => ‖u j x‖ + j1 (u j) x)
    (x := fun j => ‖(u j x,s j x)‖ + j1 (s j) x) ha he
    (fun _ _ => add_nonneg (norm_nonneg _) (j1_nonneg _ _))
    (fun _ _ => add_nonneg (norm_nonneg _) (j1_nonneg _ _)) hr ht ?_ hi
  intro j hj
  let F := g ∘ pair (u j) (s j)
  have cs := hs j hj.le
  have cu := hu j hj.le
  have cw := hu (j+1) hj
  have cp : ContDiff ℝ 2 F := h.smooth.comp (cu.prodMk cs)
  have hv : ‖u j x‖ ≤ a * (‖u (j+1) x‖ + ε*‖(u j x,s j x)‖*‖u j x‖) := by
    have hv' : ‖u j x‖ ≤ a * ‖u (j+1) x - F x‖ := by
      calc
        _ = ‖B (u (j+1) x - F x)‖ := congrArg (fun z : E → U => ‖z x‖) (hstep j hj)
        _ ≤ _ := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    exact hv'.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add le_rfl (h.value he _ _))) ha.le)
  have hd : j1 (u j) x ≤ a * (j1 (u (j+1)) x +
      (ε*‖(u j x,s j x)‖*j1 (u j) x + ε*‖u j x‖*j1 (s j) x)) := by
    calc
      _ = j1 (B ∘ (u (j+1)-F)) x := congrArg (fun z => j1 z x) (hstep j hj)
      _ ≤ _ := (j1_left B (cw.sub cp) x).trans
        (mul_le_mul hB ((j1_sub cw cp x).trans (add_le_add le_rfl (h.boundary he cu cs x)))
          (j1_nonneg _ _) ha.le)
  have hz := mul_nonneg (mul_nonneg (mul_nonneg ha.le he) (j1_nonneg (s j) x))
    (j1_nonneg (u j) x)
  linarith

#print axioms Plane.backward
end
end Closing.Passage

