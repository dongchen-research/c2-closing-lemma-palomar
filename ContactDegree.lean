module

public import PoleRemoval

@[expose] public section
/-!
Section 10.3. Use one column for hβ−uα at each contact and eleven
other columns on a complement of both tangent slots. In the affine
parameter t the former columns have weight 0 and the latter weight 2.
The top column matrix is tested at the point [1:-1:0] on the conic.
-/
noncomputable section
namespace Closing.Analytic
open Polynomial Matrix
variable {K I R : Type*} [Field K] [Fintype I]
def topCols (A : Matrix R I K[X]) (w : I → ℕ) : Matrix R I K :=
  Matrix.of fun r i => (A r i).coeff (w i)

theorem weighted_degree (A : Matrix R I K[X]) (b : R → K[X]) (w : I → ℕ)
    (ha : ∀ r i, (A r i).natDegree ≤ w i)
    (hw : ∀ i, w i ≤ 2) (hb : ∀ r, (b r).natDegree ≤ 2)
    (hinf : Function.Injective (topCols A w).mulVec)
    (y : I → K[X]) (hy : A *ᵥ y = b) :
    ∀ i, w i + (y i).natDegree ≤ 2 := by
  intro i
  by_contra! hc
  let m := fun j => w j + (y j).natDegree
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ m ⟨i,Finset.mem_univ i⟩
  let n := m j
  have hmax : ∀ k, w k + (y k).natDegree ≤ n := fun k => hj k (Finset.mem_univ k)
  have hn : 2 < n := lt_of_lt_of_le hc (hmax i)
  let z := fun k => (y k).coeff (n - w k)
  have hz : (topCols A w) *ᵥ z = 0 := by
    funext r
    have hh := congrArg (fun p : K[X] => p.coeff n) (congrFun hy r)
    change (∑ k, A r k * y k).coeff n = (b r).coeff n at hh
    rw [finsetSum_coeff,coeff_eq_zero_of_natDegree_lt ((hb r).trans_lt hn)] at hh
    refine Eq.trans ?_ hh
    change ∑ k, (A r k).coeff (w k) * (y k).coeff (n - w k) = _
    apply Finset.sum_congr rfl
    intro k _
    have hk := hmax k
    have hwt := hw k
    have e := coeff_mul_add_eq_of_natDegree_le (ha r k)
      (show (y k).natDegree ≤ n-w k by omega)
    rw [Nat.add_sub_of_le (show w k ≤ n by omega)] at e
    exact e.symm
  have h0 : z = 0 := hinf (by rw [hz,mulVec_zero])
  have hj0 : (y j).coeff (w j + (y j).natDegree - w j) = 0 := congrFun h0 j
  rw [Nat.add_sub_cancel_left,coeff_natDegree,leadingCoeff_eq_zero] at hj0
  change 2 < w j + (y j).natDegree at hn
  rw [hj0,natDegree_zero,add_zero] at hn
  exact (hw j).not_gt hn

theorem contact_degree [IsAlgClosed K] [Fintype R]
    (A : Matrix R I K[X]) (b : R → K[X]) (w : I → ℕ)
    (ha : ∀ r i, (A r i).natDegree ≤ w i)
    (hw : ∀ i, w i ≤ 2) (hb : ∀ r, (b r).natDegree ≤ 2)
    (hinf : Function.Injective (topCols A w).mulVec)
    (hin : ∀ t : K, Function.Injective (A.map (evalRingHom t)).mulVec)
    (hs : {t : K | ∃ x, A.map (evalRingHom t) *ᵥ x = (evalRingHom t) ∘ b}.Infinite) :
    ∃ y : I → K[X], A *ᵥ y = b ∧
      (∀ i, w i = 2 → y i = C ((y i).coeff 0)) ∧
      (∀ i, y i = C ((y i).coeff 0) + C ((y i).coeff 1) * X +
         C ((y i).coeff 2) * X^2) := by
  obtain ⟨y,hy⟩ := remove_poles A b hin hs
  have hh := weighted_degree A b w ha hw hb hinf y hy
  refine ⟨y,hy,?_,?_⟩
  · intro i hi
    exact eq_C_of_natDegree_eq_zero (by have := hh i; omega)
  · intro i
    have hey := (y i).as_sum_range_C_mul_X_pow' (n := 3) (by have := hh i; omega)
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      pow_one,mul_one] using hey

#print axioms weighted_degree
#print axioms contact_degree
end Closing.Analytic
