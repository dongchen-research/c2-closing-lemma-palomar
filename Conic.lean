module

public import Block

@[expose] public section
/-!
The augmented conic system. D is the set of contacts, I labels eleven
constant complement directions and R labels the output rows. None labels
the single column for the remaining scalar hβ−uα at each contact.
-/
noncomputable section
namespace Closing.Analytic
open Polynomial Matrix
variable {K D I R : Type*} [Field K] [DecidableEq D]
structure Lin3 (K : Type*) where
  h : K
  u : K
  v : K
def Lin3.pol (f : Lin3 K) : K[X] :=
  C (f.h+f.u) + C (2*f.v) * X + C (f.h-f.u) * X^2
def Lin3.at3 (f : Lin3 K) (h u v : K) := f.h*h + f.u*u + f.v*v

theorem Lin3.eval (f : Lin3 K) (t : K) :
    Polynomial.eval t f.pol = f.at3 (1+t^2) (1-t^2) (2*t) := by
  simp [pol,at3]; ring

theorem Lin3.two (f : Lin3 K) : f.pol.natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · exact natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem Lin3.infinity (f : Lin3 K) : f.pol.coeff 2 = f.h - f.u := by
  simp only [pol,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]; norm_num

structure Pencil (D I R K : Type*) where
  A : D → R → I → Lin3 K
  B : D → R → K
  obs : D → I → K

namespace Pencil
variable (p : Pencil D I R K)
def mat (d : D) : Matrix R (Option I) K[X] :=
  Matrix.of fun r i => match i with
    | none => C (p.B d r)
    | some j => (p.A d r j).pol
def measure (d : D) (i : Option I) : K := i.elim 0 (p.obs d)
def system : Matrix (Option (D × R)) (D × Option I) K[X] :=
  Matrix.of fun r ji => match r with
    | none => C (p.measure ji.1 ji.2)
    | some dr => if ji.1 = dr.1 then p.mat dr.1 dr.2 ji.2 else 0

def rhs (s : K) (J : D → R → Lin3 K) : Option (D × R) → K[X]
  | none => C s
  | some dr => (J dr.1 dr.2).pol
def wt (i : D × Option I) : ℕ := i.2.elim 0 (fun _ => 2)
def infinity (d : D) : Matrix R (Option I) K :=
  Matrix.of fun r i => i.elim (p.B d r) fun j => (p.A d r j).h - (p.A d r j).u

theorem weight (r : Option (D × R)) (di : D × Option I) :
    (p.system r di).natDegree ≤ wt di := by
  rcases di with ⟨d,_|i⟩ <;> rcases r with _|⟨e,r⟩ <;>
    simp [wt,system,mat] <;> split <;> simp [Lin3.two]

theorem top : topCols p.system wt = stack p.infinity (fun _ _ => (0 : K)) := by
  ext r di
  rcases di with ⟨d,_|i⟩ <;> rcases r with _|⟨e,r⟩ <;>
    simp [topCols,wt,system,stack,mat,infinity,measure] <;>
      split <;> simp [coeff_C,Lin3.infinity]

theorem system_eval (t : K) :
    p.system.map (evalRingHom t) =
    stack (fun d => (p.mat d).map (evalRingHom t)) p.measure := by
  ext r di
  cases r <;> simp [system,stack,apply_ite]; split <;> simp_all

variable [Fintype D] [Fintype I] [Fintype R]
omit [Fintype R] in
theorem top_injective (hi : ∀ d, Function.Injective (p.infinity d).mulVec) :
    Function.Injective (topCols p.system wt).mulVec := by
  rw [p.top]
  exact stack_injective _ _ (fun d _ _ => Or.inl (hi d))
    (fun d x h _ => hi d (by rw [h,mulVec_zero]))

def atParam (t : K) (d : D) := (p.mat d).map (evalRingHom t)
def solution (s : K) (J : D → R → Lin3 K) (t : K) : Prop :=
  ∃ x, p.system.map (evalRingHom t) *ᵥ x = (evalRingHom t) ∘ rhs s J

theorem reduce [IsAlgClosed K] (J : D → R → Lin3 K) (s : K)
    (hi : ∀ d, Function.Injective (p.infinity d).mulVec)
    (hsep : ∀ t d e, d ≠ e →
       Function.Injective (p.atParam t d).mulVec ∨ Function.Injective (p.atParam t e).mulVec)
    (hobs : ∀ t d x, p.atParam t d *ᵥ x = 0 → p.measure d ⬝ᵥ x = 0 → x = 0)
    (hs : {t | p.solution s J t}.Infinite) :
    ∃ (x : D → I → K) (q : D → K[X]), (∀ d, (q d).natDegree ≤ 2) ∧
    ∀ d r, C (p.B d r) * q d + ∑ i, (p.A d r i).pol * C (x d i) = (J d r).pol := by
  have hin (t : K) : Function.Injective (p.system.map (evalRingHom t)).mulVec := by
    rw [p.system_eval]
    exact stack_injective _ _ (hsep t) (hobs t)
  have hw : ∀ i : D × Option I, wt i ≤ 2 := by rintro ⟨d,_|i⟩ <;> simp [wt]
  have hb : ∀ r, (rhs s J r).natDegree ≤ 2 := by
    rintro (_|⟨d,r⟩)
    · simp [rhs]
    · exact (J d r).two
  obtain ⟨y,hy⟩ := remove_poles p.system (rhs s J) hin hs
  have hd := weighted_degree _ _ _ p.weight hw hb (p.top_injective hi) y hy
  refine ⟨fun d i => (y (d,some i)).coeff 0,fun d => y (d,none),?_,?_⟩
  · intro d
    simpa [wt] using hd (d,none)
  · intro d r
    have hconst (j : I) : y (d,some j) = C ((y (d,some j)).coeff 0) := by
      apply eq_C_of_natDegree_eq_zero
      simpa [wt] using hd (d,some j)
    have h := congrFun hy (some (d,r))
    simp [mulVec,dotProduct,system,Fintype.sum_prod_type,ite_mul,mat,rhs,
      Fintype.sum_option] at h
    simpa only [← hconst] using h

omit [Fintype D] [Fintype R] [DecidableEq D] in
private theorem uncouple [CharZero K] (a : I → Lin3 K) (x : I → K)
    (b : K) (q : K[X]) (f : Lin3 K)
    (e : C b * q + ∑ i, (a i).pol * C (x i) = f.pol) :
    f.h = b * ((q.coeff 0 + q.coeff 2)/2) + ∑ i, (a i).h * x i ∧
    f.u = b * ((q.coeff 0 - q.coeff 2)/2) + ∑ i, (a i).u * x i ∧
    f.v = b * (q.coeff 1/2) + ∑ i, (a i).v * x i := by
  have h0 := congrArg (fun p : K[X] => p.coeff 0) e
  have h1 := congrArg (fun p : K[X] => p.coeff 1) e
  have h2 := congrArg (fun p : K[X] => p.coeff 2) e
  simp only [coeff_add,finsetSum_coeff,coeff_C_mul,coeff_mul_C,Lin3.pol,
    coeff_C,coeff_X,coeff_X_pow] at h0 h1 h2
  norm_num only [ite_true,ite_false,zero_add,add_zero,mul_zero,mul_one,zero_mul,
    add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at h0 h1 h2
  refine ⟨?_,?_,?_⟩
  · linear_combination - h0 / 2 - h2 / 2
  · linear_combination - h0 / 2 + h2 / 2
  · linear_combination - h1 / 2

theorem split [CharZero K] [IsAlgClosed K] (J : D → R → Lin3 K) (s : K)
    (hi : ∀ d, Function.Injective (p.infinity d).mulVec)
    (hsep : ∀ t d e, d ≠ e →
       Function.Injective (p.atParam t d).mulVec ∨ Function.Injective (p.atParam t e).mulVec)
    (hobs : ∀ t d x, p.atParam t d *ᵥ x = 0 → p.measure d ⬝ᵥ x = 0 → x = 0)
    (hs : {t | p.solution s J t}.Infinite) :
    ∃ (x : D → I → K) (β α k : D → K), ∀ d r,
      (J d r).h = p.B d r * β d + ∑ i, (p.A d r i).h * x d i ∧
      (J d r).u = p.B d r * α d + ∑ i, (p.A d r i).u * x d i ∧
      (J d r).v = p.B d r * k d + ∑ i, (p.A d r i).v * x d i := by
  obtain ⟨x,q,_,he⟩ := p.reduce J s hi hsep hobs hs
  refine ⟨x,fun d => ((q d).coeff 0 + (q d).coeff 2)/2,
    fun d => ((q d).coeff 0 - (q d).coeff 2)/2, fun d => (q d).coeff 1/2,?_⟩
  intro d r
  exact uncouple (p.A d r) (x d) (p.B d r) _ _ (he d r)
end Pencil
#print axioms Pencil.split
end Closing.Analytic
