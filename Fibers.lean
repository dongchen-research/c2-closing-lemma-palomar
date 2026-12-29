module

public import RecoverBase
public import SolveInitial

@[expose] public section
open Filter Topology
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular
open Closing.ExplicitOval (data)
set_option linter.concreteInstances false

def avoid : Set (Pars × Concrete.Z × Concrete.U) :=
  {t | t.2.2 0 ≠ 1 ∨ t.2.2 1 ≠ 1}
theorem avoid_open : IsOpen avoid := by
  change IsOpen ({t : Pars × Concrete.Z × Concrete.U | t.2.2 0 ≠ (1:ℝ)} ∪ {t | t.2.2 1 ≠ (1:ℝ)})
  apply IsOpen.union
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_ne_fun (by fun_prop) continuous_const

theorem avoid_base {Δ τ ρ c L : ℝ}
    (h : Starting.Geometric Δ τ ρ (Starting.Homogeneous.system ρ τ c 150 L))
    (z : Concrete.Z) (hz : ‖z‖=1) (w : Concrete.U)
    (he : initial c L (base τ ρ c L) (1,z,w) = 0) :
    (base τ ρ c L,z,w) ∈ avoid := by
  rw [initial,specP_id,same] at he
  obtain ⟨⟨i,j⟩,a,_,rfl⟩ := (h.exact_fiber z hz w).mp he
  change _ ≠ (1:ℝ) ∨ _ ≠ (1:ℝ)
  fin_cases i
  · left; exact zero_ne_one
  · right; exact zero_ne_one
  · left; exact zero_ne_one
theorem forward [des : Design] {x : Pars}
    (H : Matching (lifts x) (x .g) (x .del) (x .tau) (x .nu)) (hd : lifts x .del ≠ 0)
    (z : Concrete.Z) (hz : ‖z‖=1) (i : Oval.Label) (y : Oval.Plane)
    (hy : y ∈ (data (x .g) (x .del)).curve (x .tau) i) :
    sys x (1,z,WithLp.toLp 2 ((data (x .g) (x .del)).point
      (x .tau) (x .nu) (z 0) (z 1) i y)) = 0 := by
  have hu : (z 0)^2+(z 1)^2 = 1 := by
    simpa [Fin.sum_univ_two,hz] using (EuclideanSpace.real_norm_sq_eq z).symm
  have he : ![z 0,z 1] = z.ofLp := by funext j; fin_cases j <;> rfl
  have ht := H.projection_zero hd i (z 0) (z 1) hu y hy
  rw [he] at ht
  rw [sys_eq,map_eq_zero_iff bundle bundle.injective]
  exact (congrArg realOut ht).trans rfl
end C2.Transfer.Nominal
