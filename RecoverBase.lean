module

public import Nominal
public import RecoverLift

@[expose] public section
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem lifts_real (x : Pars) (i) : star (lifts x i) = lifts x i := by simp [lifts]
theorem proj_zero (x : Pars) (s : Concrete.V) (hz : sys x s = 0) (r : Test) :
    quadG (lifts x) (embed (Sample.inputs s)) r = 0 := by
  rw [sys_eq,map_eq_zero_iff bundle bundle.injective] at hz
  have h := congrFun hz (testEquiv r)
  simp only [realOut,Equiv.symm_apply_apply,Pi.zero_apply] at h
  have hc := quadG_star _ (lifts_real x) (embed (Sample.inputs s)) r
  rw [embed_star] at hc
  rw [← Complex.conj_eq_iff_re.mp hc,h,Complex.ofReal_zero]

theorem specP_first (c L : ℝ) (x : Pars) (s : Concrete.V) (r : Test)
    (hz : initial c L x s = 0) :
    ∑ i : Form, (specP c L x (.pr r i) : ℂ) *
      entry (inputQuadrics (lifts x) (embed (Sample.inputs s))) i = 0 :=
  proj_zero (specP c L x) s hz r

theorem recovered (c L : ℝ) (x : Pars) (z : Concrete.Z) (w : Concrete.U)
    (hu : ‖z‖=1) (hz : initial c L x (1,z,w) = 0) :
    Moving.Initial (lifts x) c (z 0) (z 1) w.ofLp := by
  have h := fun r => specP_first c L x (1,z,w) r hz
  have he : Sample.inputs (1,z,w) = (1,![z 0,z 1],w.ofLp) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j; fin_cases j <;> rfl
  have ha : (z 0)^2+(z 1)^2 = 1 := by
    simpa [Fin.sum_univ_two,hu] using (EuclideanSpace.real_norm_sq_eq z).symm
  have hz' : Moving.F (lifts x) (z 0) (z 1) w.ofLp .clock = 0 := by
    change (1:ℂ)^2-(z 0:ℂ)^2-(z 1:ℂ)^2 = 0
    have hh : (z 0:ℂ)^2+(z 1:ℂ)^2=1 := by exact_mod_cast ha
    linear_combination -hh
  constructor
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hh := h .r1
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r2
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r3
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      unfold Moving.F at hz'
      rw [hz',mul_zero,add_zero] at hh
      exact hh
    · have hh := h .r4
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r5
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r6
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r7
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r8
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r9
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r10
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
    · have hh := h .r11
      simp [he,specP,sel,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
      exact hh
  · have hh := h .r12
    simp [he,specP,Pi.single_apply,apply_ite Complex.ofReal,ite_mul,add_mul,Finset.sum_add_distrib] at hh
    unfold Moving.F
    change (x .nu:ℂ) * (_+_+_+_+_/(x .del:ℂ)) + _ = 0
    linear_combination hh
end C2.Transfer.Nominal
