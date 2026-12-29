module

public import ClosingVerification.BlockGraph
public import ClosingVerification.SaddleInverse

@[expose] public section
/-! Simultaneous straightening of the five graphs in Section 4.1. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
set_option maxHeartbeats 1250000

structure Sheet (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  fn : E → F
  smooth : ContDiff ℝ 2 fn
  zero : fn 0 = 0
  small : ∀ x y, dist (fn x) (fn y) ≤ (1/2:ℝ) * dist x y

variable {Y L T Z E : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Space (Y L T Z : Type) := (Y × L) × T × Z

structure Five (Y L T Z : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  st : Sheet (Y × L) (T × Z)
  un : Sheet (T × Z) (Y × L)
  noL : Sheet (Y × T × Z) L
  noZ : Sheet ((Y × L) × T) Z
  fast : Sheet Z T
  stSub : ∀ s, (st.fn s).2 = noZ.fn (s,(st.fn s).1)
  unSub : ∀ u, (un.fn u).2 = noL.fn ((un.fn u).1,u)

theorem subtract_equiv [CompleteSpace E] {F : E → E} (hf : ContDiff ℝ 2 F)
    (h : ∀ x y, dist (F x) (F y) ≤ (1/2:ℝ) * dist x y) :
    ∃ e : E ≃ E, (∀ x, e x = x - F x) ∧ ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      ∀ x y, dist (e.symm x) (e.symm y) ≤ 2*dist x y := by
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hk : ContractingWith K F :=
    ⟨show (1/2:ℝ) < 1 by norm_num,lipschitzWith_iff_dist_le_mul.mpr h⟩
  obtain ⟨G,cG,hG,hl⟩ := inverse_contraction F hf hk
  let e : E ≃ E := ⟨fun x => x - F x,G,
    fun x => (hG _ _).mpr (add_sub_cancel _ _).symm,
    fun x => sub_eq_iff_eq_add'.mpr ((hG x _).mp rfl)⟩
  refine ⟨e,fun _ => rfl,contDiff_id.sub hf,cG,fun x y => ?_⟩
  change dist (G x) (G y) ≤ _
  have he : (1-(1/2:ℝ))*dist (G x) (G y) ≤ dist x y := hl x y
  linarith

namespace Five
variable (d : Five Y L T Z)

def offset (x : Space Y L T Z) : Space Y L T Z :=
  (((d.un.fn x.2).1,d.noL.fn (x.1.1,x.2)), (d.st.fn x.1).1,d.noZ.fn (x.1,x.2.1))

theorem offset_c : ContDiff ℝ 2 d.offset :=
  (((d.un.smooth.comp contDiff_snd).fst).prodMk
    (d.noL.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd))).prodMk
    (((d.st.smooth.comp contDiff_fst).fst).prodMk
      (d.noZ.smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)))

theorem offset_lip (x y : Space Y L T Z) :
    dist (d.offset x) (d.offset y) ≤ (1/2:ℝ)*dist x y := by
  have p : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have q : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  simp only [offset,Prod.dist_eq,max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact (le_max_left _ _).trans ((d.un.small _ _).trans
      (mul_le_mul_of_nonneg_left q (by norm_num)))
  · exact (d.noL.small _ _).trans (mul_le_mul_of_nonneg_left
      (max_le ((le_max_left _ _).trans p) q) (by norm_num))
  · exact (le_max_left _ _).trans ((d.st.small _ _).trans
      (mul_le_mul_of_nonneg_left p (by norm_num)))
  · exact (d.noZ.small _ _).trans (mul_le_mul_of_nonneg_left
      (max_le p ((le_max_left _ _).trans q)) (by norm_num))

def ray (z : Z) : Space Y L T Z := (d.un.fn (d.fast.fn z,z),d.fast.fn z,z)

theorem ray_c : ContDiff ℝ 2 d.ray :=
  (d.un.smooth.comp (d.fast.smooth.prodMk contDiff_id)).prodMk (d.fast.smooth.prodMk contDiff_id)

theorem ray_lip (x y : Z) : dist (d.ray x) (d.ray y) ≤ dist x y := by
  have hp : dist (d.fast.fn x,x) (d.fast.fn y,y) ≤ dist x y :=
    max_le ((d.fast.small x y).trans (by linarith [dist_nonneg (x := x) (y := y)])) le_rfl
  exact max_le ((d.un.small _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])) hp

theorem zero_ray : d.ray 0 = 0 := by
  unfold ray
  rw [d.fast.zero]
  exact Prod.ext d.un.zero rfl

theorem first_plane (x : Space Y L T Z) :
    (x - d.offset x).1 = 0 ↔ x.1 = d.un.fn x.2 := by
  change x.1 - ((d.un.fn x.2).1,d.noL.fn (x.1.1,x.2)) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    have hp := congrArg Prod.fst h
    change x.1.1 = (d.un.fn x.2).1 at hp
    exact Prod.ext hp ((congrArg Prod.snd h).trans (by
      change d.noL.fn (x.1.1,x.2) = _
      rw [hp,d.unSub]))
  · intro h
    rw [h]
    exact Prod.ext rfl (d.unSub _)

theorem second_plane (x : Space Y L T Z) :
    (x - d.offset x).2 = 0 ↔ x.2 = d.st.fn x.1 := by
  change x.2 - ((d.st.fn x.1).1,d.noZ.fn (x.1,x.2.1)) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    have hp := congrArg Prod.fst h
    change x.2.1 = (d.st.fn x.1).1 at hp
    exact Prod.ext hp ((congrArg Prod.snd h).trans (by
      change d.noZ.fn (x.1,x.2.1) = _
      rw [hp,d.stSub]))
  · intro h
    rw [h]
    exact Prod.ext rfl (d.stSub _)

def shear (χ : Z → T) : Space Y L T Z ≃ Space Y L T Z where
  toFun x := (x.1,x.2.1 - χ x.2.2,x.2.2)
  invFun x := (x.1,x.2.1 + χ x.2.2,x.2.2)
  left_inv x := by simp
  right_inv x := by simp

variable [CompleteSpace Y] [CompleteSpace L] [CompleteSpace T] [CompleteSpace Z]

/-- The same chart is used for all five invariant sets. The fifth graph is
first parametrized using the new Z coordinate on the strong unstable set. -/
theorem straighten_with_data :
    ∃ e : Space Y L T Z ≃ Space Y L T Z,
      (∃ (k : Space Y L T Z ≃ Space Y L T Z) (r : Z ≃ Z),
        (∀ x, k x = x - d.offset x) ∧ (∀ x y, dist (k.symm x) (k.symm y) ≤ 2*dist x y) ∧
        (∀ z, r z = z - (d.offset (d.ray z)).2.2) ∧
        (∀ x y, dist (r.symm x) (r.symm y) ≤ 2*dist x y) ∧
        e = k.trans (shear (fun w => (k (d.ray (r.symm w))).2.1))) ∧
      ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      e 0 = 0 ∧ ∀ x,
      ((e x).1 = 0 ↔ x.1 = d.un.fn x.2) ∧
      ((e x).2 = 0 ↔ x.2 = d.st.fn x.1) ∧
      ((e x).1.2 = 0 ↔ x.1.2 = d.noL.fn (x.1.1,x.2)) ∧
      ((e x).2.2 = 0 ↔ x.2.2 = d.noZ.fn (x.1,x.2.1)) ∧
      ((e x).1 = 0 ∧ (e x).2.1 = 0 ↔ ∃ z, x = d.ray z) := by
  obtain ⟨k,hk,kc,ki,kl⟩ := subtract_equiv d.offset_c d.offset_lip
  have k0 : k 0 = 0 := by
    apply Prod.ext
    · change (k 0).1 = 0
      rw [hk, d.first_plane]
      exact d.un.zero.symm
    · change (k 0).2 = 0
      rw [hk, d.second_plane]
      exact d.st.zero.symm
  have hr : ∀ x y, dist (d.offset (d.ray x)).2.2 (d.offset (d.ray y)).2.2 ≤
      (1/2:ℝ) * dist x y := fun x y =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((d.offset_lip _ _).trans
      (mul_le_mul_of_nonneg_left (d.ray_lip x y) (by norm_num))))
  obtain ⟨r,rdef,_,ri,rl⟩ := subtract_equiv (d.offset_c.comp d.ray_c).snd.snd hr
  have kr (z : Z) : (k (d.ray z)).2.2 = r z := by rw [hk,rdef]; rfl
  let χ : Z → T := fun w => (k (d.ray (r.symm w))).2.1
  have cχ : ContDiff ℝ 2 χ := (kc.comp (d.ray_c.comp ri)).snd.fst
  have r0 := (kr 0).symm
  rw [d.zero_ray,k0] at r0
  have χ0 : χ 0 = 0 := by
    have i0 : r.symm 0 = 0 := r.symm_apply_eq.mpr r0.symm
    simp only [χ,i0,d.zero_ray,k0]; rfl
  let e := k.trans (shear χ)
  have he (x) : e x = ((k x).1,(k x).2.1 - χ (k x).2.2,(k x).2.2) := rfl
  have er (z : Z) : e (d.ray z) = (0,0,r z) := by
    have h : (k (d.ray z)).1 = 0 := by rw [hk,d.first_plane]; rfl
    rw [he,h,kr]
    simp only [χ,Equiv.symm_apply_apply,sub_self]
  refine ⟨e,⟨k,r,hk,kl,rdef,rl,rfl⟩,?_,?_,?_,fun x => ⟨?_,?_,?_,?_,?_⟩⟩
  · exact kc.fst.prodMk ((kc.snd.fst.sub (cχ.comp kc.snd.snd)).prodMk kc.snd.snd)
  · have h : ContDiff ℝ 2 (shear (Y := Y) (L := L) χ).symm :=
      contDiff_fst.prodMk ((contDiff_snd.fst.add (cχ.comp contDiff_snd.snd)).prodMk contDiff_snd.snd)
    exact ki.comp h
  · rw [← d.zero_ray,er,r0,d.zero_ray]; rfl
  · change (k x).1 = 0 ↔ _
    rw [hk,d.first_plane]
  · have eq : (e x).2 = 0 ↔ (k x).2 = 0 := by
      constructor
      · intro h
        have z : (k x).2.2 = 0 := congrArg Prod.snd h
        have t : (k x).2.1 - χ (k x).2.2 = 0 := congrArg Prod.fst h
        rw [z,χ0,sub_zero] at t
        exact Prod.ext t z
      · intro h
        rw [he,h]
        change ((0:T) - χ 0, (0:Z)) = 0
        rw [χ0,sub_zero]; rfl
    rw [eq,hk,d.second_plane]
  · change (k x).1.2 = 0 ↔ _
    rw [hk]
    exact sub_eq_zero
  · change (k x).2.2 = 0 ↔ _
    rw [hk]
    exact sub_eq_zero
  · constructor
    · rintro ⟨hs,ht⟩
      refine ⟨r.symm (e x).2.2,e.injective ?_⟩
      rw [er,r.apply_symm_apply]
      exact Prod.ext hs (Prod.ext ht rfl)
    · rintro ⟨z,rfl⟩
      rw [er]
      exact ⟨rfl,rfl⟩

theorem straighten :
    ∃ e : Space Y L T Z ≃ Space Y L T Z, ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      e 0 = 0 ∧ ∀ x,
      ((e x).1 = 0 ↔ x.1 = d.un.fn x.2) ∧
      ((e x).2 = 0 ↔ x.2 = d.st.fn x.1) ∧
      ((e x).1.2 = 0 ↔ x.1.2 = d.noL.fn (x.1.1,x.2)) ∧
      ((e x).2.2 = 0 ↔ x.2.2 = d.noZ.fn (x.1,x.2.1)) ∧
      ((e x).1 = 0 ∧ (e x).2.1 = 0 ↔ ∃ z, x = d.ray z) := by
  obtain ⟨e,_,h⟩ := d.straighten_with_data
  exact ⟨e,h⟩

#print axioms straighten_with_data
#print axioms straighten
end Five
end Closing.Saddle

