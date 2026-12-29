module

public import ClosingVerification.FamilyBounds

@[expose] public section
/-! The strict inequalities for the nominal blocks suffice to produce all
five growth graphs for nearby nonlinear maps and their inverses. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology
set_option maxHeartbeats 3600000
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem prod_bound {S : E ≃L[ℝ] E} {U : F ≃L[ℝ] F} {a : ℝ}
    (h : ‖S.toContinuousLinearMap‖ ≤ a) (k : ‖U.toContinuousLinearMap‖ ≤ a) :
    ‖(S.prodCongr U).toContinuousLinearMap‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h) ?_
  intro x
  change ‖(S x.1,U x.2)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ((S.toContinuousLinearMap.le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ((norm_nonneg _).trans h)))
    ((U.toContinuousLinearMap.le_of_opNorm_le k _).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ((norm_nonneg _).trans h)))

private theorem revProd (A : E ≃L[ℝ] E) (B : F ≃L[ℝ] F) :
    (A.prodCongr B).symm = A.symm.prodCongr B.symm := by
  ext <;> rfl

variable {P : Type} [TopologicalSpace P] {p : P}

theorem regroup {f : P → E × F → E × F} {T : E × F → E × F}
    (h : Deviates p f T)
    (m : E × F → G × H) (r : G × H → E × F)
    (hm : ∀ x y, m (x + y) = m x + m y)
    (hs : ∀ (c : ℝ) x, m (c • x) = c • m x)
    (hi : ∀ x, r (m x) = x) (hj : ∀ x, m (r x) = x)
    (hn : ∀ x, ‖m x‖ = ‖x‖)
    (A : G ≃L[ℝ] G) (B : H ≃L[ℝ] H)
    (ht : ∀ x, m (T x) = (A (m x).1,B (m x).2))
    {a b s : ℝ} (ha : ‖A.toContinuousLinearMap‖ ≤ a)
    (hb : ‖B.symm.toContinuousLinearMap‖ ≤ b)
    (hu : a < s) (hv : b * max s (s^2) < 1) :
    FamilyBounds p m s f := by
  let l : E × F ≃ₗᵢ[ℝ] G × H := {
    toFun := m, invFun := r, left_inv := hi, right_inv := hj
    map_add' := hm, map_smul' := hs, norm_map' := hn }
  exact h.split m l.toContinuousLinearEquiv.toContinuousLinearMap
    l.symm.toContinuousLinearEquiv.toContinuousLinearMap rfl
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp))
    hi (A := A.toContinuousLinearMap) (B := B) ht (ha.trans_lt hu)
    ((mul_le_mul_of_nonneg_right hb ((sq_nonneg s).trans (le_max_right _ _))).trans_lt hv)

private theorem larger {x y : ℝ} (hx : 1 < x) (hy : y*x^2 < 1) :
    ∃ z : ℝ, x < z ∧ y * max z (z^2) < 1 := by
  have he : ∀ᶠ z : ℝ in 𝓝[>] x, y*z^2 < 1 :=
    (show ContinuousAt (fun z : ℝ => y*z^2) x by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds hy)
  obtain ⟨z,hz,hw⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi x) (a := x)).and he).exists
  change x < z at hz
  exact ⟨z,hz,by rw [max_eq_right (by nlinarith : z ≤ z^2)]; exact hw⟩

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace L]
    [CompleteSpace T] [CompleteSpace Z]


theorem spectral_chart (f : P → Space Y L T Z ≃ Space Y L T Z)
    (B : Y ≃L[ℝ] Y) (D : L ≃L[ℝ] L) (A : T ≃L[ℝ] T) (J : Z ≃L[ℝ] Z)
    {β u lam σ : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hu : 0 < u) (hu' : u < 1)
    (hLam : lam < β^2) (hσ : σ < u^2)
    (hB : ‖B.toContinuousLinearMap‖ ≤ β) (hBi : ‖B.symm.toContinuousLinearMap‖ ≤ β⁻¹)
    (hA : ‖A.toContinuousLinearMap‖ ≤ u⁻¹) (hAi : ‖A.symm.toContinuousLinearMap‖ ≤ u)
    (hD : ‖D.toContinuousLinearMap‖ ≤ lam) (hJ : ‖J.symm.toContinuousLinearMap‖ ≤ σ)
    (h : Deviates p (fun q => ⇑(f q))
      (fun x => ((B x.1.1,D x.1.2), A x.2.1,J x.2.2)))
    (k : Deviates p (fun q => ⇑(f q).symm)
      (fun x => ((B.symm x.1.1,D.symm x.1.2), A.symm x.2.1,J.symm x.2.2))) :
    ∃ (w : Weights) (e : P → Space Y L T Z ≃ Space Y L T Z), e p = Equiv.refl _ ∧
      RegularAt p (fun q => ⇑(e q)) ∧ RegularAt p (fun q => ⇑(e q).symm) ∧
      (∀ q, ContDiff ℝ 2 (e q) ∧ ContDiff ℝ 2 (e q).symm ∧ e q 0 = 0) ∧
      ∀ᶠ q in 𝓝 p, Aligned w (f q) (e q) ∧ Invariant (conjugate (f q) (e q)) := by
  have bi := one_lt_inv₀ hβ |>.mpr hβ'
  have ui := one_lt_inv₀ hu |>.mpr hu'
  have hi : lam * (β⁻¹)^2 < 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]; exact hLam
  have hj : σ * (u⁻¹)^2 < 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]; exact hσ
  obtain ⟨l,hl,hl'⟩ := larger bi hi
  obtain ⟨z,hz,hz'⟩ := larger ui hj
  obtain ⟨s,hs,hs'⟩ := exists_between hβ'
  obtain ⟨t,ht,ht'⟩ := exists_between hu'
  obtain ⟨r,hr,hr'⟩ := exists_between (show σ < u by nlinarith)
  have hs₀ := hβ.trans hs
  have ht₀ := hu.trans ht
  have hr₀ := ((norm_nonneg _).trans hJ).trans_lt hr
  let w : Weights := ⟨s,t,l,z,r,hs₀,hr₀,by linarith,by linarith,by linarith⟩
  have db := prod_bound hB (hD.trans (by nlinarith))
  have aj := prod_bound hAi (hJ.trans (by nlinarith))
  refine ⟨w,family_chart (f := f) ?_ ?_ ?_ ?_ ?_⟩
  · refine regroup (a := β) (b := u) (s := s) h id id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (B.prodCongr D) (A.prodCongr J) (fun _ => rfl)
      db (by rw [revProd]; exact aj) hs ?_
    change u * max s (s^2) < 1
    rw [max_eq_left (by nlinarith : s^2 ≤ s)]
    nlinarith
  · refine regroup (a := u) (b := β) (s := t) k (fun x => (x.2,x.1)) (fun x => (x.2,x.1)) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by intro x; simp only [Prod.norm_def,max_comm,max_left_comm,max_assoc])
      (A.symm.prodCongr J.symm) (B.symm.prodCongr D.symm) (fun _ => rfl)
      aj (by simp only [revProd,ContinuousLinearEquiv.symm_symm]; exact db) ht ?_
    change β * max t (t^2) < 1
    rw [max_eq_left (by nlinarith : t^2 ≤ t)]
    nlinarith
  · exact regroup (a := β⁻¹) (b := lam) (s := l) k (fun x => ((x.1.1,x.2),x.1.2)) (fun x => ((x.1.1,x.2),x.1.2))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by intro x; simp only [Prod.norm_def,max_comm,max_left_comm,max_assoc])
      (B.symm.prodCongr (A.symm.prodCongr J.symm)) D.symm (fun _ => rfl)
      (prod_bound hBi (aj.trans (hu'.trans bi).le)) hD hl hl'
  · exact regroup (a := u⁻¹) (b := σ) (s := z) h (fun x => ((x.1,x.2.1),x.2.2)) (fun x => (x.1.1,x.1.2,x.2))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by intro x; simp only [Prod.norm_def,max_assoc])
      ((B.prodCongr D).prodCongr A) J (fun _ => rfl)
      (prod_bound (db.trans (hβ'.trans ui).le) hA) hJ hz hz'
  · have hf : ‖((B.symm.prodCongr D.symm).prodCongr A.symm).symm.toContinuousLinearMap‖ ≤ u⁻¹ := by
      simp only [revProd,ContinuousLinearEquiv.symm_symm]
      exact prod_bound (db.trans (hβ'.trans ui).le) hA
    refine regroup (a := σ) (b := u⁻¹) (s := r) k (fun x => (x.2.2,x.1,x.2.1)) (fun x => (x.2.1,x.2.2,x.1))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by intro x; simp only [Prod.norm_def,max_comm,max_left_comm,max_assoc])
      J.symm ((B.symm.prodCongr D.symm).prodCongr A.symm) (fun _ => rfl)
      hJ hf hr ?_
    change u⁻¹ * max r (r^2) < 1
    rw [max_eq_left (by nlinarith : r^2 ≤ r),inv_mul_lt_iff₀ hu,mul_one]
    exact hr'

#print axioms spectral_chart
end Closing.Saddle.GraphGrowth
