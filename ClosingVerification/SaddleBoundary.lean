module

public import ClosingVerification.SaddleInverse

@[expose] public section
/-! Finite saddle passages of any length. All stable coordinates travel
forwards. All unstable coordinates are solved backwards. The maximum
norm yields a contraction constant independent of the length. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal

abbrev Path (n : ℕ) (S U : Type*) := Fin (n+1) → S × U

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]

def stable (g : S × U → S) {n : ℕ} (w : Path n S U) : Fin (n+1) → S :=
  Fin.cases 0 (fun i => g (w i.castSucc))

def unstable (h : (S × U) × U → U) {n : ℕ} (w : Path n S U) : Fin (n+1) → U :=
  Fin.lastCases 0 (fun i => h (w i.castSucc, (w i.succ).2))

def update (n : ℕ) (g : S × U → S) (h : (S × U) × U → U) (w : Path n S U) :
    Path n S U := fun i => (stable g w i, unstable h w i)

def endpoints (n : ℕ) (z : S × U) : Path n S U :=
  fun i => (Fin.cases z.1 (fun _ => 0) i, Fin.lastCases z.2 (fun _ => 0) i)

/-- The stable entrance and unstable exit are prescribed independently. -/
def Solution (g : S × U → S) (h : (S × U) × U → U) (z : S × U)
    {n : ℕ} (w : Path n S U) : Prop :=
  (w 0).1 = z.1 ∧ (w (Fin.last n)).2 = z.2 ∧
    ∀ i : Fin n, (w i.succ).1 = g (w i.castSucc) ∧
      (w i.castSucc).2 = h (w i.castSucc, (w i.succ).2)

variable {n : ℕ} {g : S × U → S} {h : (S × U) × U → U} {K : ℝ≥0}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem solution_iff (z : S × U) (w : Path n S U) :
    Solution g h z w ↔ w = update n g h w + endpoints n z := by
  constructor
  · rintro ⟨h₀,hₙ,hstep⟩
    funext i
    apply Prod.ext
    · cases i using Fin.cases with
      | zero => simpa [update,stable,endpoints] using h₀
      | succ i => simpa [update,stable,endpoints] using (hstep i).1
    · cases i using Fin.lastCases with
      | last => simpa [update,unstable,endpoints] using hₙ
      | cast i => simpa [update,unstable,endpoints] using (hstep i).2
  · intro he
    refine ⟨?_,?_,fun i => ⟨?_,?_⟩⟩
    · simpa [update,stable,endpoints] using congrArg Prod.fst (congrFun he 0)
    · simpa [update,unstable,endpoints] using congrArg Prod.snd (congrFun he (Fin.last n))
    · simpa [update,stable,endpoints] using congrArg Prod.fst (congrFun he i.succ)
    · simpa [update,unstable,endpoints] using congrArg Prod.snd (congrFun he i.castSucc)

theorem endpoints_smooth (n : ℕ) : ContDiff ℝ 2 (endpoints (S := S) (U := U) n) := by
  refine contDiff_pi.mpr fun i => ContDiff.prodMk ?_ ?_
  · cases i using Fin.cases with
    | zero => exact contDiff_fst
    | succ i => exact contDiff_const
  · cases i using Fin.lastCases with
    | last => simpa [Fin.lastCases_last] using (contDiff_snd (𝕜 := ℝ) (n := 2) (E := S) (F := U))
    | cast i => simp only [Fin.lastCases_castSucc]; exact contDiff_const

theorem update_smooth (n : ℕ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (update n g h) := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 2 (fun w : Path n S U => w i) :=
    contDiff_apply ℝ _ i
  unfold update
  refine contDiff_pi.mpr fun i => ContDiff.prodMk ?_ ?_
  · cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact hg.comp (ev i.castSucc)
  · cases i using Fin.lastCases with
    | last => simp only [unstable,Fin.lastCases_last]; exact contDiff_const
    | cast i =>
      simp only [unstable,Fin.lastCases_castSucc]
      exact hh.comp ((ev i.castSucc).prodMk (ev i.succ).snd)

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem path_dist_iff (w y : Path n S U) {r : ℝ} (hr : 0 ≤ r) :
    dist w y ≤ r ↔ ∀ i, dist (w i).1 (y i).1 ≤ r ∧ dist (w i).2 (y i).2 ≤ r := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
  simp only [Pi.sub_apply, ← dist_eq_norm, Prod.dist_eq, max_le_iff]

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem endpoints_dist (n : ℕ) (z t : S × U) :
    dist (endpoints n z) (endpoints n t) ≤ dist z t := by
  refine (path_dist_iff _ _ dist_nonneg).mpr fun i => ⟨?_,?_⟩
  · cases i using Fin.cases with
    | zero => simp [endpoints,Prod.dist_eq]
    | succ i => simp [endpoints]
  · cases i using Fin.lastCases with
    | last => simp [endpoints,Prod.dist_eq]
    | cast i => simp [endpoints]

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem update_lip (n : ℕ) (hg : LipschitzWith K g) (hh : LipschitzWith K h) :
    LipschitzWith K (update n g h) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro w y
  have he (i : Fin (n+1)) : dist (w i) (y i) ≤ dist w y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_le_pi_norm (w-y) i
  have hr : 0 ≤ (K:ℝ)*dist w y := by positivity
  refine (path_dist_iff _ _ hr).mpr fun i => ⟨?_,?_⟩
  · cases i using Fin.cases with
    | zero => simpa [update,stable] using hr
    | succ i =>
      exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (he i.castSucc) K.coe_nonneg)
  · cases i using Fin.lastCases with
    | last => simpa [update,unstable] using hr
    | cast i =>
      simp only [update,unstable,Fin.lastCases_castSucc]
      refine (hh.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [Prod.dist_eq,max_le_iff]
      exact ⟨he i.castSucc,(le_max_right _ _).trans (he i.succ)⟩

/-- A unique C² family of solutions for every length, including length
zero. The Lipschitz estimate does not deteriorate as n increases. -/
theorem boundary_solve [CompleteSpace S] [CompleteSpace U]
    (n : ℕ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hk : K < 1) (lg : LipschitzWith K g) (lh : LipschitzWith K h) :
    ∃ W : S × U → Path n S U, ContDiff ℝ 2 W ∧
      (∀ z w, W z = w ↔ Solution g h z w) ∧
      ∀ z t, (1-(K:ℝ)) * dist (W z) (W t) ≤ dist z t := by
  obtain ⟨G,hG,hsol,hLip⟩ := inverse_contraction (update n g h) (update_smooth n hg hh)
    ⟨hk,update_lip n lg lh⟩
  exact ⟨G ∘ endpoints n,hG.comp (endpoints_smooth _),
    fun z w => (hsol _ _).trans (solution_iff z w).symm,
    fun z t => (hLip _ _).trans (endpoints_dist n z t)⟩

#print axioms boundary_solve
end Closing.Saddle

