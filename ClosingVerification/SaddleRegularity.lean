module

public import ClosingVerification.SaddleLocal

@[expose] public section
/-! A coordinatewise C² theorem for the infinite forward graph. The
two variational systems need not act on the same weighted space. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal BoundedContinuousFunction

namespace Local
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_coord {X : P → ℕ → E} {V : P → ℕ → P →L[ℝ] E}
    {W : P → ℕ → P →L[ℝ] P →L[ℝ] E}
    {H : Operator P E} {J : Operator P (P →L[ℝ] E)}
    {L : Operator P (P →L[ℝ] P →L[ℝ] E)}
    {w v : ℕ → ℝ} {k k' k'' C D : ℝ}
    (eH : Estimate H w k) (eJ : Estimate J v k') (eL : Estimate L v k'')
    (sol : ∀ p i, X p i = H p (X p) i)
    (solV : ∀ p i, V p i = J p (V p) i)
    (solW : ∀ p i, W p i = L p (W p) i)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (lip : ∀ p t i, ‖X t i - X p i‖ ≤ w i * C * ‖t-p‖)
    (bound : ∀ p i, ‖V p i‖ ≤ w i * C)
    (lipV : ∀ p t i, ‖V t i - V p i‖ ≤ v i * D * ‖t-p‖)
    (boundW : ∀ p i, ‖W p i‖ ≤ v i * D)
    (lin : ∀ p i, HasFDerivAt (fun t => H t (affine X V p t) i) (V p i) p)
    (linV : ∀ p i, HasFDerivAt (fun t => J t (affine V W p t) i) (W p i) p)
    (contW : ∀ p i, ContinuousAt (fun t => L t (W p) i) p) (i : ℕ) :
    ContDiff ℝ 2 (fun p => X p i) := by
  have h₁ (p) := derivative_coord eH sol hc lip bound lin p i
  have h₂ (p) := derivative_coord eJ solV hd lipV boundW linV p i
  have h₃ := continuous_coord eL solW hd boundW contW i
  refine (contDiff_succ_iff_fderiv (n:=1)).mpr
    ⟨fun p => (h₁ p).differentiableAt,fun h => by simp at h,?_⟩
  rw [show fderiv ℝ (fun p => X p i) = fun p => V p i from funext fun p => (h₁ p).fderiv]
  refine contDiff_one_iff_fderiv.mpr ⟨fun p => (h₂ p).differentiableAt,?_⟩
  rw [show fderiv ℝ (fun p => V p i) = fun p => W p i from funext fun p => (h₂ p).fderiv]
  exact h₃

end Local

open Local
namespace Gap
variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {s : ℝ} {K : ℝ≥0} {g : S × U → S} {h : (S × U) × U → U}

def sStep (g : S × U → S) (z : S) (P : ℕ → S × U) : ℕ → S
  | 0 => z
  | i+1 => g (P i)

def recurrence (g : S × U → S) (h : (S × U) × U → U) : Operator S (S × U) :=
  fun z P i => (sStep g z P i,h (P i,(P (i+1)).2))

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem estimate (a : Gap s K g h) :
    Estimate (recurrence g h) (fun i => s^i) K := by
  have hs := a.pos
  refine ⟨fun _ => by positivity,K.coe_nonneg,a.lt,?_⟩
  intro z X Y i R hR hXY
  have hb (j : ℕ) (hj : j ≤ i+1) : dist (X j) (Y j) ≤ s^j * R := by
    rw [dist_eq_norm]
    exact hXY j hj
  rw [← dist_eq_norm,recurrence,recurrence,Prod.dist_eq,max_le_iff]
  constructor
  · cases i with
    | zero => simp only [sStep,dist_self]; positivity
    | succ i =>
      refine (a.stable _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (hb i (by omega))
        (show 0 ≤ (K:ℝ)*s by positivity)).trans_eq (by ring)
  · have hn : dist (X (i+1)).2 (Y (i+1)).2 / s ≤ s^i * R := by
      rw [div_le_iff₀ hs]
      have ht := hb (i+1) le_rfl
      rw [Prod.dist_eq,max_le_iff] at ht
      exact ht.2.trans_eq (by ring)
    exact (a.unstable _ _ _ _).trans ((mul_le_mul_of_nonneg_left
      (max_le (hb i (by omega)) hn) K.coe_nonneg).trans_eq (by ring))

variable [CompleteSpace S] [CompleteSpace U]

def path (a : Gap s K g h) (z : S) := up s (a.trajectory z)

theorem path_eq (a : Gap s K g h) (z : S) (i : ℕ) :
    a.path z i = recurrence g h z (a.path z) i := by
  have hh := (a.spec z (a.path z)).mp rfl
  exact Prod.ext (by cases i with
    | zero => exact hh.1
    | succ i => exact (hh.2.1 i).1) (hh.2.1 i).2

theorem path_lip (a : Gap s K g h) (t z : S) (i : ℕ) :
    ‖a.path z i - a.path t i‖ ≤ s^i * 1 * ‖z-t‖ := by
  let X := a.trajectory z
  let Y := a.trajectory t
  have hz : a.op z X = X := (a.contract z).fixedPoint_isFixedPt
  have ht : a.op t Y = Y := (a.contract t).fixedPoint_isFixedPt
  have hb : dist X Y ≤ max (dist z t) (K * dist X Y) := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro j
    calc
      _ = dist (a.op z X j) (a.op t Y j) := by rw [hz,ht]
      _ ≤ _ := a.step_dist z t X Y j
  have hxy : dist X Y ≤ dist z t := by
    rcases le_max_iff.mp hb with h'|h'
    · exact h'
    · by_contra! hgt
      exact (mul_lt_of_lt_one_left (dist_nonneg.trans_lt hgt)
        (show (K:ℝ) < 1 from a.lt)).not_ge h'
  have hs := a.pos
  change ‖s^i • X i - s^i • Y i‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_one,
    ← dist_eq_norm,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.dist_coe_le_dist i).trans hxy)
    (by positivity)

theorem graph_contDiff {V : S → ℕ → S →L[ℝ] S × U}
    {W : S → ℕ → S →L[ℝ] S →L[ℝ] S × U}
    {J : Operator S (S →L[ℝ] S × U)} {L : Operator S (S →L[ℝ] S →L[ℝ] S × U)}
    {v : ℕ → ℝ} {k' k'' D : ℝ}
    (a : Gap s K g h) (eJ : Estimate J v k') (eL : Estimate L v k'')
    (solV : ∀ p i, V p i = J p (V p) i)
    (solW : ∀ p i, W p i = L p (W p) i)
    (hd : 0 ≤ D)
    (bound : ∀ p i, ‖V p i‖ ≤ s^i * 1)
    (lipV : ∀ p t i, ‖V t i - V p i‖ ≤ v i * D * ‖t-p‖)
    (boundW : ∀ p i, ‖W p i‖ ≤ v i * D)
    (lin : ∀ p i, HasFDerivAt (fun t => recurrence g h t (affine a.path V p t) i) (V p i) p)
    (linV : ∀ p i, HasFDerivAt (fun t => J t (affine V W p t) i) (W p i) p)
    (contW : ∀ p i, ContinuousAt (fun t => L t (W p) i) p) :
    ContDiff ℝ 2 a.graph := by
  have he : a.graph = fun z => (a.path z 0).2 := by funext z; simp [graph,path,up]
  rw [he]
  exact (contDiff_coord a.estimate eJ eL a.path_eq solV solW zero_le_one hd
    a.path_lip bound lipV boundW lin linV contW 0).snd

#print axioms graph_contDiff
end Gap
end Closing.Saddle

