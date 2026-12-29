module

public import ClosingVerification.SaddleSmooth
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
/-! The first and second variations depend only on three consecutive
entries. At zero the preceding entry is the boundary datum (p,0). -/
noncomputable section
namespace Closing.Saddle.Gap
open Local ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 950000
variable {S U E : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedAddCommGroup E] [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ E]

abbrev Triple (F : Type*) := F × F × F
abbrev Lin (P F : Type*) [NormedAddCommGroup P] [NormedAddCommGroup F]
    [NormedSpace ℝ P] [NormedSpace ℝ F] := P →L[ℝ] F

def join3 (Z : Triple (Lin S E)) : Lin S (Triple E) :=
  Z.1.prod (Z.2.1.prod Z.2.2)

theorem join3_smooth : ContDiff ℝ 1 (join3 (S := S) (E := E)) := by
  let a : (Lin S E × Lin S E) ≃L[ℝ] Lin S (E × E) := prodL ℝ
  let b : (Lin S E × Lin S (E × E)) ≃L[ℝ] Lin S (Triple E) := prodL ℝ
  exact b.contDiff.comp (contDiff_fst.prodMk (a.contDiff.comp contDiff_snd))

def jet (F : Triple E → E) (q : Triple E × Triple (Lin S E)) : Lin S E :=
  (fderiv ℝ F q.1).comp (join3 q.2)

theorem jet_smooth {F : Triple E → E} (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (jet (S := S) F) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_comp
    (join3_smooth.comp contDiff_snd)

theorem affine_deriv (p : S) (z : E) (V : Lin S E) :
    HasFDerivAt (fun t => z + V (t-p)) V p := by
  simpa [Function.comp_def] using (V.hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)).const_add z

variable {s : ℝ} {K : ℝ≥0} {g : S × U → S} {h : (S × U) × U → U}

def row (g : S × U → S) (h : (S × U) × U → U) (i : ℕ)
    (q : Triple (S × U)) : S × U :=
  (if i = 0 then q.1.1 else g q.1, h (q.2.1,q.2.2.2))

theorem row_smooth (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (i : ℕ) :
    ContDiff ℝ 2 (row g h i) := by
  unfold row
  apply ContDiff.prodMk
  · by_cases hi : i = 0
    · simp only [hi,ite_true]; exact contDiff_fst.fst
    · simp only [hi, ite_false]; exact hg.comp contDiff_fst
  · exact hh.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)

def three (x : E) (X : ℕ → E) (i : ℕ) : Triple E :=
  (if i = 0 then x else X (i-1),X i,X (i+1))

def initV : Lin S (S × U) := (ContinuousLinearMap.id ℝ S).prod 0
def tripleV (Z : ℕ → Lin S (S × U)) (i : ℕ) := three initV Z i

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem row_eq (p : S) (X : ℕ → S × U) (i : ℕ) :
    recurrence g h p X i = row g h i (three (p,0) X i) := by
  cases i <;> simp [recurrence,sStep,row,three]

theorem take_deriv {x : S → E} {X : S → ℕ → E} {v : Lin S E}
    {Z : ℕ → Lin S E} {p : S} (hx : HasFDerivAt x v p)
    (hX : ∀ i, HasFDerivAt (fun t => X t i) (Z i) p) (i : ℕ) :
    HasFDerivAt (fun t => three (x t) (X t) i) (join3 (three v Z i)) p := by
  unfold three join3
  by_cases hi : i = 0
  · simp only [hi,ite_true]; exact hx.prodMk ((hX 0).prodMk (hX 1))
  · simp only [hi, ite_false]; exact (hX _).prodMk ((hX _).prodMk (hX _))

omit [NormedSpace ℝ S] [NormedSpace ℝ E] in
theorem take_cont {x : S → E} {X : S → ℕ → E}
    (hx : Continuous x) (hX : ∀ i, Continuous (fun t => X t i)) (i : ℕ) :
    Continuous (fun t => three (x t) (X t) i) := by
  unfold three
  by_cases hi : i = 0
  · simp only [hi,ite_true]; exact hx.prodMk ((hX 0).prodMk (hX 1))
  · simp only [hi, ite_false]; exact (hX _).prodMk ((hX _).prodMk (hX _))

variable [CompleteSpace S] [CompleteSpace U] (a : Gap s K g h)

def firstJet (p : S) (Z : ℕ → Lin S (S × U)) (i : ℕ) :=
  jet (row g h i) (three (p,0) (a.path p) i,tripleV Z i)

def secondJet (p : S) (Z : ℕ → Lin S (S × U))
    (Y : ℕ → Lin S (Lin S (S × U))) (i : ℕ) :=
  (fderiv ℝ (jet (S := S) (row g h i)) (three (p,0) (a.path p) i,tripleV Z i)).comp
    ((join3 (tripleV Z i)).prod (join3 (three 0 Y i)))

omit [CompleteSpace S] [CompleteSpace U] in
theorem data_deriv (p : S) : HasFDerivAt (fun t : S => (t,(0:U))) initV p :=
  (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)

theorem firstJet_deriv (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (p : S) (Z : ℕ → Lin S (S × U)) (i : ℕ) :
    HasFDerivAt (fun t => recurrence g h t (fun j => a.path p j + Z j (t-p)) i)
      (a.firstJet p Z i) p := by
  simp only [row_eq]
  have hx := take_deriv (X := fun t j => a.path p j + Z j (t-p)) (Z := Z)
    (data_deriv p) (fun j => affine_deriv p _ _) i
  have ht := (((row_smooth hg hh i).differentiable (by norm_num) _).hasFDerivAt.comp p hx)
  simp only [sub_self,map_zero,add_zero] at ht
  exact ht

theorem secondJet_deriv (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (V : S → ℕ → Lin S (S × U))
    (hv : ∀ p i, HasFDerivAt (fun t => a.path t i) (V p i) p)
    (p : S) (Y : ℕ → Lin S (Lin S (S × U))) (i : ℕ) :
    HasFDerivAt (fun t => a.firstJet t (fun j => V p j + Y j (t-p)) i)
      (a.secondJet p (V p) Y i) p := by
  have hx := take_deriv (X := a.path) (Z := V p) (data_deriv p) (hv p) i
  have hy := take_deriv (X := fun t j => V p j + Y j (t-p)) (Z := Y)
    (hasFDerivAt_const (𝕜 := ℝ) (initV (S := S) (U := U)) p) (fun j => affine_deriv p _ _) i
  have ht := (((jet_smooth (S := S) (row_smooth hg hh i)).differentiable
    (by norm_num) _).hasFDerivAt.comp p (hx.prodMk hy))
  simp only [sub_self,map_zero,add_zero] at ht
  exact ht

theorem secondJet_cont (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (V : S → ℕ → Lin S (S × U)) (hv : ∀ i, Continuous (fun p => V p i))
    (p : S) (Y : ℕ → Lin S (Lin S (S × U))) (i : ℕ) :
    ContinuousAt (fun t => a.secondJet t (V t) Y i) p := by
  have hc (j : ℕ) : Continuous (fun t => a.path t j) := by
    have hs := a.pos
    have hl : LipschitzWith ⟨s^j,by positivity⟩ (fun t => a.path t j) :=
      lipschitzWith_iff_dist_le_mul.mpr fun t z => by
        rw [dist_eq_norm,dist_eq_norm]
        change ‖a.path t j - a.path z j‖ ≤ s^j * ‖t-z‖
        simpa using a.path_lip z t j
    exact hl.continuous
  have hx := take_cont (X := a.path) (continuous_id.prodMk (continuous_const (y := (0:U)))) hc i
  have hv' : Continuous (fun t => tripleV (V t) i) := take_cont (X := V) continuous_const hv i
  have ht := (jet_smooth (S := S) (row_smooth hg hh i)).continuous_fderiv (by norm_num)
  have hj := join3_smooth.continuous.comp hv'
  have hj' : Continuous (fun t => (join3 (tripleV (V t) i)).prod (join3 (three 0 Y i))) := by
    let b : (Lin S (Triple (S × U)) × Lin S (Triple (Lin S (S × U)))) ≃L[ℝ]
        Lin S (Triple (S × U) × Triple (Lin S (S × U))) := prodL ℝ
    exact b.continuous.comp (hj.prodMk continuous_const)
  exact ((ht.comp (hx.prodMk hv')).clm_comp hj').continuousAt
end Closing.Saddle.Gap

