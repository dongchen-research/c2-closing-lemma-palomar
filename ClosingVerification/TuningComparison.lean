module

public import ClosingVerification.TuningMatch
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Quantitative comparison of a matched link with the scalar chain. -/
noncomputable section
namespace Closing.LinkRound
variable {S U A B : Type*}
variable [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
variable [MetricSpace A] [MetricSpace B]

def endData (q δ : ℝ) (z : Triple S U) : Triple S U :=
  (q * z.1, δ • z.2.1, δ • z.2.2)

theorem endData_dist {q δ : ℝ} (hδ : 0 ≤ δ) (hq : δ ≤ q) (z t : Triple S U) :
    dist (endData q δ z) (endData q δ t) ≤ q * dist z t := by
  have hq' := hδ.trans hq
  simp only [endData, Prod.dist_eq]
  simp only [dist_eq_norm, ← smul_sub, ← mul_sub, norm_smul,
    norm_mul,Real.norm_eq_abs,abs_of_nonneg hq',abs_of_nonneg hδ]
  rw [max_le_iff,max_le_iff]
  refine ⟨mul_le_mul_of_nonneg_left (le_max_left _ _) hq', ?_, ?_⟩
  · exact mul_le_mul hq ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _) hq'
  · exact mul_le_mul hq ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _) hq'

namespace Data

variable {d : Data S U A B} {z t : Triple S U} {x y : Inside S U}

theorem Bounds.sublink_half {q δ : ℝ} (hδ : 0 ≤ δ) (hq : δ ≤ q) (hq' : q ≤ 1/12)
    (h : d.Bounds) (hx : x ∈ d.domain (endData q δ z)) (hy : y ∈ d.domain (endData q δ t))
    (fx : d.H (endData q δ z) x = x) (fy : d.H (endData q δ t) y = y) (i : Fin 4) :
    dist (arg (endData q δ z) x i) (arg (endData q δ t) y i) ≤ 1/2 * dist z t := by
  have hb := endData_dist hδ hq z t
  have hq'' := mul_le_mul_of_nonneg_right hq' (dist_nonneg (x := z) (y := t))
  exact (h.sublink hx hy fx fy i).trans (by linarith)

def scalar (d : Data S U A B) (j : Fin 4) (w : ℝ) := d.F j (w,0,0)

def nominal (S U : Type*) [Zero S] [Zero U] (X : Fin 4 → ℝ) : Inside S U :=
  fun i => (X i.succ,0,0)

def normalize (p t : ℝ) := 1 - (1-t)/p

/-- Nominal scalar solution and comparison errors. The scalar slopes are
needed here only between nominal and perturbed inputs at the comparison
chain. The two outer fast arguments can be nonzero. -/
structure Comparison (d : Data S U A B) (z : Triple S U) (X : Fin 4 → ℝ)
    (f : Fin 3 → ℝ → ℝ) (η ε : ℝ) : Prop where
  init : X 0 = z.1
  step : ∀ i : Fin 3, X i.succ = f i (d.scalar i.castSucc (X i.castSucc))
  ends : ∀ j, dist (d.F j (arg z (nominal S U X) j)) (d.scalar j (X j)) ≤ η
  slopes : ∀ i : Fin 3,
    dist (f i (d.input z (nominal S U X) i).1) (f i (d.scalar i.castSucc (X i.castSucc))) ≤
      5/4 * dist (d.input z (nominal S U X) i).1 (d.scalar i.castSucc (X i.castSucc))
  cells : ∀ i : Fin 3, dist (d.H z (nominal S U X) i)
    (f i (d.input z (nominal S U X) i).1,0,0) ≤ ε

variable {X : Fin 4 → ℝ} {f : Fin 3 → ℝ → ℝ} {η ε p : ℝ}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [MetricSpace A] [MetricSpace B] in
theorem Comparison.residual (h : d.Comparison z X f η ε)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    dist (d.H z (nominal S U X)) (nominal S U X) ≤ ε + 5/4 * η := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [Pi.sub_apply,← dist_eq_norm]
  apply (dist_triangle _ (f i (d.input z (nominal S U X) i).1,(0:S),(0:U)) _).trans
  apply add_le_add (h.cells i)
  change dist (_,_,_) (X i.succ,(0:S),(0:U)) ≤ _
  rw [h.step i,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact (h.slopes i).trans (mul_le_mul_of_nonneg_left (h.ends i.castSucc) (by norm_num))

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
private theorem output_change (h : d.Bounds) (hx : x ∈ d.domain z) (hy : y ∈ d.domain z)
    (j : Fin 4) : dist (d.F j (arg z x j)) (d.F j (arg z y j)) ≤ 2 * dist x y := by
  have hm := arg_le z z x y j
  rw [dist_self,max_eq_right dist_nonneg] at hm
  have ha := hm
  rw [Prod.dist_eq,max_le_iff] at ha
  exact (h.old j _ (hx.1 j) _ (hy.1 j)).1.trans
    (by linarith [ha.1,dist_nonneg (x := x) (y := y)])

theorem Comparison.transfer (h : d.Comparison z X f η ε) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hd : d.Bounds) (hc : nominal S U X ∈ d.domain z) (hx : x ∈ d.domain z)
    (fx : d.H z x = x) (hp : 0 < p) :
    |normalize p (d.F 3 (arg z x 3)) - normalize p (d.scalar 3 (X 3))| ≤
      (64*ε+81*η)/p := by
  have hr := (hd.rows z).residual hx hc fx
  have hh := h.residual hη hε
  have ht := (dist_triangle _ _ _).trans (add_le_add (output_change hd hx hc 3) (h.ends 3))
  have hdist : dist (d.F 3 (arg z x 3)) (d.scalar 3 (X 3)) ≤ 64*ε + 81*η := by
    linarith
  have hn (a b : ℝ) : normalize p a - normalize p b = (a-b)/p := by unfold normalize; ring
  rw [hn,abs_div,abs_of_pos hp,← Real.dist_eq]
  exact div_le_div_of_nonneg_right hdist hp.le

/-- Uniform comparison and existence of the four-link solve on the specified
branch. The residual threshold and admissibility margin are explicit. -/
theorem compose [CompleteSpace S] [CompleteSpace U]
    (h : d.Comparison z X f η ε) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hd : d.Bounds)
    (margin : Metric.closedBall (nominal S U X) (32*(ε+5/4*η)) ⊆ d.domain z)
    (hp : 0 < p) :
    ∃ x ∈ d.domain z, d.H z x = x ∧ dist x (nominal S U X) ≤ 32*(ε+5/4*η) ∧
      |normalize p (d.F 3 (arg z x 3)) - normalize p (d.scalar 3 (X 3))| ≤
        (64*ε+81*η)/p ∧ ∀ y ∈ d.domain z, d.H z y = y → y = x := by
  have hR : 0 ≤ 8*(ε+5/4*η) := by positivity
  have hm : Metric.closedBall (nominal S U X) (4*(8*(ε+5/4*η))) ⊆ d.domain z := by
    rw [show 4*(8*(ε+5/4*η)) = 32*(ε+5/4*η) by ring]
    exact margin
  have he := h.residual hη hε
  obtain ⟨w,hw,hw',hr,hu⟩ := match_unique hd z _ hR hm (by linarith)
  exact ⟨w,hw,hw',by linarith,h.transfer hη hε hd (margin (Metric.mem_closedBall_self
    (by positivity))) hw hw' hp,hu⟩

#print axioms compose
#print axioms Bounds.sublink_half
end Data
end Closing.LinkRound

