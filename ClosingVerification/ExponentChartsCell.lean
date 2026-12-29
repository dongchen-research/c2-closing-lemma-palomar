module

public import ClosingVerification.ExponentChartsMark
public import ClosingVerification.ExponentCones

@[expose] public section
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}

theorem coord_passage {n : ℕ} {x y : Ends}
    (hp : m.Passage p n (readMark m.r (s^4) t x) (readMark m.r (s^4) t y)) :
    fderiv ℝ (coord m.r (s^4) t (m.member p).stage.map (Unfold.gap n)) x =
    fderiv ℝ (unreadMark m.r (s^4) t ∘ m.legReturn p n ∘ readMark m.r (s^4) t) x := by
  let A := readMark m.r (s^4) t
  let B := unreadMark m.r (s^4) t
  let F := m.legReturn p n
  let G := recover true ∘ (m.member p).stage.map^[Unfold.gap n] ∘ chart true
  have ha : DifferentiableAt ℝ A x := (read_smooth _ _ _).differentiable (by simp) _
  have hb : Differentiable ℝ B := (unread_smooth _ _ _).differentiable (by simp)
  have hf : DifferentiableAt ℝ F (A x) := (m.passage_lift p hp).diff
  have hg : DifferentiableAt ℝ G (A x) := (m.passage_lift p hp).deriv.differentiableAt
  have he : G (A x) = F (A x) := by
    change recover true ((m.member p).stage.map^[Unfold.gap n] (chart true (readMark m.r (s^4) t x))) = _
    rw [(m.passage_lift p hp).lands,recover_chart]
  have hD : fderiv ℝ G (A x) = fderiv ℝ F (A x) := (m.passage_fderiv p hp).symm
  change fderiv ℝ (B ∘ G ∘ A) x = fderiv ℝ (B ∘ F ∘ A) x
  rw [fderiv_comp x (hb _) (hg.comp x ha), fderiv_comp x (hb _) (hf.comp x ha),
    fderiv_comp x hg ha, fderiv_comp x hf ha, Function.comp_apply, Function.comp_apply, he, hD]

open Nominal Tuning LinkRound
def initial (u : Rows.Plan m) (p : Rect s) (X : Rows.State) (n : ℕ) (i : Fin 3)
    (g : Arguments → Ends) (w : Arguments) : Ends :=
  let D := u.DR X n i.castSucc w.2.1
  ((1-p.val.1-(s^4)^n*(1-w.1))/(1+p.val.2),
    ((D.1-1)/(m.r.σ*u.t), (m.r.lam*u.t)⁻¹ • D.2), u.t^n • (g w).2.2)

def terminal (u : Rows.Plan m) (X : Rows.State) (n : ℕ) (i : Fin 3)
    (g : Arguments → Ends) (w : Arguments) : Ends :=
  let D := u.DL X n i.succ w.2.2
  ((s^4)^n*(g w).1, u.t^n • (g w).2.1,
    (m.r.σ*u.t)⁻¹ • (D.1-e), (m.r.lam*u.t)⁻¹ • D.2)

theorem branch_ud {r : ℝ} (hr : 0 < r) (i : Fin 3) (j : Fin 4) :
    UniqueDiffOn ℝ {w | OnBranch r i j w} := by
  let w : Arguments := (Tuning.chart r i.castSucc (center r j),0)
  have hs : Continuous (fun v : Arguments => |unchart r i v.1 - center r j|) := by
    unfold unchart
    fun_prop
  have hu : |unchart r i w.1 - center r j| < 4*r := by
    simp only [w,unchart_chart hr,sub_self,abs_zero]
    positivity
  have ht : ‖w.2‖ < 8 := by simp [w]
  refine uniqueDiffOn_convex (branch_convex r i j) ⟨w,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hs.continuousAt (gt_mem_nhds hu),continuous_snd.norm.continuousAt
    (gt_mem_nhds ht)] with z h k
  exact ⟨le_of_lt h,le_of_lt k⟩

end Closing.Fold.Exponent

