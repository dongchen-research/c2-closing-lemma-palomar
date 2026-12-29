module

public import ClosingVerification.PerturbRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Convert the estimates of the low arc in interval coordinates to
two-jet estimates in the coordinates of the actual matching problem. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Tuning
set_option maxHeartbeats 1300000
variable {r s τ C H B p q t η ε K M a : ℝ} {i : Fin 3} {j : Fin 4} {f : Perturb.Arcs}

def chartRange (r τ : ℝ) (i : Fin 3) (j : Fin 4) :=
  {y : ℝ | |unchart r i y - digit j| ≤ τ}

theorem chartRange_convex (r τ : ℝ) (i : Fin 3) (j : Fin 4) : Convex ℝ (chartRange r τ i j) := by
  intro x hx y hy a b ha hb hab
  change |unchart r i x-digit j| ≤ τ at hx
  change |unchart r i y-digit j| ≤ τ at hy
  change |unchart r i (a*x+b*y)-digit j| ≤ τ
  have hu : unchart r i (a*x+b*y)-digit j =
      a*(unchart r i x-digit j)+b*(unchart r i y-digit j) := by
    rw [show b = 1-a by linarith]
    unfold unchart
    ring
  rw [hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])

def Branch (r τ : ℝ) (i : Fin 3) (j : Fin 4) (w : Arguments) : Prop :=
  w.1 ∈ chartRange r τ i j ∧ ‖w.2‖ ≤ 8

def physical (r : ℝ) (f : Arcs) (i : Fin 3) (j : Fin 4) :=
  Tuning.chart r i.succ ∘ f i j ∘ unchart r i

def comparison (r : ℝ) (f : Arcs) (i : Fin 3) (j : Fin 4) (x : Arguments) : Ends :=
  (physical r f i j x.1,0,0)

structure Estimate (r τ ε : ℝ) (f : Arcs) (i : Fin 3) (j : Fin 4)
    (g : Arguments → Ends) : Prop where
  smooth : ∀ w, Branch r τ i j w → ContDiffAt ℝ 2 g w
  jets : ∀ w, Branch r τ i j w → Nominal.Cell.JetNear ε g (comparison r f i j) w

theorem branch_convex (r τ : ℝ) (i : Fin 3) (j : Fin 4) :
    Convex ℝ {w | Branch r τ i j w} := by
  have he : {w | Branch r τ i j w} =
      chartRange r τ i j ×ˢ (Metric.closedBall 0 8 : Set (Left × Right)) := by
    ext w
    simp [Branch,chartRange,Metric.mem_closedBall]
  rw [he]
  exact (chartRange_convex r τ i j).prod (convex_closedBall _ _)

theorem comparison_slope (hr : 0 < r) (h : Low s τ C H B f) {y : ℝ} (hy : y ∈ chartRange r τ i j) :
    DifferentiableAt ℝ (physical r f i j) y ∧ ‖deriv (physical r f i j) y‖ ≤ 6/5 := by
  have hu : HasDerivAt (unchart r i) (1/(r*width i.castSucc)) y :=
    ((hasDerivAt_id' y).sub_const _).div_const _
  obtain ⟨hd,ht⟩ := h.wide i j (unchart r i y) hy
  have hp := hd.differentiableAt (by decide)
  have hv := (chart_deriv r i.succ (f i j (unchart r i y))).comp y
    (hp.hasDerivAt.comp y hu)
  have ha := (width_bounds i.castSucc).1
  have hb := (width_bounds i.succ).1
  have hw : 0 < width i.castSucc := by linarith
  have hw' : 0 < width i.succ := by linarith
  refine ⟨hv.differentiableAt,?_⟩
  change ‖deriv (Tuning.chart r i.succ ∘ f i j ∘ unchart r i) y‖ ≤ _
  rw [hv.deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hr hw'),abs_mul,
    abs_of_pos (div_pos one_pos (mul_pos hr hw))]
  calc
    _ ≤ r*width i.succ*(21/20*(1/(r*width i.castSucc))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith [(width_bounds i.succ).2]

theorem comparison_smooth (hr : 0 < r) (h : Low s τ C H B f) (w : Arguments) (hw : Branch r τ i j w) :
    DifferentiableAt ℝ (comparison r f i j) w :=
  (((comparison_slope hr h (i := i) (j := j) (y := w.1) hw.1).1).comp w
    differentiableAt_fst).prodMk (differentiableAt_const _)

theorem comparison_dist (hr : 0 < r) (h : Low s τ C H B f) {x y : Arguments}
    (hx : Branch r τ i j x) (hy : Branch r τ i j y) :
    dist (comparison r f i j x) (comparison r f i j y) ≤ 6/5 * dist x.1 y.1 := by
  have hg (t : ℝ) (ht : t ∈ chartRange r τ i j) := comparison_slope hr h ht
  have he := (chartRange_convex r τ i j).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2)
    (show y.1 ∈ chartRange r τ i j from hy.1) (show x.1 ∈ chartRange r τ i j from hx.1)
  unfold comparison
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,dist_eq_norm]
  exact he

theorem physical_curve (hr : 0 < r) (hB : 0 ≤ B) (hs : H*s ≤ τ)
    (h : Low s τ C H B f) (i : Fin 3) (j : Fin 4) (y : ℝ)
    (hy : |unchart r i y-digit j| < H*s) :
    |deriv (deriv (physical r f i j)) y| ≤ 2*B*s^2/r := by
  let P := f i j
  let g := unchart r i
  let L := r*width i.castSucc
  let R := r*width i.succ
  have hg (t : ℝ) : HasDerivAt g (1/L) t :=
    ((hasDerivAt_id' t).sub_const _).div_const _
  have hm : ∀ᶠ u in 𝓝 y, |g u-digit j| < H*s :=
    ((hg y).continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds hy)
  have he : deriv (physical r f i j) =ᶠ[𝓝 y]
      fun u => R * ((deriv (f i j) ∘ unchart r i) u * (1/L)) := by
    filter_upwards [hm] with t ht
    have hd : DifferentiableAt ℝ P (g t) := (h.wide i j _ (ht.le.trans hs)).1.differentiableAt (by decide)
    exact ((chart_deriv r i.succ _).comp t (hd.hasDerivAt.comp t (hg t))).deriv
  have h₂ := (h.tight i j _ hy.le).2.2
  have hu := (h.wide i j _ (hy.le.trans hs)).1
  have h₁ : DifferentiableAt ℝ (deriv (f i j)) (g y) := by
    have h₃ := (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (h₃.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) _)).differentiableAt
  have hd := (((h₁.hasDerivAt.comp y (hg y)).mul_const (1/L)).const_mul R)
  rw [he.deriv_eq,hd.deriv]
  have hw : 0 < width i.castSucc := by linarith [(width_bounds i.castSucc).1]
  have hw' : 0 < width i.succ := by linarith [(width_bounds i.succ).1]
  have hL : 0 < L := mul_pos hr hw
  have hR : 0 < R := mul_pos hr hw'
  have hh : 1/L ≤ 1/r := one_div_le_one_div_of_le hr
    (le_mul_of_one_le_right hr.le (width_bounds _).1)
  have hh' : R ≤ 2*r := by
    unfold R
    nlinarith [(width_bounds i.succ).2]
  rw [abs_mul,abs_of_pos hR,abs_mul,abs_mul,abs_of_pos (div_pos one_pos hL)]
  exact (mul_le_mul hh' (mul_le_mul (mul_le_mul h₂ hh (by positivity) (by positivity))
    hh (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq
      (by field_simp)

theorem Estimate.dist_cell (hr : 0 < r) (h : Low s τ C H B f) {g : Arguments → Ends}
    (he : Estimate r τ ε f i j g)  {x y : Arguments} (hx : Branch r τ i j x)
    (hy : Branch r τ i j y) :
    dist (g x) (g y) ≤ 6/5 * dist x.1 y.1 + ε*dist x y := by
  let F := comparison r f i j
  have hd (w : Arguments) (hw : Branch r τ i j w) : DifferentiableAt ℝ g w :=
    (he.smooth w hw).differentiableAt (by decide)
  have hf (w : Arguments) (hw : Branch r τ i j w) : DifferentiableAt ℝ F w :=
    comparison_smooth hr h w hw
  have hj (w : Arguments) (hw : Branch r τ i j w) : ‖fderiv ℝ (g-F) w‖ ≤ ε := by
    rw [fderiv_sub (hd w hw) (hf w hw),← dist_eq_norm]
    exact (he.jets w hw).2.1.le
  have hm := (branch_convex r τ i j).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hd w hw).sub (hf w hw)) hj
    (show y ∈ {w | Branch r τ i j w} from hy) hx
  have hl : dist (F x) (F y) ≤ 6/5 * dist x.1 y.1 := comparison_dist hr h hx hy
  rw [dist_eq_norm] at hl ⊢
  rw [dist_eq_norm x y]
  rw [show g x - g y = (F x-F y) + ((g-F) x - (g-F) y) by
    simp only [Pi.sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add hl hm)

private theorem scalar_hessian {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ‖second f x‖ ≤ |deriv (deriv f) x| := by
  have hh := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have he := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)
  have h₀ : deriv (deriv f) x = second f x 1 1 := by
    change fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 = _
    rw [he.fderiv]
    simp [second]
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h₁ : second f x v w = v • w • second f x 1 1 := by
    have e : second f x (v • (1:ℝ)) (w • (1:ℝ)) = v • w • second f x 1 1 := by
      rw [map_smul (second f x) v, map_smul (v • second f x 1) w]
      change w • v • second f x 1 1 = _
      exact smul_comm w v _
    simpa using e
  rw [h₁,← h₀,norm_smul,norm_smul,Real.norm_eq_abs (deriv (deriv f) x)]
  exact le_of_eq (by ring)

theorem Estimate.pass (hr : 0 < r) (h : Low s τ C H B f) {g : Arguments → Ends}
    (he : Estimate r τ ε f i j g) (hs : ε ≤ 1/256) {x y : Arguments}
    (hx : Branch r τ i j x) (hy : Branch r τ i j y) :
    dist (g x) (g y) ≤ 5/4 * dist x.1 y.1 +
      1/256 * max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2) := by
  apply (he.dist_cell hr h hx hy).trans
  have hh := mul_le_mul_of_nonneg_right hs (dist_nonneg (x := x) (y := y))
  rw [Prod.dist_eq,Prod.dist_eq] at hh
  have hm := max_le_add_of_nonneg (dist_nonneg (x := x.1) (y := y.1))
    (dist_nonneg (x := x.2) (y := y.2))
  rw [Prod.dist_eq] at hm
  rw [Prod.dist_eq,Prod.dist_eq]
  linarith only [hh,hm,dist_nonneg (x := x.1) (y := y.1)]

theorem Estimate.jet (hr : 0 < r) (h : Low s τ C H B f) {g : Arguments → Ends}
    (he : Estimate r τ ε f i j g) (hε : 0 ≤ ε) (hε' : ε ≤ 1/256)
    (hB : 0 ≤ B) (hs : H*s ≤ τ) (hM : 2*B*s^2/r ≤ M)
    {x : Arguments} (hx : Branch r τ i j x) (hy : |unchart r i x.1-digit j| < H*s) :
    LinkRound.Data.CellJet g x M ε := by
  have hf : ContDiffAt ℝ 2 (physical r f i j) x.1 := by
    have h₀ : ContDiffAt ℝ 2 (unchart r i) x.1 := by unfold unchart; fun_prop
    have h₁ := (h.wide i j _ hx.1).1
    have h₂ : ContDiff ℝ 2 (Tuning.chart r i.succ) := by unfold Tuning.chart; fun_prop
    exact h₂.contDiffAt.comp _ (h₁.comp _ h₀)
  have hk := (physical_curve hr hB hs h i j x.1 hy).trans hM
  have hc := he.smooth x hx
  have hj := he.jets x hx
  have ht := (comparison_slope hr h (i := i) (j := j) (y := x.1) hx.1).2
  rw [Real.norm_eq_abs] at ht
  have hd : ContDiffAt ℝ 2 (comparison r f i j) x :=
    (hf.comp x contDiffAt_fst).prodMk contDiffAt_const
  apply LinkRound.Data.CellJet.of_comparison hc hf hε
    (by linarith) (by linarith) ((scalar_hessian hf).trans hk)
  · change ‖fderiv ℝ (g-comparison r f i j) x‖ ≤ _
    rw [fderiv_sub (hc.differentiableAt (by decide)) (hd.differentiableAt (by decide)),
      ← dist_eq_norm]
    exact hj.2.1.le
  · change ‖second (g-comparison r f i j) x‖ ≤ _
    rw [second_sub hc hd,← dist_eq_norm]
    exact hj.2.2.le

#print axioms Estimate.jet
#print axioms Estimate.pass
end Closing.Fold.Perturb

