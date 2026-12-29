module

public import ClosingVerification.NominalJoin
public import ClosingVerification.LinkAdvance
public import ClosingVerification.Assembly
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The normalized scalar comparison of section 6. For fixed contact
arcs the passage has quartic displacement, cubic derivative error and
quadratic second derivative in the distance from the digit. The local
pieces are joined only on disjoint neighborhoods of the four digits. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.Fold.Nominal
open DigitsReal Tuning
set_option maxHeartbeats 800000
variable {Δ s r : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}

namespace Order

def Vanishes (f : Scalar) (n : ℕ) : Prop :=
  ∃ g : Scalar, ContDiffAt ℝ ∞ g 0 ∧ f =ᶠ[𝓝 0] (fun t => g t * t^n)

variable {f : Scalar} {n : ℕ}

theorem Vanishes.deriv (hf : Vanishes f (n+1)) : Vanishes (_root_.deriv f) n := by
  obtain ⟨g,hg,he⟩ := hf
  have hd : ContDiffAt ℝ ∞ (_root_.deriv g) 0 := hg.derivWithin (by simp)
  refine ⟨fun x => _root_.deriv g x * x + g x * ((n+1:ℕ) : ℝ),
    (hd.mul contDiffAt_id).add (hg.mul contDiffAt_const),?_⟩
  have h₁ := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  filter_upwards [h₁,eventually_eventually_nhds.mpr he] with t ht hnear
  have h := ((ht.differentiableAt one_ne_zero).hasDerivAt.mul
    (hasDerivAt_pow (n+1) t)).congr_of_eventuallyEq hnear
  rw [h.deriv]
  simp only [Nat.add_sub_cancel]
  ring

theorem Vanishes.estimate (hf : Vanishes f n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      DifferentiableAt ℝ f t ∧ |f t| ≤ C * |t|^n := by
  obtain ⟨g,hg,he⟩ := hf
  have h₁ := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), |g t| < |g 0|+1 :=
    hg.continuousAt.abs.eventually (gt_mem_nhds (by linarith))
  refine ⟨|g 0|+1,by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_eventually_nhds.mpr he] with t ht hb hnear
  refine ⟨((ht.differentiableAt one_ne_zero).mul (hasDerivAt_pow n t).differentiableAt).congr_of_eventuallyEq
    hnear,?_⟩
  rw [hnear.self_of_nhds,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right hb.le (by positivity)

end Order

theorem Arc.smooth_zero (a : Arc d i j) : ContDiffAt ℝ ∞ a.h 0 := by
  obtain ⟨h,_,hd,hg,_⟩ := (d.geom.ovals (i,j)).contact.2
  have h0 : (0:ℝ) ∈ Icc (-a.size) a.size := ⟨neg_nonpos.mpr a.pos.le,a.pos.le⟩
  have hc : Tendsto (fun t => (t,a.h t)) (𝓝 0) (𝓝 ((0:ℝ),0)) := by
    simpa only [ContinuousAt,id_eq,a.zero] using
      (continuousAt_id.prodMk (a.regular _ h0).continuousAt :
        ContinuousAt (fun t => (t,a.h t)) (0:ℝ))
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.eventually hg,a.graph 0 h0] with t ht hmem
  exact (ht.mp hmem).symm

theorem Arc.quartic (a : Arc d i j) : Order.Vanishes a.h 4 := by
  obtain ⟨f,hf,hf0,hfmem⟩ := (d.geom.ovals (i,j)).factor
  let J : Scalar := fun u => f u (a.h u)
  have hJ : ContDiffAt ℝ ∞ J 0 := hf.contDiffAt.comp (f := fun u => (u,a.h u)) 0
    (contDiffAt_id.prodMk a.smooth_zero)
  have hn : J 0 ≠ 0 := by simpa only [J,a.zero] using hf0
  refine ⟨fun u => 1 / J u,contDiffAt_const.div hJ hn,?_⟩
  have h0 : (0:ℝ) ∈ Icc (-a.size) a.size := ⟨neg_nonpos.mpr a.pos.le,a.pos.le⟩
  filter_upwards [a.graph _ h0,hJ.continuousAt.eventually_ne hn] with u hmem hne
  have he : a.h u * J u = u^4 := hfmem _ hmem
  rw [div_mul_eq_mul_div,one_mul,← he,mul_div_cancel_right₀ _ hne]

theorem Arc.estimates (a : Arc d i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      t ∈ Ioo (-a.size) a.size ∧ DifferentiableAt ℝ a.h t ∧
      DifferentiableAt ℝ (deriv a.h) t ∧
      |a.h t| ≤ C*|t|^4 ∧ |deriv a.h t| ≤ C*|t|^3 ∧
      |deriv (deriv a.h) t| ≤ C*|t|^2 := by
  obtain ⟨A,hA,ha⟩ := a.quartic.estimate
  obtain ⟨B,hB,hb⟩ := a.quartic.deriv.estimate
  obtain ⟨D,hD,hd⟩ := a.quartic.deriv.deriv.estimate
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [ha,hb,hd,Ioo_mem_nhds (neg_lt_zero.mpr a.pos) a.pos] with t ht hu hv hw
  exact ⟨hw,ht.1,hu.1,
    ht.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hu.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hv.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩


abbrev Arcs (d : Switch.Data Δ) := ∀ i : Fin 3, ∀ j : Fin 4, Arc d i j

def canonicalArcs (d : Switch.Data Δ) : Arcs d := fun i j => (arc_exists d i j).some

def coordOf (r : ℝ) (j : Fin 4) (w : ℝ) := w / (1-r) - digit j

def localMap (a : Arc d i j) (r : ℝ) (w : ℝ) :=
  w + (1-r) / width i.succ * a.h (coordOf r j w)

def tag (r w : ℝ) : Fin 4 := by
  classical
  exact if h : ∃ j : Fin 4, |w-center r j| < 5*r then h.choose else 0

def passages (A : Arcs d) (r : ℝ) : Passages :=
  Fin.lastCases id (fun i w => localMap (A i (tag r w)) r w)

theorem passages_last (A : Arcs d) (r : ℝ) : passages A r 3 = id := by
  change passages A r (Fin.last 3) = id
  simp only [passages,Fin.lastCases_last]

theorem digit_gap (j k : Fin 4) (h : j ≠ k) : 1/10 ≤ |digit j-digit k| := DigitsReal.digit_sep _ _ h

theorem tag_eq (hr : r < 1/200) {w : ℝ} (hw : |w-center r j| < 5*r) :
    tag r w = j := by
  classical
  have hex : ∃ j : Fin 4, |w-center r j| < 5*r := ⟨j,hw⟩
  have ht : |w-center r (tag r w)| < 5*r := by
    unfold tag
    rw [dite_eq_left hex]
    exact hex.choose_spec
  by_contra h
  have hs : 1/16 ≤ |center r (tag r w) - center r j| := by
    unfold Tuning.center
    rw [← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < 1-r)]
    exact (show 1/16 ≤ (1-r)*(1/10) by linarith).trans
      (mul_le_mul_of_nonneg_left (digit_gap _ _ h) (by linarith))
  rw [abs_lt] at hw ht
  exact (not_lt.mpr hs) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem passages_local (A : Arcs d) (i : Fin 3) (hp : 0 < r) (hr : r < 1/200)
    {w : ℝ} (hw : |w-center r j| ≤ 4*r) :
    passages A r i.castSucc =ᶠ[𝓝 w] localMap (A i j) r := by
  have hg : ∀ᶠ v in 𝓝 w, |v-center r j| < 5*r :=
    (continuous_id'.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by linarith : |w-center r j| < 5*r))
  filter_upwards [hg] with v hv
  simp only [passages,Fin.lastCases_castSucc]
  rw [tag_eq hr hv]

theorem coordOf_bound (hp : 0 < r) (hr : r < 1/200) {w : ℝ}
    (hw : |w-center r j| ≤ 4*r) : |coordOf r j w| ≤ 8*r := by
  have ho : 0 < 1-r := by linarith
  have he : coordOf r j w = (w-center r j)/(1-r) := by
    unfold coordOf Tuning.center
    rw [sub_div,mul_div_cancel_left₀ _ ho.ne']
  rw [he,abs_div,abs_of_pos ho,div_le_iff₀ ho]
  nlinarith

theorem coord_deriv (r : ℝ) (j : Fin 4) (w : ℝ) :
    HasDerivAt (coordOf r j) (1/(1-r)) w :=
  ((hasDerivAt_id' w).div_const (1-r)).sub_const _

theorem local_deriv (a : Arc d i j) (hr : r < 1/200) {w : ℝ}
    (h : DifferentiableAt ℝ a.h (coordOf r j w)) :
    HasDerivAt (localMap a r) (1+deriv a.h (coordOf r j w) / width i.succ) w := by
  have hh := (hasDerivAt_id' w).add ((h.hasDerivAt.comp w (coord_deriv r j w)).const_mul
    ((1-r) / width i.succ))
  have ho : 1-r ≠ 0 := by linarith
  have hw : 0 < width i.succ := by linarith [(width_bounds i.succ).1]
  convert hh using 1
  · rfl
  · field_simp

theorem local_second (a : Arc d i j) (hr : r < 1/200) {w : ℝ}
    (h' : DifferentiableAt ℝ (deriv a.h) (coordOf r j w))
    (hne : ∀ᶠ u in 𝓝 (coordOf r j w), DifferentiableAt ℝ a.h u) :
    HasDerivAt (deriv (localMap a r))
      ((deriv (deriv a.h) (coordOf r j w) * (1/(1-r))) / width i.succ) w := by
  apply (((h'.hasDerivAt.comp w (coord_deriv r j w)).div_const (width i.succ)).const_add
    1).congr_of_eventuallyEq
  filter_upwards [(coord_deriv r j w).continuousAt.eventually hne] with v hv
  exact (local_deriv a hr hv).deriv


/-- The constants are uniform over all twelve contacts and fixed
before the small scalar quotient is chosen. -/
structure ArcBounds (A : Arcs d) (C t : ℝ) (i : Fin 3) (j : Fin 4) : Prop where
  interior : t ∈ Ioo (-(A i j).size) (A i j).size
  first : DifferentiableAt ℝ (A i j).h t
  second : DifferentiableAt ℝ (deriv (A i j).h) t
  height : |(A i j).h t| ≤ C*|t|^4
  slope : |deriv (A i j).h t| ≤ C*|t|^3
  curve : |deriv (deriv (A i j).h) t| ≤ C*|t|^2

theorem common_bounds (A : Arcs d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, ArcBounds A C t i j := by
  choose g hg h using fun i j => (A i j).estimates
  have hall : ∀ᶠ C : ℝ in atTop, ∀ i j, g i j ≤ C :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨C,hC,hb⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨C,hC,eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  filter_upwards [h i j] with t ht
  obtain ⟨hi,h₁,h₂,h₃,h₄,h₅⟩ := ht
  exact ⟨hi,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (hb i j) (by positivity)),
    h₄.trans (mul_le_mul_of_nonneg_right (hb i j) (by positivity)),
    h₅.trans (mul_le_mul_of_nonneg_right (hb i j) (by positivity))⟩

structure PassageBounds (A : Arcs d) (C r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1/200
  interior : ∀ i j w, |w-center r j| ≤ 4*r →
    coordOf r j w ∈ Ioo (-(A i j).size) (A i j).size
  estimates : ∀ (i j : Fin 4) w, |w-center r j| ≤ 4*r →
    let P := passages A r i
    DifferentiableAt ℝ P w ∧ DifferentiableAt ℝ (deriv P) w ∧
    |P w-w| ≤ C*r^4 ∧ |deriv P w-1| ≤ C*r^3 ∧ |deriv (deriv P) w| ≤ C*r^2

theorem passage_bounds {A : Arcs d} {C : ℝ} (hC : 0 < C) (hp : 0 < r) (hr : r < 1/200)
    (hb : ∀ t, |t| ≤ 8*r → ∀ i j, ArcBounds A C t i j) :
    PassageBounds A (4096*C) r := by
  refine ⟨hp,hr,fun i j w hw => (hb _ (coordOf_bound hp hr hw) i j).interior,?_⟩
  intro k j w hw
  cases k using Fin.lastCases with
  | last =>
    have hz : passages A r (Fin.last 3) = id := passages_last A r
    have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun _ => deriv_id _
    simp only [hz,id_eq,hd,deriv_const,sub_self,abs_zero]
    exact ⟨differentiableAt_id,differentiableAt_const _,by positivity,by positivity,by positivity⟩
  | cast i =>
    let a := A i j
    let t := coordOf r j w
    let P := passages A r i.castSucc
    have ht : |t| ≤ 8*r := coordOf_bound hp hr hw
    have h := hb t ht i j
    have he := passages_local A i hp hr hw
    have h₁ := (local_deriv a hr h.first).congr_of_eventuallyEq he
    have hne : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ a.h u := by
      filter_upwards [Ioo_mem_nhds h.interior.1 h.interior.2] with u hu
      exact a.regular u ⟨hu.1.le,hu.2.le⟩
    have h₂ := (local_second a hr h.second hne).congr_of_eventuallyEq he.deriv
    have hl : 1 ≤ width i.succ := (width_bounds _).1
    have hh : 0 < width i.succ := by linarith
    have ho : 0 < 1-r := by linarith
    refine ⟨h₁.differentiableAt,h₂.differentiableAt,?_,?_,?_⟩
    · rw [he.self_of_nhds,localMap,add_sub_cancel_left,abs_mul,abs_of_pos (div_pos ho hh)]
      have hv : (1-r)/width i.succ ≤ 1 := (div_le_one hh).mpr (by linarith)
      calc
        _ ≤ |a.h t| := mul_le_of_le_one_left (abs_nonneg _) hv
        _ ≤ C*(8*r)^4 := h.height.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hC.le)
        _ = _ := by ring
    · rw [h₁.deriv,add_sub_cancel_left,abs_div,abs_of_pos hh]
      calc
        _ ≤ |deriv a.h t| := div_le_self (abs_nonneg _) hl
        _ ≤ C*(8*r)^3 := h.slope.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hC.le)
        _ ≤ _ := by nlinarith [show 0 < C*r^3 by positivity]
    · rw [h₂.deriv,abs_div,abs_of_pos hh,abs_mul,abs_of_pos (div_pos one_pos ho)]
      have hv : 1/(1-r) ≤ 2 := (div_le_iff₀ ho).mpr (by linarith)
      calc
        _ ≤ |deriv (deriv a.h) t| * (1/(1-r)) := div_le_self (by positivity) hl
        _ ≤ C*(8*r)^2 * 2 := mul_le_mul (h.curve.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hC.le))
          hv (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [show 0 < C*r^2 by positivity]

theorem passages_small (A : Arcs d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, PassageBounds A C (s^4) := by
  obtain ⟨C,hC,hb⟩ := common_bounds A
  obtain ⟨η,hη,hlocal⟩ := Metric.eventually_nhds_iff.mp hb
  have he : ∀ᶠ s : ℝ in 𝓝 0, s^4 < 1/200 ∧ 8*s^4 < η := by
    have ht : Continuous (fun s : ℝ => s^4) := by fun_prop
    exact (ht.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
      ((continuous_const.mul ht).continuousAt.eventually (gt_mem_nhds (by simpa using hη)))
  refine ⟨4096*C,by positivity,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hp
  apply passage_bounds hC (pow_pos (show 0 < s from hp) _) hs.1
  intro t ht
  exact hlocal (by rw [dist_zero_right,Real.norm_eq_abs];exact ht.trans_lt hs.2)


/-- The hypotheses left for the displacement of the preceding link.
The curvature constant is independent of s. -/
def OldBounds (C₀ s : ℝ) (D : Scalar) : Prop :=
  jet D ∈ parameterBox (s^10) ∧ Tangent (s^4) (s^10) D ∧
    ∀ y ∈ intervals (s^4), DifferentiableAt ℝ D y ∧ DifferentiableAt ℝ (deriv D) y ∧
      |deriv (deriv D) y| ≤ C₀*(s^4)^2

private theorem decay (C : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, C*s^2 ≤ 1/1000 := by
  have h : Continuous (fun s : ℝ => C*s^2) := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, C*s^2 < 1/1000 :=
    h.continuousAt.eventually (gt_mem_nhds (by norm_num))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

theorem rounds (A : Arcs d) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ D : Scalar, OldBounds C₀ s D →
      Round (s^4) (s^10) D (passages A (s^4)) := by
  obtain ⟨C,hC,hp⟩ := passages_small A
  filter_upwards [Global.small,hp,decay C,decay (4*C₀),decay 1101] with s hs hu hc hd hr
  rintro D ⟨hb,ht,hf⟩
  have hratio : 1101 * s^10 ≤ (s^4)^2 / 100 := by
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ s^8 by positivity),
      show 0 ≤ s^8 by positivity]
  refine ⟨hs,hratio,hb,ht,fun y hy => (hf y hy).1,
    ⟨C₀*(s^4)^2,by positivity,?_,fun y hy => (hf y hy).2⟩,?_,passages_last A _⟩
  · linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ s^10 by positivity)]
  · intro i j w hw
    obtain ⟨hdiff,_,h₀,h₁,_⟩ := hu.estimates i j w hw
    have hv : C*(s^4)^3 ≤ s^10/1000 := by
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ s^10 by positivity)]
    refine ⟨hdiff,h₀.trans (le_trans ?_ hv),h₁.trans hv⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.rpos.le
      (by linarith [hs.rbound]) (by decide)) hC.le


open Local Angular
open LinkRound.Data (passage)

theorem incoming_chart (i : Fin 3) (j : Fin 4) (hr : r < 1/200) (w : ℝ) :
    incoming i j (coordOf r j w) r = Tuning.chart r i.castSucc w := by
  have ho : 1-r ≠ 0 := by linarith
  unfold incoming coordOf Tuning.chart Tuning.center
  rw [add_sub_cancel]
  field_simp

theorem outgoing_chart (a : Arc d i j) (hr : r < 1/200) (w : ℝ) :
    outgoing d i j a (coordOf r j w) r = Tuning.chart r i.succ (localMap a r w) := by
  have h₁ : 1-r ≠ 0 := by linarith
  have h₂ : 0 < width i.succ := by linarith [(width_bounds i.succ).1]
  unfold outgoing localMap coordOf Tuning.chart Tuning.center
  rw [add_sub_cancel]
  field_simp

def unchart (r : ℝ) (i : Fin 3) (y : ℝ) :=
  (y-center r i.castSucc)/(r*width i.castSucc)

theorem chart_unchart (hp : 0 < r) (i : Fin 3) (y : ℝ) :
    Tuning.chart r i.castSucc (unchart r i y) = y := by
  have hw : 0 < width i.castSucc := by linarith [(width_bounds i.castSucc).1]
  unfold Tuning.chart unchart
  rw [mul_div_cancel₀ _ (mul_pos hp hw).ne',add_sub_cancel]

theorem unchart_chart (hp : 0 < r) (i : Fin 3) (w : ℝ) :
    unchart r i (Tuning.chart r i.castSucc w) = w := by
  have hw : 0 < width i.castSucc := by linarith [(width_bounds i.castSucc).1]
  unfold Tuning.chart unchart
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos hp hw).ne']

/-- The regular-cell comparison in the actual scalar coordinate. -/
def comparison (r : ℝ) (P : Passages) (i : Fin 3) (w : Arguments) : Ends :=
  (passage r P i w.1,0,0)

variable {A : Arcs d} {C : ℝ}

theorem PassageBounds.ideal_eq (h : PassageBounds A C r) (i : Fin 3) (j : Fin 4)
    {f : Physical → Y} (hf : ∀ z : Direction, ∀ u : coord d i j (A i j),
      f (1,z.val,1-incoming i j u.val r,0) 0 = outgoing d i j (A i j) u.val r)
    (z : Direction) (w : Arguments) (hw : |unchart r i w.1-center r j| ≤ 4*r) :
    Cell.ideal f z.val =ᶠ[𝓝 w] comparison r (passages A r) i := by
  let v : Arguments → ℝ := fun y => unchart r i y.1
  have hv : Continuous v := by unfold v unchart; fun_prop
  have hg := h.interior i j _ hw
  have hh := ((coord_deriv r j (v w)).continuousAt.tendsto.comp
    (hv.tendsto w)).eventually (Ioo_mem_nhds hg.1 hg.2)
  filter_upwards [hh,(hv.tendsto w).eventually (passages_local A i h.pos h.small hw)]
    with y hy he
  let u : coord d i j (A i j) := ⟨coordOf r j (v y),hy.1.le,hy.2.le⟩
  have hu := hf z u
  change f (1,z.val,1-incoming i j (coordOf r j (v y)) r,0) 0 =
    outgoing d i j (A i j) (coordOf r j (v y)) r at hu
  rw [incoming_chart i j h.small,outgoing_chart (A i j) h.small,
    show Tuning.chart r i.castSucc (v y) = y.1 from chart_unchart h.pos i y.1] at hu
  change (f (1,z.val,1-y.1,0) 0,0,0) =
    ((Tuning.chart r i.succ (passages A r i.castSucc (v y)),0,0) : Ends)
  rw [hu,he]

theorem Cell.JetNear.congr {ε : ℝ} {f g h : Arguments → Ends} {w : Arguments}
    (hj : Cell.JetNear ε f g w) (he : g =ᶠ[𝓝 w] h) : Cell.JetNear ε f h w := by
  unfold Cell.JetNear at hj ⊢
  rw [he.self_of_nhds,he.fderiv_eq,he.fderiv.fderiv_eq] at hj
  exact hj


/-- The actual cell compared with the very function used by
LinkRound.Data.Certified. The scalar interval has width of order r²
in the original coordinate. -/
def OnBranch (r : ℝ) (i : Fin 3) (j : Fin 4) (w : Arguments) : Prop :=
  |unchart r i w.1-center r j| ≤ 4*r ∧ ‖w.2‖ ≤ 8

structure CellEstimate (r ε : ℝ) (P : Passages) (i : Fin 3) (j : Fin 4)
    (g : Arguments → Ends) : Prop where
  smooth : ∀ w, OnBranch r i j w → ContDiffAt ℝ 2 g w
  jets : ∀ w, OnBranch r i j w → Cell.JetNear ε g (comparison r P i) w

def SolvesCells (d : Switch.Data Δ) (A : Arcs d) (s ε κ : ℝ) (i : Fin 3) (j : Fin 4) : Prop :=
  ∃ f : Physical → Y,
    ∀ {b R σ l δ t : ℝ} {K : Set Concrete.V}, ∀ m : Family d b R s σ l δ K,
    m.r.lam ≤ m.r.b^2 → 0 < t → m.r.σ/t < κ → m.r.lam/t < κ →
    ∀ n : ℕ, ∀ L : Left, ‖L‖ < κ → ∀ D : Right, ‖D‖ < κ → ∀ v : ℝ, |v| < κ →
      let B := Cell.offsets m.r (n+1) t v L D
      let g := Cell.cell f B (Cell.rates m.r (n+1))
      CellEstimate (s^4) ε (passages A (s^4)) i j g ∧
      ∀ w, OnBranch (s^4) i j w → m.CellEquation n t (Cell.right B) (Cell.left B) w (g w)

theorem PassageBounds.solves (h : PassageBounds A C (s^4)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i j, SolvesCells d A s ε κ i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨κ,hκ,f,hf,hcell⟩ := Cell.regular_cell d i j (A i j) h.pos
    (by linarith [h.small]) hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hκ)] with y hy
  change y < κ at hy
  refine ⟨f,?_⟩
  intro b R σ l δ t K m hl ht hσ hlam n L hL D hD v hv
  let B := Cell.offsets m.r (n+1) t v L D
  let g := Cell.cell f B (Cell.rates m.r (n+1))
  have hall (w : Arguments) (hw : OnBranch (s^4) i j w) :
      ContDiffAt ℝ 2 g w ∧ Cell.JetNear ε g (comparison (s^4) (passages A (s^4)) i) w ∧
      m.CellEquation n t (Cell.right B) (Cell.left B) w (g w) := by
    have hi := h.interior i j _ hw.1
    let u : coord d i j (A i j) := ⟨coordOf (s^4) j (unchart (s^4) i w.1),hi.1.le,hi.2.le⟩
    have hu : incoming i j u.val (s^4) = w.1 :=
      (incoming_chart i j h.small _).trans (chart_unchart h.pos _ _)
    have hdata := hcell m hl ht (hσ.trans hy) (hlam.trans hy) n L (hL.trans hy) D
      (hD.trans hy) v (hv.trans hy) u w.2 hw.2
    rw [hu] at hdata
    exact ⟨hdata.1,hdata.2.1.congr (h.ideal_eq i j hf (atDepth (n+1)) w hw.1),hdata.2.2⟩
  exact ⟨⟨fun w hw => (hall w hw).1,fun w hw => (hall w hw).2.1⟩,fun w hw => (hall w hw).2.2⟩


section Lipschitz
variable {D : Scalar} {P : Passages} {ϱ ε : ℝ}

def good (r : ℝ) (i : Fin 3) (j : Fin 4) :=
  {y : ℝ | |unchart r i y - center r j| ≤ 4*r}

theorem good_convex (r : ℝ) (i : Fin 3) (j : Fin 4) : Convex ℝ (good r i j) := by
  intro x hx y hy a b ha hb hab
  change |unchart r i x-center r j| ≤ 4*r at hx
  change |unchart r i y-center r j| ≤ 4*r at hy
  change |unchart r i (a*x+b*y)-center r j| ≤ 4*r
  have hu : unchart r i (a*x+b*y)-center r j =
      a*(unchart r i x-center r j)+b*(unchart r i y-center r j) := by
    rw [show b = 1-a by linarith]
    unfold unchart
    ring
  rw [hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem branch_convex (r : ℝ) (i : Fin 3) (j : Fin 4) :
    Convex ℝ {w | OnBranch r i j w} := by
  have he : {w | OnBranch r i j w} =
      good r i j ×ˢ (Metric.closedBall 0 8 : Set (Left × Right)) := by
    ext w
    simp [OnBranch,good,Metric.mem_closedBall]
  rw [he]
  exact (good_convex r i j).prod (convex_closedBall _ _)

theorem comparison_slope (h : Round r ϱ D P) {y : ℝ} (hy : y ∈ good r i j) :
    DifferentiableAt ℝ (passage r P i) y ∧ ‖deriv (passage r P i) y‖ ≤ 6/5 := by
  have hu : HasDerivAt (unchart r i) (1/(r*width i.castSucc)) y :=
    ((hasDerivAt_id' y).sub_const _).div_const _
  obtain ⟨hp,_,he⟩ := h.arc i.castSucc j (unchart r i y) hy
  have hv := (chart_deriv r i.succ (P i.castSucc (unchart r i y))).comp y
    (hp.hasDerivAt.comp y hu)
  have hr := h.small.rpos
  have ha := (width_bounds i.castSucc).1
  have hb := (width_bounds i.succ).1
  have hw : 0 < width i.castSucc := by linarith
  have hw' : 0 < width i.succ := by linarith
  have ht : |deriv (P i.castSucc) (unchart r i y)| ≤ 21/20 := by
    rw [abs_le] at he ⊢
    constructor <;> linarith [h.small.bound]
  refine ⟨hv.differentiableAt,?_⟩
  change ‖deriv (Tuning.chart r i.succ ∘ P i.castSucc ∘ unchart r i) y‖ ≤ _
  rw [hv.deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hr hw'),abs_mul,
    abs_of_pos (div_pos one_pos (mul_pos hr hw))]
  calc
    _ ≤ r*width i.succ*(21/20*(1/(r*width i.castSucc))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith [(width_bounds i.succ).2]

theorem comparison_smooth (h : Round r ϱ D P) (w : Arguments) (hw : OnBranch r i j w) :
    DifferentiableAt ℝ (comparison r P i) w :=
  (((comparison_slope h (i := i) (j := j) (y := w.1) hw.1).1).comp w
    differentiableAt_fst).prodMk (differentiableAt_const _)

theorem comparison_dist (h : Round r ϱ D P) {x y : Arguments}
    (hx : OnBranch r i j x) (hy : OnBranch r i j y) :
    dist (comparison r P i x) (comparison r P i y) ≤ 6/5 * dist x.1 y.1 := by
  have hg (t : ℝ) (ht : t ∈ good r i j) := comparison_slope h ht
  have he := (good_convex r i j).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2)
    (show y.1 ∈ good r i j from hy.1) (show x.1 ∈ good r i j from hx.1)
  unfold comparison
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,dist_eq_norm]
  exact he

/-- The passage half of LinkRound.Data.Bounds follows on each whole
branch. It also holds on any nonconvex subset of a single such box. -/
theorem CellEstimate.pass {g : Arguments → Ends} (c : CellEstimate r ε P i j g)
    (h : Round r ϱ D P) (hε : ε ≤ 1/256) {x y : Arguments}
    (hx : OnBranch r i j x) (hy : OnBranch r i j y) :
    dist (g x) (g y) ≤ 5/4 * dist x.1 y.1 +
      1/256 * max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2) := by
  let f := comparison r P i
  have hd (w : Arguments) (hw : OnBranch r i j w) : DifferentiableAt ℝ g w :=
    (c.smooth w hw).differentiableAt (by decide)
  have hf (w : Arguments) (hw : OnBranch r i j w) : DifferentiableAt ℝ f w :=
    comparison_smooth h w hw
  have hj (w : Arguments) (hw : OnBranch r i j w) : ‖fderiv ℝ (g-f) w‖ ≤ 1/256 := by
    rw [fderiv_sub (hd w hw) (hf w hw),← dist_eq_norm]
    exact ((c.jets w hw).2.1.le.trans hε)
  have hm := (branch_convex r i j).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hd w hw).sub (hf w hw)) hj
    (show y ∈ {w | OnBranch r i j w} from hy) hx
  have hu : dist x y ≤ dist x.1 y.1 + max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2) := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right (le_max_of_le_left dist_nonneg))
      (le_add_of_nonneg_left dist_nonneg)
  have hl : dist (f x) (f y) ≤ 6/5 * dist x.1 y.1 := comparison_dist h hx hy
  rw [dist_eq_norm] at hl hu ⊢
  rw [show g x - g y = (g-f) x - (g-f) y + (f x-f y) by simp only [Pi.sub_apply]; abel]
  refine (norm_add_le _ _).trans ?_
  linarith only [hm,hu,hl,dist_nonneg (x := x.1) (y := y.1)]

end Lipschitz


section Source
open LinkRound
open LinkRound.Data (central track nominal_arg)
variable {D : Scalar} {P : Passages} {ϱ ε x : ℝ}

private theorem kick_displacement (h : Round r ϱ D P) (i : Fin 4)
    {u : ℝ} (hu : |u-center r j| ≤ 3*r) : |kick r D i u-u| ≤ r/50 := by
  have hu' : |u| ≤ 2 := by
    have hc := center_abs h.small.rpos h.small.rbound j
    rw [abs_le] at hu hc ⊢
    constructor <;> linarith [h.small.rbound]
  have ha := h.alpha i
  have hg := (coefficients h.small h.box h.tangent i).2
  have hp := h.kick_value i hu'
  have hgu : |γ r D i * u| ≤ 101*ϱ*2 := by
    rw [abs_mul]
    exact mul_le_mul hg hu' (abs_nonneg _) ((abs_nonneg _).trans hg)
  simp only [abs_le] at hgu ha hp ⊢
  constructor <;> linarith [h.small.ratio,h.small.rpos]

/-- Keep the source digit fixed through all four links. -/
theorem run_center (h : Round r ϱ D P) (hx : |x-center r j| ≤ 5/2*r)
    (n : ℕ) (hn : n ≤ 4) :
    |run r D P n x-center r j| ≤ (5/2+(n:ℝ)/20)*r := by
  induction n with
  | zero => simpa only [run,id_eq,Nat.cast_zero,zero_div,add_zero] using hx
  | succ n ih =>
    have hi := ih (by omega)
    let i : Fin 4 := ⟨n,hn⟩
    have hu : |run r D P n x-center r j| ≤ 3*r := by
      have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
      nlinarith [h.small.rpos]
    have hd := kick_displacement h i hu
    have hk : |kick r D i (run r D P n x)-center r j| ≤ 4*r := by
      rw [abs_le] at hu hd ⊢
      constructor <;> linarith [h.small.rpos]
    have hp := (h.arc i j _ hk).2.1
    change |run r D P (i.val+1) x-center r j| ≤ _
    rw [run_next r D P i,stage,Function.comp_apply,Function.comp_apply,show i.val = n from rfl]
    simp only [abs_le,Nat.cast_succ] at hp hd hi ⊢
    constructor <;> linarith only [hp,hd,hi,h.small.ratio,h.small.rpos]

theorem track_branch (c : Cells) (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (hj : |x-center r j| ≤ 5/2*r) (i : Fin 3)
    (hold : ∀ k, ∀ y ∈ intervals r, c.scalar k y = y + D y) :
    let u := c.input (central Left Right r x) (track Left Right r D P x) i
    |unchart r i u.1-center r j| ≤ 31/10*r := by
  let v := run r D P i.castSucc.val x
  have hv : |v-center r j| ≤ 3*r := by
    have hi : (i.castSucc.val:ℝ) ≤ 4 := by exact_mod_cast i.castSucc.isLt.le
    have hm := run_center h hj i.castSucc.val i.castSucc.isLt.le
    unfold v
    nlinarith [h.small.rpos]
  have he : unchart r i (c.scalar i.castSucc (Tuning.chart r i.castSucc v)) =
      kick r D i.castSucc v := by
    rw [hold _ _ (h.old_input hx i.castSucc)]
    unfold unchart kick
    rw [add_sub_right_comm,add_div]
    change unchart r i (Tuning.chart r i.castSucc v) + _ = _
    rw [unchart_chart h.small.rpos]
  dsimp only [LinkRound.Data.input]
  rw [nominal_arg]
  change |unchart r i (c.scalar i.castSucc (Tuning.chart r i.castSucc v))-center r j| ≤ _
  rw [he]
  have hd := kick_displacement h i.castSucc hv
  rw [abs_le] at hd hv ⊢
  constructor <;> linarith [h.small.rpos]

/-- A verified passage table supplies both the two-point estimates and
the comparison at the actual central track used for matching. -/
theorem certified {c : Cells} (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (hj : |x-center r j| ≤ 5/2*r) (hε : 0 ≤ ε) (hε' : ε ≤ 1/256)
    (hsmall : 65 * ε ≤ r*ϱ/8)
    (hold : ∀ k, ∀ y ∈ intervals r, c.scalar k y = y + D y)
    (hlip : ∀ k, ∀ u ∈ c.link k, ∀ v ∈ c.link k,
      dist (c.F k u) (c.F k v) ≤ 5/4*dist u.1 v.1 + 1/256*dist u v ∧
      dist (c.L k u) (c.L k v) ≤ dist u v ∧ dist (c.R k u) (c.R k v) ≤ dist u v)
    (hcell : ∀ i, CellEstimate r ε P i j (c.C i))
    (hdom : ∀ i, ∀ w ∈ c.cell i, OnBranch r i j w)
    (hfast : ∀ i, ‖(c.input (central Left Right r x) (track Left Right r D P x) i).2‖ ≤ 8)
    (hreg : ∀ w : Inside Left Right, ‖w‖ ≤ 32*ε →
      let p := (central Left Right r x,track Left Right r D P x + w)
      c.tube ∈ 𝓝 p ∧ ContDiffAt ℝ 2 c.residualMap p ∧
        ContDiffAt ℝ 2 (Function.uncurry c.terminal) p)
    (hvar : ∀ w : Inside Left Right, ‖w‖ ≤ 32*ε →
      ‖deriv (c.frozen r D P w) x‖ ≤ ε ∧ |deriv (c.discrepancy r D P w) x| ≤ ε) :
    c.Certified r ϱ ε D P x := by
  refine ⟨h,hε,hsmall,⟨hlip,fun i u hu v hv =>
    (hcell i).pass h hε' (hdom i u hu) (hdom i v hv)⟩,hold,?_,hreg,hvar⟩
  intro i
  have hm := track_branch c h hx hj i hold
  have hb : OnBranch r i j (c.input (central Left Right r x) (track Left Right r D P x) i) :=
    ⟨hm.trans (by linarith [h.small.rpos]),hfast i⟩
  exact ((hcell i).jets _ hb).1.le
end Source


/-- Undoing the interval coordinates costs one power of r for the
second derivative. The strict margin is available at the track. -/
theorem PassageBounds.second_physical (h : PassageBounds A C r) (hC : 0 < C)
    (i : Fin 3) (j : Fin 4) (y : ℝ) (hy : |unchart r i y-center r j| < 4*r) :
    |deriv (deriv (passage r (passages A r) i)) y| ≤ 2*C*r := by
  let P := passages A r i.castSucc
  let g := unchart r i
  let L := r*width i.castSucc
  let R := r*width i.succ
  have hg (t : ℝ) : HasDerivAt g (1/L) t :=
    ((hasDerivAt_id' t).sub_const _).div_const _
  have hm : ∀ᶠ u in 𝓝 y, |g u-center r j| < 4*r :=
    ((hg y).continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds hy)
  have he : deriv (passage r (passages A r) i) =ᶠ[𝓝 y]
      fun u => R * ((deriv (passages A r i.castSucc) ∘ unchart r i) u * (1/L)) := by
    filter_upwards [hm] with t ht
    have hd : DifferentiableAt ℝ P (g t) := (h.estimates i.castSucc j _ ht.le).1
    exact ((chart_deriv r i.succ _).comp t (hd.hasDerivAt.comp t (hg t))).deriv
  obtain ⟨_,h₁,_,_,h₂⟩ := h.estimates i.castSucc j _ hy.le
  have hd := (((h₁.hasDerivAt.comp y (hg y)).mul_const (1/L)).const_mul R)
  rw [he.deriv_eq,hd.deriv]
  have hr := h.pos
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

/-- Quantifier order for the nominal construction. First fix all arcs
and the old curvature constant, then the scalar rate, then the accuracy
of matching, and finally the strong rates and errors of the centers. -/
theorem setup (A : Arcs d) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, PassageBounds A C (s^4) ∧
      (∀ D : Scalar, OldBounds C₀ s D → Round (s^4) (s^10) D (passages A (s^4))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i j, SolvesCells d A s ε κ i j := by
  obtain ⟨C,hC,hp⟩ := passages_small A
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,rounds A C₀ hC₀] with s hs hround
  exact ⟨hs,hround,fun _ he => hs.solves he⟩

#print axioms setup
#print axioms PassageBounds.second_physical
#print axioms certified
#print axioms CellEstimate.pass
#print axioms PassageBounds.solves
#print axioms PassageBounds.ideal_eq
#print axioms rounds
#print axioms passages_small
#print axioms Arc.estimates
end Closing.Fold.Nominal
