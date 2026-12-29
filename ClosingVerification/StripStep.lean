module

public import ClosingVerification.LocalAssembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Construct the records for the first-failure argument directly from
the measured rounds and central input comparisons. No bounds on the
records at the first failed index are assumed. The coefficient and
remainder at any index where a comparison is used are computed as
functions of the actual centers of the old and new links. -/
noncomputable section
open Filter Topology
namespace Closing.StripStep
open DigitsReal CarryImprovement Window Switch
set_option maxHeartbeats 1100000

abbrev Entry := Window.Record Angular.Y Switch.Lin

def chartRadius (A : ℝ) : ℝ := 140*(roundConstant A)^2

def tailRadius (A : ℝ) : ℝ :=
  max (chartRadius A) (max (3*(A*(chartRadius A)^4)) (budget A*((chartRadius A)^5+1)))

def radius (A b : ℝ) : ℝ :=
  max (tailRadius A) (max (1/(b/2)^2) (max (1/(b/2)) 3))

variable {s b A Δ ε : ℝ} {a : Seed} {x y : Entry}

theorem radius_pos (A b : ℝ) : 0 ≤ radius A b :=
  le_trans (by norm_num : (0:ℝ) ≤ 3) (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _)))

theorem head_good (hx : mass x ≤ 1) : ‖x.1.2‖ ≤ 1 := by
  have hj := (max_le_iff.mp hx).1
  have hu := (max_le_iff.mp hx).2
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  unfold jet at hj
  unfold U W at hu
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith [norm_nonneg x.1.2.1.1,
    norm_nonneg x.1.2.1.2.1,abs_nonneg x.1.2.1.2.2,abs_nonneg x.1.2.2.1,
    abs_nonneg x.1.2.2.2]

theorem head_step {β ω α : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hb : 0 < b) (hβ : b/2 ≤ β) (hα : |α-1| ≤ s^120)
    (hx : mass x ≤ 1) (ha : Advance s β ω α x y) :
    ‖y.1.2‖ ≤ radius A b := by
  obtain ⟨_,hmu,hlin,hr,hu,hv⟩ := prior_of_advance hs hs' hα (le_refl 2) hx ha
  change |(jet x).2.2 - (jet y).2.2| ≤ 2*s at hr
  change (jet x).1 = β^2 • (jet y).1 at hmu
  change (jet x).2.1 = -β • (jet y).2.1 at hlin
  change U x = -β * U y at hu
  change W x = -β * W y at hv
  have hg := head_good hx
  change ‖(jet x,U x,W x)‖ ≤ 1 at hg
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hg
  obtain ⟨⟨h₀,h₁,h₂⟩,h₃,h₄⟩ := hg
  have hpos : 0 < β := by linarith
  rw [hmu,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg β)] at h₀
  rw [hlin,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hpos] at h₁
  rw [hu,abs_mul,abs_neg,abs_of_pos hpos] at h₃
  rw [hv,abs_mul,abs_neg,abs_of_pos hpos] at h₄
  have hm : 1/(b/2)^2 ≤ radius A b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : 1/(b/2) ≤ radius A b := le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))
  have hd : 3 ≤ radius A b := le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))
  have bound (t : ℝ) (hp : 0 ≤ t) (ht : β*t ≤ 1) : t ≤ radius A b := by
    apply le_trans _ hl
    rw [le_div_iff₀ (by positivity : 0 < b/2), mul_comm]
    exact (mul_le_mul_of_nonneg_right hβ hp).trans ht
  change ‖(jet y,U y,W y)‖ ≤ radius A b
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨⟨?_,bound _ (norm_nonneg _) h₁,?_⟩,bound _ (abs_nonneg _) h₃,
    bound _ (abs_nonneg _) h₄⟩
  · apply le_trans _ hm
    rw [le_div_iff₀ (by positivity : 0 < (b/2)^2),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hβ 2)
      (norm_nonneg _)).trans h₀
  · rw [abs_le] at hr h₂ ⊢
    constructor <;> linarith

theorem head_bound (hs : 0 < s) (hs' : s ≤ 1) (hb : 0 < b)
    (hβ : b/2 ≤ a.1.1) (hα : |a.2.1-1| ≤ s^120) (h0 : magnitude s 0 a ≤ 1)
    (i : ℕ) (t : Tail) (hp : ∀ j < i, magnitude s j a ≤ 1) :
    ‖(atLevel s a i t).1.2‖ ≤ radius A b := by
  cases i with
  | zero =>
    have hv : mass (trace s a (fun _ => t) 0) ≤ 1 := by rw [mass_eq]; exact h0
    exact (head_good hv).trans ((by norm_num : (1:ℝ) ≤ 3).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  | succ i =>
    have hv : mass (trace s a (fun _ => t) i) ≤ 1 := by rw [mass_eq]; exact hp i (by omega)
    exact head_step hs hs' hb hβ hα hv (step (by linarith) hs i t t)

def normalized (s : ℝ) (x : Entry) (d : V) : V :=
  extend s d (inc s x) (shift s x)

theorem norm_normalized {d : V} (hs : 0 < s) (hs' : s ≤ 1)
    (h : Rounds (roundConstant A) s d (inc s x) (shift s x)) :
    ‖normalized s x d‖ ≤ chartRadius A := by
  have hC := h.one
  have hlast : |total d (inc s x) / s| ≤ chartRadius A := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact (improve_core h).2.2.trans (mul_le_mul_of_nonneg_left
      (show s^4 ≤ s by simpa using (pow_le_pow_of_le_one hs.le hs' (by decide : (1:ℕ) ≤ 4))) (by positivity))
  have hoff (i : Fin 3) : |offset d (inc s x) (shift s x) i / s| ≤ chartRadius A :=
    ((improve h).1 i).trans (by unfold chartRadius; nlinarith [sq_nonneg (roundConstant A)])
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ chartRadius A by unfold chartRadius; positivity)).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hoff 0
  · exact hoff 1
  · exact hoff 2
  · exact hlast

variable {D d : V} {F : Variation Angular.Y Lin}

/-- Errors before the division by the displacement scale. No normalized
remainder, value for H, a priori size for T or compactness data are required. -/
structure Comparison (F : Variation Angular.Y Lin) (A s : ℝ) (x : Entry) (d D : V) where
  g : V
  G : Three
  first : Fin 4 → Three
  start : V
  linkError : Fin 4 → V
  low : Fin 4 → Three
  hp : ∀ i, |weights g i| ≤ 2
  hp' : ∀ i, |weights g i - 1| ≤ A*s^3
  hg : ∀ i, 1 ≤ A*G i
  upper : ∀ i, |G i| ≤ A
  response : ∀ e, (∑ i, first e i) = F.output (z x) (jet x) e
  bound : ∀ e, |F.output (z x) (jet x) e| ≤ A
  link : ∀ e i, |linkError e i| ≤ A*s^4*s^2
  low_size : ∀ e i, |low e i| ≤ A*s^4
  low_taylor : ∀ e i, |low e i - s^4 *
    (G i * (normalized s x d i.castSucc)^4 * kappa e + s * first e i)| ≤
      A*s^4*(s^2 + s*‖normalized s x d‖^5)
  slope_err : ∀ e, |slope g * (start e - (1-s^4)*digit e)| ≤ A*s^4*s^2
  terminal : ∀ e, |s^4 * D e -
    (CarryImprovement.round d g (linkError e) (inc s x) (low e) (start e) - start e)| ≤ A*s^4*s^2

namespace Comparison
variable (c : Comparison F A s x d D)

def coefficient : ℝ := ∑ i : Fin 3, c.G i * (normalized s x d i.castSucc)^4
def remainder (e : Fin 4) : ℝ :=
  (D e - (intercept d (inc s x) (weights c.g) / s^4 + ((1-s^4)*slope c.g / s^4)*digit e +
    kappa e * c.coefficient + s * F.output (z x) (jet x) e)) / s

def tail : Tail := (normalized s x d,c.coefficient,c.remainder)
def entry : Entry := (x.1,c.tail)

theorem coordinate : Coordinates s c.entry d := rfl

def central (hs : 0 < s) : Central F A s c.entry d D where
  g := c.g
  G := c.G
  first := c.first
  start := c.start
  linkError := c.linkError
  low := c.low
  hp := c.hp
  hp' := c.hp'
  hg := c.hg
  height := rfl
  response := c.response
  bound := c.bound
  link := c.link
  low_size := c.low_size
  low_taylor := c.low_taylor
  slope_err := c.slope_err
  terminal := c.terminal
  residual _ := mul_div_cancel₀ _ hs.ne'

private theorem coefficient_le {u : V} {G : Three} {R : ℝ} (hn : ‖u‖ ≤ R)
    (hA : 1 ≤ A) (hG : ∀ i, |G i| ≤ A) :
    |∑ i : Fin 3, G i * (u i.castSucc)^4| ≤ 3*(A*R^4) := by
  have hg (i : Fin 3) : |G i * (u i.castSucc)^4| ≤ A*R^4 := by
    rw [abs_mul,abs_pow]
    have he : |u i.castSucc| ≤ R := (norm_le_pi_norm u i.castSucc).trans hn
    exact mul_le_mul (hG i) (pow_le_pow_left₀ (abs_nonneg _) he 4) (by positivity) (by linarith)
  rw [Fin.sum_univ_three,abs_le]
  constructor <;> linarith [abs_le.mp (hg 0),abs_le.mp (hg 1),abs_le.mp (hg 2)]

private theorem tail_le {u r : V} {z₀ : ℝ} (hn : ‖u‖ ≤ chartRadius A)
    (hH : |z₀| ≤ 3*(A*(chartRadius A)^4))
    (hr : ‖r‖ ≤ budget A * (‖u‖^5 + s)) (hA : 1 ≤ A) (hs' : s ≤ 1) :
    ‖(u,z₀,r)‖ ≤ tailRadius A := by
  simp only [Prod.norm_def,Real.norm_eq_abs,tailRadius]
  refine max_le_max hn (max_le_max hH ?_)
  exact hr.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hn 5) hs')
    ((by norm_num : (0:ℝ) ≤ 2).trans (budget_bounds hA).1))

theorem bound_tail (hA : 1 ≤ A) (hs : 0 < s) (hs' : s ≤ 1)
    (h : Rounds (roundConstant A) s d (inc s x) (shift s x)) :
    ‖c.tail‖ ≤ tailRadius A := by
  have hn := norm_normalized hs hs' h
  have hH : |c.coefficient| ≤ 3*(A*(chartRadius A)^4) := coefficient_le hn hA c.upper
  exact tail_le (r := err c.entry) hn hH (central_error (c.central hs) hA hs hs') hA hs'

end Comparison

variable {vs : List Carry.Visit} {w : ℕ → LinkScalars} {q : Data Δ}

def Ready (s ε : ℝ) (a : Seed) (vs : List Carry.Visit) (w : ℕ → LinkScalars) (i : ℕ) : Prop :=
  (∀ j ≤ i, magnitude s j a ≤ 1) ∧ 0 < (Carry.layer vs i).length ∧
  (∀ j ≤ i, SmallLinks ε (w j))

def Ends (Δ : ℝ) (w : LinkScalars) : Prop :=
  (∀ e, ∃ (y z : ℝ) (a b : Fin 4), |y - digit a| ≤ 2*Δ ∧
    |z - digit b| ≤ 2*Δ ∧ |y - z - w e 0| ≤ Δ) ∧
  ∀ e t, |t| ≤ 21/10 → |w e t - w e 0| ≤ Δ

/-- Local conditions at the good levels only. -/
def Local (q : Data Δ) (A s ε : ℝ) (a : Seed) (vs : List Carry.Visit)
    (w : ℕ → LinkScalars) : Prop :=
  SmallLinks ε (w 0) ∧
  ∀ i, Ready s ε a vs w i →
    let x := atLevel s a i 0
    CarryTrace.Circuit (i+1) (Carry.layer vs i) ∧
    Nonempty (Measured q.τ A s (centerD (w i)) (inc s x) (shift s x)) ∧
    Nonempty (Comparison q.response A s x (centerD (w i)) (weightedD (centerD (w (i+1))))) ∧
    Ends Δ (w (i+1))

theorem sampled (hA : 1 ≤ A) (hs : 0 < s) (hs' : s ≤ 1) (hb : 0 < b)
    (hβ : b/2 ≤ a.1.1) (hα : |a.2.1-1| ≤ s^120) (h0 : magnitude s 0 a ≤ 1)
    (hr : ∀ d u v, Measured q.τ A s d u v → Rounds (roundConstant A) s d u v)
    (h : Local q A s ε a vs w) : Global.Sampled q s A (radius A b) ε a vs := by
  have single (i : ℕ) : ∃ t : Tail, ‖t‖ ≤ radius A b ∧ (Ready s ε a vs w i →
      let x := atLevel s a i t
      CarryTrace.Circuit (i+1) (Carry.layer vs i) ∧
      Coordinates s x (centerD (w i)) ∧
      Nonempty (Measured q.τ A s (centerD (w i)) (inc s x) (shift s x)) ∧
      Nonempty (Central q.response A s x (centerD (w i)) (weightedD (centerD (w (i+1))))) ∧
      Ends Δ (w (i+1))) := by
    by_cases hy : Ready s ε a vs w i
    · obtain ⟨hv,⟨m⟩,⟨c⟩,he⟩ := h.2 i hy
      exact ⟨c.tail,(c.bound_tail hA hs hs' (hr _ _ _ m)).trans (le_max_left _ _),
        fun _ => ⟨hv,c.coordinate,⟨m⟩,⟨c.central hs⟩,he⟩⟩
    · exact ⟨0,by simpa using radius_pos A b,fun hi => False.elim (hy hi)⟩
  choose t ht hlocal using single
  refine ⟨t,w,h.1,?_,?_⟩
  · intro i hp _
    simp only [mass_eq] at hp
    refine ⟨⟨Set.mem_univ _,?_⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact head_bound hs hs' hb hβ hα h0 i (t i) hp
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact ht i
  · intro i hp hi hw
    simp only [mass_eq] at hp
    exact hlocal i ⟨hp,hi,hw⟩

/-- The bound for the compact window depends only on A and b.
Choose it before shrinking s, choosing the perturbation and selecting
an itinerary. In particular, it is independent of the first bad level. -/
theorem uniform (q : Data Δ) (hb : 0 < b) (ε : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ a : Seed, b/2 ≤ a.1.1 → |a.2.1-1| ≤ s^120 → magnitude s 0 a ≤ 1 →
    ∀ (vs : List Carry.Visit) w, Local q A s ε a vs w → Global.Sampled q s A B ε a vs := by
  filter_upwards [measured_rounds q.τpos q.geom.ovals,eventually_ge_atTop (1:ℝ)] with A hr hA
  refine ⟨radius A b,?_⟩
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,hs',hr] with s hp hu hm a hβ hα h0 vs w h
  exact sampled hA hp hu hb hβ hα h0 hm h

#print axioms head_bound
#print axioms Comparison.bound_tail
#print axioms sampled
#print axioms uniform

/-- The initial and one-step rate conditions hold in a single
neighborhood of the nominal seed. -/
theorem uniform_near (q : Data Δ) (hb : 0 < b) (ε θ : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ᶠ a in 𝓝 (base b θ), ∀ (vs : List Carry.Visit) w,
      Local q A s ε a vs w → Global.Sampled q s A B ε a vs := by
  filter_upwards [uniform q hb ε] with A hm
  obtain ⟨B,hB⟩ := hm
  refine ⟨B,?_⟩
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hs,hB] with s hp hh
  have hβ : ∀ᶠ a in 𝓝 (base b θ), b/2 ≤ a.1.1 :=
    continuous_fst.fst.continuousAt.eventually (eventually_ge_nhds
      (show b/2 < (base b θ).1.1 from show b/2 < b by linarith))
  filter_upwards [hβ,Switch.initial hp hb 1] with a hl ha vs w h
  apply hh a hl ha.2.1 _ vs w h
  rw [← mass_eq s a (fun _ => 0) 0]
  exact ha.2.2 _ 0 (by decide)

#print axioms uniform_near

/-! Obtaining the measured round directly from the consecutive readings.
The errors in the four links and in the low passages can be assessed
individually, without knowing either the signs or the sizes of the heights. -/

structure Reading (τ u v : ℝ) (d g : V) (b shift p : Three) (e : Fin 4) where
  y : Fin 3 → Oval.Plane
  mem : ∀ i, y i ∈ Oval.component τ (i,e)
  w : V
  t : V
  linkErr : V
  h : Three
  start : |w 0 - digit e| ≤ u
  finish : |t 3 - digit e| ≤ u
  links : ∀ j, t j = (1+g j)*w j + d j + linkErr j
  linear : ∀ j, |linkErr j| ≤ u
  drift : ∀ j, |t j - w j - d j| ≤ v
  next : ∀ i : Fin 3, w i.succ = t i.castSucc + b i + h i
  height : ∀ i, |weights g i * h i - p i * (y i).2| ≤ u
  input : ∀ i : Fin 3, |t i.castSucc - digit e - (y i).1 - shift i| ≤ u

namespace Reading
variable {τ u v : ℝ} {g : V} {j p l : Three} {e : Fin 4} (r : Reading τ u v d g j l p e)

theorem composite :
    CarryImprovement.round d g r.linkErr j r.h (r.w 0) = r.t 3 := by
  have h₀ : r.w 1 = (1+g 0)*r.w 0 + d 0 + r.linkErr 0 + j 0 + r.h 0 :=
    (r.next 0).trans (by rw [r.links]; rfl)
  have h₁ : r.w 2 = (1+g 1)*r.w 1 + d 1 + r.linkErr 1 + j 1 + r.h 1 :=
    (r.next 1).trans (by rw [r.links]; rfl)
  have h₂ : r.w 3 = (1+g 2)*r.w 2 + d 2 + r.linkErr 2 + j 2 + r.h 2 :=
    (r.next 2).trans (by rw [r.links]; rfl)
  rw [r.links 3,h₂,h₁,h₀]
  rfl

theorem equation (hu : 0 ≤ u) (hw : ∀ i, |weights g i| ≤ 2)
    (hs : |slope g| ≤ 1) :
    |intercept d j (weights g) + slope g * digit e +
      ∑ i, p i * (r.y i).2| ≤ 12 * (2*u) := by
  refine opposite (err := r.linkErr) (h := r.h) (w := r.w 0)
    hw (fun i => (r.linear i).trans (by linarith))
    (fun i => (r.height i).trans (by linarith)) ?_ ?_
  · rw [abs_mul]
    exact (mul_le_mul hs r.start (abs_nonneg _) zero_le_one).trans (by linarith)
  · rw [r.composite,abs_le]
    constructor <;> linarith [abs_le.mp r.start,abs_le.mp r.finish]

theorem coordinate_bound (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : ∀ i, 1/2 ≤ |weights g i|) (i : Fin 3) :
    |(r.y i).1 - offset d j l i| ≤ 6*u + 3*v + 2*(∑ k, |p k * (r.y k).2|) := by
  have hh (k : Fin 3) : |r.h k| ≤ 2*(u + |p k * (r.y k).2|) := by
    have h := mul_le_mul_of_nonneg_right (hw k) (abs_nonneg (r.h k))
    rw [← abs_mul] at h
    have h' := abs_sub_abs_le_abs_sub (weights g k * r.h k) (p k * (r.y k).2)
    linarith [r.height k]
  have h₀ : r.w 1 = r.t 0 + j 0 + r.h 0 := r.next 0
  have h₁ : r.w 2 = r.t 1 + j 1 + r.h 1 := r.next 1
  have hi : |r.t i.castSucc - digit e - (r.y i).1 - l i| ≤ u := r.input i
  have he := abs_le.mp r.start
  have ha := abs_le.mp (r.drift 0)
  have hb := abs_le.mp (r.drift 1)
  have hc := abs_le.mp (r.drift 2)
  have hd := abs_le.mp (hh 0)
  have hf := abs_le.mp (hh 1)
  have h2 := abs_nonneg (p 2 * (r.y 2).2)
  have h3 := abs_nonneg (p 1 * (r.y 1).2)
  have h4 := abs_nonneg (p 0 * (r.y 0).2)
  rw [Fin.sum_univ_three,abs_le]
  rw [abs_le] at hi
  simp only [abs_mul] at h2 h3 h4 hd hf
  fin_cases i <;> norm_num [offset] at hi ⊢ <;>
    constructor <;> linarith only [_hu,hv,h₀,h₁,hi,he,ha,hb,hc,hd,hf,h2,h3,h4]

end Reading

/-- The weights use the same slopes for the four types of round. -/
structure Readings (τ A s : ℝ) (x : Entry) (d : V) where
  g : V
  p : Three
  pw : ∀ i, 1/4 ≤ p i ∧ p i ≤ 2
  products : ∀ i, |weights g i - 1| ≤ A*s^3
  derivative : |slope g| ≤ A*s^2
  obs : ∀ e, Reading τ (A*s^4/32) (A*s^2/32) d g (inc s x) (shift s x) p e

theorem size_inc (hs : 0 < s) (hA : 2 ≤ A) (hx : mass x ≤ 1) (i : Fin 3) :
    |inc s x i| ≤ A*s ∧ |shift s x i| ≤ A*s := by
  have hu := (max_le_iff.mp hx).2
  have hw (y : ℝ) (j : Fin 4) : |y / width j| ≤ |y| := by
    have h : 1 ≤ width j := DigitsReal.width_ge j
    rw [abs_div,abs_of_pos (by linarith : 0 < width j),div_le_iff₀ (by linarith : 0 < width j)]
    exact le_mul_of_one_le_right (abs_nonneg _) h
  constructor
  · rw [inc,abs_mul,abs_of_pos hs,mul_comm A s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact (abs_sub _ _).trans ((add_le_add (hw _ _) (hw _ _)).trans (by linarith))
  · rw [shift,mul_div_assoc,abs_mul,abs_of_pos hs,mul_comm A s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact (hw _ _).trans (by linarith [abs_nonneg (W x)])

def Readings.measured {τ : ℝ} (r : Readings τ A s x d)
    (hA : 2 ≤ A) (hs : 0 < s) (hs' : s ≤ 1) (ht : A*s^2 ≤ 1/2)
    (hx : mass x ≤ 1) : Measured τ A s d (inc s x) (shift s x) := by
  have hpos : 0 < A := by linarith
  have hp (i : Fin 3) : 1/2 ≤ |weights r.g i| ∧ |weights r.g i| ≤ 2 := by
    have hh := (r.products i).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.le hs' (by decide : (2:ℕ) ≤ 3)) hpos.le).trans ht)
    rw [abs_le] at hh
    rw [abs_of_nonneg (by linarith : 0 ≤ weights r.g i)]
    constructor <;> linarith
  refine ⟨weights r.g,r.p,slope r.g,fun i e => (r.obs e).y i,fun i e => (r.obs e).mem i,
    fun i => (size_inc hs hA hx i).1,fun i => (size_inc hs hA hx i).2,
    r.products,r.pw,r.derivative,?_,?_⟩
  · intro e
    exact ((r.obs e).equation (by positivity) (fun i => (hp i).2)
      (r.derivative.trans (by linarith))).trans (by linarith [show 0 ≤ A*s^4 by positivity])
  · intro i e
    have he := (r.obs e).coordinate_bound (by positivity) (by positivity)
      (fun j => (hp j).1) i
    exact he.trans (by
      have hn : 0 ≤ ∑ j, |r.p j * ((r.obs e).y j).2| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.le hs' (by decide : (2:ℕ) ≤ 4)) hpos.le
      linarith only [hh,mul_le_mul_of_nonneg_right hA hn,show 0 ≤ A*s^2 by positivity])

#print axioms Reading.equation
#print axioms Reading.coordinate_bound
#print axioms Readings.measured

def EndData (Δ : ℝ) (v : LinkScalars) : Prop :=
  (∀ e, ∃ (y z : ℝ) (i j : Fin 4), |y - digit i| ≤ 2*Δ ∧ |z - digit j| ≤ 2*Δ ∧
    |z| ≤ 21/10 ∧ |y - z - v e z| ≤ Δ/2) ∧
  ∀ e t, |t| ≤ 21/10 → DifferentiableAt ℝ (v e) t ∧ |deriv (v e) t| ≤ Δ/5

theorem EndData.ends {v : LinkScalars} (hΔ : 0 < Δ) (h : EndData Δ v) : Ends Δ v := by
  have osc (e : Fin 4) (t : ℝ) (ht : |t| ≤ 21/10) : |v e t - v e 0| ≤ Δ/2 := by
    have hc := convex_Icc (𝕜 := ℝ) (-(21/10):ℝ) (21/10)
    have he := hc.norm_image_sub_le_of_norm_deriv_le (f := v e)
      (fun u hu => (h.2 e u (abs_le.mpr hu)).1)
      (fun u hu => (show ‖deriv (v e) u‖ ≤ Δ/5 by
        rw [Real.norm_eq_abs]; exact (h.2 e u (abs_le.mpr hu)).2))
      (show (0:ℝ) ∈ Set.Icc (-(21/10):ℝ) (21/10) by norm_num) (abs_le.mp ht)
    rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at he
    linarith [mul_le_mul_of_nonneg_left ht hΔ.le]
  constructor
  · intro e
    obtain ⟨y,z,i,j,hy,hz,ht,he⟩ := h.1 e
    refine ⟨y,z,i,j,hy,hz,?_⟩
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp (osc e z ht)]
  · intro e t ht
    exact (osc e t ht).trans (by linarith)

/-- Data from four observed chains, four comparison chains, and the
pointwise derivative and free-end errors of their new links. -/
def RawLocal (q : Data Δ) (A s ε : ℝ) (a : Seed) (vs : List Carry.Visit)
    (w : ℕ → LinkScalars) : Prop :=
  SmallLinks ε (w 0) ∧
  ∀ i, Ready s ε a vs w i →
    let x := atLevel s a i 0
    CarryTrace.Circuit (i+1) (Carry.layer vs i) ∧
    Nonempty (Readings q.τ A s x (centerD (w i))) ∧
    Nonempty (Comparison q.response A s x (centerD (w i)) (weightedD (centerD (w (i+1))))) ∧
    EndData Δ (w (i+1))

theorem RawLocal.local_data (hΔ : 0 < Δ) (hA : 2 ≤ A) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : A*s^2 ≤ 1/2) (h : RawLocal q A s ε a vs w) : Local q A s ε a vs w := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨hc,⟨r⟩,hd,he⟩ := h.2 i hi
  have hv : mass (Switch.trace s a (fun _ => 0) i) ≤ 1 := by
    rw [mass_eq]
    exact hi.1 i le_rfl
  exact ⟨hc,⟨r.measured hA hs hs' ht hv⟩,hd,he.ends hΔ⟩

theorem uniform_raw (q : Data Δ) (hΔ : 0 < Δ) (hb : 0 < b) (ε θ : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ᶠ a in 𝓝 (base b θ), ∀ (vs : List Carry.Visit) w,
      RawLocal q A s ε a vs w → Global.Sampled q s A B ε a vs := by
  filter_upwards [uniform_near q hb ε θ,eventually_ge_atTop (2:ℝ)] with A hm hA
  obtain ⟨B,hB⟩ := hm
  refine ⟨B,?_⟩
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hc : Continuous (fun s : ℝ => A*s^2) := by fun_prop
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, A*s^2 ≤ 1/2 :=
    ((hc.tendsto 0).eventually (eventually_le_nhds
      (show A*(0:ℝ)^2 < 1/2 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,hs',ht,hB] with s hp hu hv hh
  filter_upwards [hh] with a ha vs w h
  exact ha vs w (h.local_data hΔ hA hp hu hv)

#print axioms EndData.ends
#print axioms uniform_raw

end Closing.StripStep
