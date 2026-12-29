module

public import ClosingVerification.NominalRows

@[expose] public section
/-! Cone estimates in normalized readMark coordinates. -/
noncomputable section
namespace Closing.Fold.Exponent
open Local Angular LinkRound Nominal Tuning
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def Plus (x : Ends) : Prop := ‖x‖ ≤ ‖x.2.2‖
def Minus (x : Ends) : Prop := ‖x‖ ≤ ‖x.2.1‖
def Growth (m : ℕ) (x y : Ends) : Prop :=
  (Plus x → Plus y ∧ 2^m * ‖x‖ ≤ ‖y‖) ∧
  (Minus y → Minus x ∧ 2^m * ‖y‖ ≤ ‖x‖)

theorem Growth.trans {x y z : Ends} {m n : ℕ} (hf : Growth m x y) (hg : Growth n y z) :
    Growth (m+n) x z := by
  constructor
  · intro hx
    obtain ⟨hy,hxy⟩ := hf.1 hx
    obtain ⟨hz,hyz⟩ := hg.1 hy
    refine ⟨hz,?_⟩
    rw [add_comm,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans hyz
  · intro hz
    obtain ⟨hy,hyz⟩ := hg.2 hz
    obtain ⟨hx,hxy⟩ := hf.2 hy
    refine ⟨hx,?_⟩
    rw [pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hyz (by positivity)).trans hxy

theorem Growth.zero (x : Ends) : Growth 0 x x := by simp [Growth]

def mixed (x y : Ends) := max ‖x.1‖ (max ‖x.2.1‖ ‖y.2.2‖)

private theorem kernel {x y : Ends} {m : ℕ}
    (hu : 2^m * ‖x.2.2‖ ≤ mixed x y / 64)
    (hs : 2^m * ‖y.2.1‖ ≤ mixed x y / 64)
    (hx : ‖x.1‖ ≤ 4 * ‖y.1‖ + mixed x y / 16)
    (hy : ‖y.1‖ ≤ 4 * ‖x.1‖ + mixed x y / 16) :
    Growth m x y := by
  have h0 : 0 ≤ mixed x y := (norm_nonneg _).trans (le_max_left _ _)
  have hg : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have h1 := (le_mul_of_one_le_left (norm_nonneg _) hg).trans hu
  have h2 := (le_mul_of_one_le_left (norm_nonneg _) hg).trans hs
  constructor
  · intro h
    have h' : ‖x‖ ≤ mixed x y / 64 := le_trans h h1
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at h'
    have e : mixed x y ≤ ‖y.2.2‖ := by
      by_contra! h3
      have h4 : max ‖x.1‖ (max ‖x.2.1‖ ‖y.2.2‖) < mixed x y :=
        max_lt (by linarith [h'.1,norm_nonneg y.2.2])
          (max_lt (by linarith [h'.2.1,norm_nonneg y.2.2]) h3)
      exact lt_irrefl _ h4
    have lo : mixed x y ≤ ‖y‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      exact e.trans ((le_max_right _ _).trans (le_max_right _ _))
    constructor
    · unfold Plus
      rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
      exact ⟨by linarith [h'.1],by linarith,le_rfl⟩
    · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (hu.trans (by linarith))
  · intro h
    have h' : ‖y‖ ≤ mixed x y / 64 := le_trans h h2
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at h'
    have e : mixed x y ≤ ‖x.2.1‖ := by
      by_contra! h3
      have h4 : max ‖x.1‖ (max ‖x.2.1‖ ‖y.2.2‖) < mixed x y :=
        max_lt (by linarith [h'.1,norm_nonneg x.2.1])
          (max_lt h3 (by linarith [h'.2.2,norm_nonneg x.2.1]))
      exact lt_irrefl _ h4
    have lo : mixed x y ≤ ‖x‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      exact e.trans ((le_max_left _ _).trans (le_max_right _ _))
    constructor
    · unfold Minus
      rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
      exact ⟨by linarith [h'.1],le_rfl,by linarith⟩
    · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (hs.trans (by linarith))


/-- Exact linearized cell equations between normalized mark coordinates.
The middle arguments of the cell scale by the stable radii. -/
structure Cross (r t h : ℝ) (n : ℕ) (x y : Ends) (w : Arguments) (q : Ends) : Prop where
  weak : r^n * w.1 = h * x.1
  past : r^n * ‖w.2.1‖ ≤ ‖x.2.1‖
  future : r^n * ‖w.2.2‖ ≤ ‖y.2.2‖
  out : y.1 = r^n * q.1
  left : y.2.1 = t^n • q.2.1
  right : x.2.2 = t^n • q.2.2

def Control (r t : ℝ) (n : ℕ) (x y : Ends) : Prop :=
  Growth (Unfold.gap n) x y ∧
  (‖x‖ = ‖x.1‖ → ‖y‖ = ‖y.1‖ →
    ‖x‖ ≤ 8*‖y‖ ∧ ‖y‖ ≤ 8*‖x‖ ∧ r^n*‖x.2.2‖ ≤ t^n*‖x‖ ∧ r^n*‖y.2.1‖ ≤ t^n*‖y‖)

theorem Cross.estimates {r t h : ℝ} {n : ℕ} {x y : Ends} {w : Arguments} {q : Ends}
    (hc : Cross r t h n x y w q)
    (hr : 0 < r) (ht : 0 < t) (htr : 256*t ≤ r)
    (h₁ : 1/2 ≤ h) (h₂ : h ≤ 2) {d : ℝ} (hd : 1/2 ≤ d) (hd' : d ≤ 2)
    (he : ‖q - ((d*w.1,0,0) : Ends)‖ ≤ 1/2048 * ‖w‖) :
    Control r t n x y := by
  have h0 : 0 ≤ mixed x y := (norm_nonneg _).trans (le_max_left _ _)
  have hx : ‖x.1‖ ≤ mixed x y := le_max_left _ _
  have hl : ‖x.2.1‖ ≤ mixed x y := (le_max_left _ _).trans (le_max_right _ _)
  have hu : ‖y.2.2‖ ≤ mixed x y := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < h := by linarith
  have hd0 : 0 < d := by linarith
  have hweak : r^n * ‖w.1‖ = h * ‖x.1‖ := by
    simpa only [norm_mul,Real.norm_eq_abs,abs_of_pos (pow_pos hr n),abs_of_pos hp] using
      congrArg norm hc.weak
  have hw : r^n * ‖w‖ ≤ 2 * mixed x y := by
    rw [Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ (by positivity),
      mul_max_of_nonneg _ _ (by positivity),max_le_iff,max_le_iff,hweak]
    exact ⟨mul_le_mul h₂ hx (norm_nonneg _) (by norm_num),
      by linarith [hc.past],by linarith [hc.future]⟩
  have hdist : r^n * ‖q - ((d*w.1,0,0) : Ends)‖ ≤ mixed x y/1024 := by
    linarith only [hw,mul_le_mul_of_nonneg_left he (pow_pos hr n).le]
  rw [Prod.norm_def,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Prod.snd_sub,Prod.fst_sub,
    sub_zero,sub_zero,mul_max_of_nonneg _ _ (pow_pos hr n).le,
    mul_max_of_nonneg _ _ (pow_pos hr n).le,max_le_iff,max_le_iff] at hdist
  have hs : 2^Unfold.gap n * t^n ≤ 16 * r^n := by
    rw [Unfold.gap,pow_add,pow_mul,mul_comm _ ((2:ℝ)^4),mul_assoc,← mul_pow]
    norm_num
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsub : ‖y.1 - d*(h*x.1)‖ ≤ mixed x y /1024 := by
    rw [hc.out,←hc.weak,mul_left_comm d,←mul_sub,norm_mul,Real.norm_eq_abs,
       abs_of_pos (pow_pos hr n)]
    exact hdist.1
  have hab := (abs_norm_sub_norm_le _ _).trans hsub
  rw [norm_mul,norm_mul,Real.norm_eq_abs d,Real.norm_eq_abs h,abs_of_pos hd0,
    abs_of_pos hp,abs_le] at hab
  have hb : (1/2)*(1/2) ≤ d*h := mul_le_mul hd h₁ (by norm_num) hd0.le
  have hb' : d*h ≤ 2*2 := mul_le_mul hd' h₂ hp.le (by norm_num)
  have hlow : ‖x.1‖ ≤ 4 * ‖y.1‖ + mixed x y / 16 := by
    linarith only [hab.1,mul_le_mul_of_nonneg_right hb (norm_nonneg x.1),h0]
  have hhigh : ‖y.1‖ ≤ 4 * ‖x.1‖ + mixed x y / 16 := by
    linarith only [hab.2,mul_le_mul_of_nonneg_right hb' (norm_nonneg x.1),h0]
  refine ⟨kernel ?_ ?_ hlow hhigh,?_⟩
  · rw [hc.right,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht n),←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg q.2.2),hdist.2.2]
  · rw [hc.left,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht n),←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg q.2.1),hdist.2.1]
  · intro e f
    have hl' : ‖x.2.1‖ ≤ ‖x‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hu' : ‖y.2.2‖ ≤ ‖y‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hm : mixed x y ≤ ‖x‖ + ‖y‖ := max_le
      (e.ge.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (max_le (hl'.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (hu'.trans (le_add_of_nonneg_left (norm_nonneg _))))
    have hx' : ‖x‖ ≤ 8*‖y‖ := by linarith only [e,f,hm,hlow,norm_nonneg y]
    have hy' : ‖y‖ ≤ 8*‖x‖ := by linarith only [e,f,hm,hhigh,norm_nonneg x]
    refine ⟨hx',hy',?_,?_⟩
    · rw [hc.right,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht n),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hdist.2.2,hm,hy',norm_nonneg x]) (by positivity)
    · rw [hc.left,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht n),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hdist.2.1,hm,hx',norm_nonneg y]) (by positivity)


set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {n : ℕ} {x y : Ends} {w : Arguments} {q : Ends} {h : ℝ}

theorem scale_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Rows.Plan m) (n : ℕ) (a v : E × Y)
    (ha : u.radius n • a = ((m.r.σ*u.t) • v.1,(m.r.lam*u.t) • v.2)) :
    (s^4)^n * ‖a‖ ≤ ‖v‖ := by
  have hp := u.tpos
  have hp' := m.r.hσ
  have hl := m.r.hl
  have hf : u.v * ((s^4)^n * ‖a‖) ≤ u.radius n * ‖a‖ := by
    rw [Rows.Plan.radius,←mul_assoc]
    have h0 : s^4 ≤ u.a := by linarith [u.astart,show 0 ≤ s^4 by positivity]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h0 n) u.vpos.le)
      (norm_nonneg _)
  apply le_of_mul_le_mul_left _ u.vpos
  refine hf.trans ?_
  rw [←abs_of_pos (u.radius_pos n),←Real.norm_eq_abs,←norm_smul,ha,
    Prod.norm_def,Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (mul_pos hp' hp),abs_of_pos (mul_pos hl hp)]
  exact max_le (mul_le_mul u.sstart (le_max_left _ _) (norm_nonneg _) u.vpos.le)
    (mul_le_mul u.lstart (le_max_right _ _) (norm_nonneg _) u.vpos.le)

theorem Cross.of_scales (u : Rows.Plan m)
    (hw : (s^4)^n * w.1 = h * x.1)
    (hp : u.radius n • w.2.1 = ((m.r.σ*u.t) • x.2.1.1,(m.r.lam*u.t) • x.2.1.2))
    (hf : u.radius n • w.2.2 = ((m.r.σ*u.t) • y.2.2.1,(m.r.lam*u.t) • y.2.2.2))
    (ho : y.1 = (s^4)^n * q.1)
    (hl : y.2.1 = u.t^n • q.2.1)
    (hr : x.2.2 = u.t^n • q.2.2) :
    Cross (s^4) u.t h n x y w q :=
  ⟨hw,scale_bound u n w.2.1 x.2.1 hp,scale_bound u n w.2.2 y.2.2 hf,ho,hl,hr⟩


open LinkRound.Data (passage)
open DigitsReal (width)

theorem comparison_lower {i : Fin 3} {j : Fin 4}
    {r ϱ : ℝ} {D : Scalar} {P : Passages} (H : Round r ϱ D P)
    {y : ℝ} (hy : y ∈ good r i j) :
    1/2 ≤ deriv (passage r P i) y ∧ deriv (passage r P i) y ≤ 2 := by
  have hu : HasDerivAt (unchart r i) (1/(r*width i.castSucc)) y :=
    ((hasDerivAt_id' y).sub_const _).div_const _
  obtain ⟨hp,_,he⟩ := H.arc i.castSucc j (unchart r i y) hy
  have hv := (chart_deriv r i.succ (P i.castSucc (unchart r i y))).comp y
    (hp.hasDerivAt.comp y hu)
  have hr := H.small.rpos
  have ha := (width_bounds i.castSucc).1
  have hb := (width_bounds i.succ).1
  have hw : 0 < width i.castSucc := by linarith
  have hw' : 0 < width i.succ := by linarith
  have ht : 19/20 ≤ deriv (P i.castSucc) (unchart r i y) := by
    rw [abs_le] at he
    linarith [H.small.bound]
  constructor
  · change 1/2 ≤ deriv (Tuning.chart r i.succ ∘ P i.castSucc ∘ unchart r i) y
    rw [hv.deriv]
    calc
      _ ≤ r*width i.succ*(19/20*(1/(r*width i.castSucc))) := by
        field_simp
        linarith [(width_bounds i.castSucc).2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
  · exact (le_abs_self _).trans ((comparison_slope H hy).2.trans (by norm_num))

theorem near_scalar {i : Fin 3} {j : Fin 4}
    {r ϱ ε : ℝ} {D : Scalar} {P : Passages} (H : Round r ϱ D P)
    {g : Arguments → Ends} (hg : CellEstimate r ε P i j g)
    {z : Arguments} (hz : OnBranch r i j z) (w : Arguments) :
    ‖fderiv ℝ g z w - ((deriv (passage r P i) z.1 * w.1,0,0) : Ends)‖ ≤ ε * ‖w‖ := by
  have h₁ := (comparison_slope H (i := i) (j := j) (y := z.1) hz.1).1.hasDerivAt
  have h₂ : HasFDerivAt (fun u : Arguments => u.1)
      (ContinuousLinearMap.fst ℝ ℝ (Left × Right)) z :=
    (ContinuousLinearMap.fst ℝ ℝ (Left × Right)).hasFDerivAt
  have h₃ := (h₁.comp_hasFDerivAt z h₂).prodMk
    (hasFDerivAt_const ((0,0) : Left × Right) z (𝕜 := ℝ))
  have he : fderiv ℝ (comparison r P i) z w =
      ((deriv (passage r P i) z.1 * w.1,0,0) : Ends) := by
    have h₄ : fderiv ℝ (comparison r P i) z = _ := h₃.fderiv
    rw [h₄]
    rfl
  rw [←he]
  have hd := (hg.jets z hz).2.1.le
  rw [dist_eq_norm] at hd
  exact ((fderiv ℝ g z - fderiv ℝ (comparison r P i) z).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg w))


theorem Cross.control (u : Rows.Plan m) {i : Fin 3} {j : Fin 4} {g : Arguments → Ends}
    {z : Arguments} {D : Scalar}
    (hc : Cross (s^4) u.t h n x y w (fderiv ℝ g z w))
    (hg : CellEstimate (s^4) u.ε (passages u.A (s^4)) i j g)
    (hz : OnBranch (s^4) i j z)
    (H : Round (s^4) (s^10) D (passages u.A (s^4)))
    (h₁ : 1/2 ≤ h) (h₂ : h ≤ 2) :
    Control (s^4) u.t n x y := by
  obtain ⟨hl,hr⟩ := comparison_lower H (i := i) (j := j) (y := z.1) hz.1
  apply hc.estimates H.small.rpos u.tpos u.tsmall h₁ h₂ hl hr
  refine (near_scalar H hg hz w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  have hs : s^10 ≤ 1 := by linarith [H.small.bound]
  linarith [u.tiny,u.small,mul_le_mul_of_nonneg_left hs (show 0 ≤ s^4 by positivity)]

#print axioms Cross.control
#print axioms Cross.of_scales
end Closing.Fold.Exponent
