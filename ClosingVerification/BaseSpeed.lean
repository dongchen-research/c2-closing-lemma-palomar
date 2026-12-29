module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ClosingVerification.BaseSpeedDefs

@[expose] public section
/-! Joining positive smooth speeds by two transitions with a gentle
affine middle piece. Smooth interpolation is exact on collars of all
the prescribed closed intervals, including degenerate intervals. -/
noncomputable section
namespace Closing.Speed
open scoped Manifold ContDiff
open Set Filter Topology

structure Segment where
  a : ℝ
  b : ℝ
  f : ℝ → ℝ

def Ordered : List Segment → Prop
  | [] => True
  | [_] => True
  | p::q::l => p.b < q.a ∧ p.f p.b < q.f q.a ∧ Ordered (q::l)

def Regular (f : ℝ → ℝ) := ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ Function.Surjective f

def Good (p : Segment) := p.a ≤ p.b ∧ Regular p.f

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem line (r m : ℝ) (hm : 0 < m) :
    Regular (fun x => r + m*x) := by
  refine ⟨by fun_prop,?_,?_⟩
  · intro x
    simpa using hm
  · intro y
    refine ⟨(y-r)/m,?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hm.ne']
    ring

theorem good_affine {r m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (he : ∀ x, f x = r + m*x) : Good ⟨a,b,f⟩ := by
  rw [funext he]
  exact ⟨hab,line r m hm⟩

private theorem pos_blend {t u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (1-t)*u + t*v := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]
    simpa using hu
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hu.le) (mul_pos h hv)

private def blend (t : ℝ → ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  (1-t x)*f x + t x*g x

private theorem deriv_blend (hf : Regular f) (hg : Regular g)
    {t : ℝ → ℝ} (h : ContDiff ℝ ∞ t) (x : ℝ) (ht : t x ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ deriv t x * (g x - f x)) : 0 < deriv (blend t f g) x := by
  have h₁ := (hf.1.differentiable (by simp) x).hasDerivAt
  have h₂ := (hg.1.differentiable (by simp) x).hasDerivAt
  have h₃ := (h.differentiable (by simp) x).hasDerivAt
  have he : HasDerivAt (blend t f g)
      (-deriv t x * f x + (1 - t x) * deriv f x + (deriv t x * g x + t x * deriv g x)) x :=
    ((h₃.const_sub 1).mul h₁).add (h₃.mul h₂)
  rw [he.deriv]
  linarith only [hd,pos_blend ht (hf.2.1 x) (hg.2.1 x)]

private theorem bridge (hf : Regular f) (hg : Regular g)
    {s t : ℝ} (ha : a < s) (hst : s < t) (hb : t < b)
    (h : ∀ x ∈ Icc s t, f x ≤ g x) :
    ∃ q, Regular q ∧ (∀ x ≤ a, q =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, q =ᶠ[𝓝 x] g) := by
  let k (x : ℝ) := Real.smoothTransition ((x-s)/(t-s))
  have hp := sub_pos.mpr hst
  have hk : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hm : Monotone k := Real.smoothTransition.monotone.comp (by
    intro x y hxy
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hp.le)
  have hl (x : ℝ) (hx : x < s) : blend k f g =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    have hz : k y = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hp.le)
    simp [blend,hz]
  have hr (x : ℝ) (hx : t < x) : blend k f g =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have ho : k y = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hp).mpr (by linarith))
    simp [blend,ho]
  have hc : ContDiff ℝ ∞ (blend k f g) :=
    ((contDiff_const.sub hk).mul hf.1).add (hk.mul hg.1)
  refine ⟨blend k f g,⟨hc,?_,?_⟩,fun x hx => hl x (hx.trans_lt ha),
    fun x hx => hr x (hb.trans_le hx)⟩
  · intro x
    rcases lt_or_ge x s with hs|hs
    · rw [(hl x hs).deriv_eq]; exact hf.2.1 _
    rcases lt_or_ge t x with ht|ht
    · rw [(hr x ht).deriv_eq]; exact hg.2.1 _
    exact deriv_blend hf hg hk x
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      (mul_nonneg hm.deriv_nonneg (sub_nonneg.mpr (h _ ⟨hs,ht⟩)))
  · intro y
    obtain ⟨x,hx⟩ := hf.2.2 y
    obtain ⟨z,hz⟩ := hg.2.2 y
    refine intermediate_value_univ (min x a) (max z b) hc.continuous ?_
    constructor
    · rw [(hl _ ((min_le_right _ _).trans_lt ha)).self_of_nhds,← hx]
      exact (strictMono_of_deriv_pos hf.2.1).monotone (min_le_left _ _)
    · rw [(hr _ (hb.trans_le (le_max_right _ _))).self_of_nhds,← hz]
      exact (strictMono_of_deriv_pos hg.2.1).monotone (le_max_left _ _)

private theorem bridge_at (hf : Regular f) (hg : Regular g)
    {u : ℝ} (hab : a < b) (hu : u ∈ Icc a b) (h : f u < g u) :
    ∃ q, Regular q ∧ (∀ x ≤ a, q =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, q =ᶠ[𝓝 x] g) := by
  obtain ⟨δ,hδ,hfg⟩ := Metric.eventually_nhds_iff.mp
    (hf.1.continuous.continuousAt.eventually_lt hg.1.continuous.continuousAt h)
  have hj : max a (u-δ) < min b (u+δ) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    obtain ⟨ha,hb⟩ := hu
    exact ⟨⟨hab,by linarith⟩,⟨by linarith,by linarith⟩⟩
  obtain ⟨s,h₁,h₂⟩ := exists_between hj
  obtain ⟨t,h₃,h₄⟩ := exists_between h₂
  obtain ⟨ha,hs⟩ := max_lt_iff.mp h₁
  obtain ⟨hb,ht⟩ := lt_min_iff.mp h₄
  refine bridge hf hg ha h₃ hb ?_
  rintro x ⟨hx,hx'⟩
  apply le_of_lt
  apply hfg
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem join (hf : Regular f) (hg : Regular g) (hab : a < b) (h : f a < g b) :
    ∃ q, Regular q ∧ (∀ x ≤ a, q =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, q =ᶠ[𝓝 x] g) := by
  let m := (g b-f a)/(2*(b-a))
  let r := f a + (g b-f a)/4 - m*a
  let u (x : ℝ) := r + m*x
  have hm : 0 < m := div_pos (sub_pos.mpr h) (by linarith)
  have hu : Regular u := line r m hm
  have ha : f a < u a := by unfold u r; linarith
  have hb : u b < g b := by
    have he : m * (2*(b-a)) = g b - f a := div_mul_cancel₀ _ (by linarith)
    unfold u r
    linarith
  have hd : a < (a+b)/2 := by linarith
  have hd' : (a+b)/2 < b := by linarith
  obtain ⟨v,hv,hv₁,hv₂⟩ := bridge_at hf hu hd ⟨le_rfl,hd.le⟩ ha
  have he : v b < g b := by rw [(hv₂ _ hd'.le).self_of_nhds]; exact hb
  obtain ⟨w,hw,hw₁,hw₂⟩ := bridge_at hv hg hd' ⟨hd'.le,le_rfl⟩ he
  exact ⟨w,hw,fun x hx => (hw₁ x (hx.trans hd.le)).trans (hv₁ x hx),hw₂⟩

private theorem ordered_first (p : Segment) (l : List Segment)
    (ho : Ordered (p::l)) (hg : ∀ q ∈ p::l, Good q) :
    ∀ q ∈ p::l, p.a ≤ q.a := by
  induction l generalizing p with
  | nil => simp
  | cons r l ih =>
    have h : p.b < r.a ∧ p.f p.b < r.f r.a ∧ Ordered (r::l) := ho
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_rfl
    have hb := (hg p (by simp)).1
    have hn := ih r h.2.2 (fun s hs => hg s (List.mem_cons_of_mem _ hs)) q hq
    exact (hb.trans h.1.le).trans hn

theorem regular_id : Regular id := by
  refine ⟨contDiff_id,?_,Function.surjective_id⟩
  simp

theorem interpolate (l : List Segment) (ho : Ordered l) (hg : ∀ p ∈ l, Good p) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ Function.Surjective f ∧
    ∀ p ∈ l, ∀ x ∈ Icc p.a p.b, f =ᶠ[𝓝 x] p.f := by
  induction l with
  | nil => exact ⟨id,regular_id.1,regular_id.2.1,regular_id.2.2,by simp⟩
  | cons p l ih =>
    have hp := (hg p (by simp)).2
    cases l with
    | nil =>
      refine ⟨p.f,hp.1,hp.2.1,hp.2.2,?_⟩
      intro q hq x _
      rw [List.mem_singleton.mp hq]
    | cons q l =>
      have h : p.b < q.a ∧ p.f p.b < q.f q.a ∧ Ordered (q::l) := ho
      have ht : ∀ r ∈ q::l, Good r := fun r hr => hg r (List.mem_cons_of_mem _ hr)
      obtain ⟨g,hg₁,hg₂,hg₃,hh⟩ := ih h.2.2 ht
      have hj : p.f p.b < g q.a := by
        have he := hh q (by simp) q.a ⟨le_rfl,(ht q (by simp)).1⟩
        rw [he.self_of_nhds]
        exact h.2.1
      obtain ⟨v,hv,hv₁,hv₂⟩ := join hp ⟨hg₁,hg₂,hg₃⟩ h.1 hj
      refine ⟨v,hv.1,hv.2.1,hv.2.2,?_⟩
      intro r hr x hx
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hv₁ x hx.2
      exact (hv₂ x ((ordered_first _ _ h.2.2 ht r hr).trans hx.1)).trans (hh r hr x hx)

def diffeo (f : ℝ → ℝ) (hf : Regular f) : ℝ ≃ₘ[ℝ] ℝ := by
  let h := (StrictMono.orderIsoOfSurjective f (strictMono_of_deriv_pos hf.2.1) hf.2.2).toHomeomorph
  have hi : ContDiff ℝ ∞ h.symm := h.contDiff_symm_deriv
    (f' := deriv f) (fun x => (hf.2.1 x).ne')
    (fun x => (hf.1.differentiable (by simp) x).hasDerivAt) hf.1
  exact ⟨h.toEquiv,contMDiff_iff_contDiff.mpr hf.1,contMDiff_iff_contDiff.mpr hi⟩

private theorem fixed_regular (hf : Regular f) (hg : Regular g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Regular (blend (fun _ => t) f g) := by
  have hc : ContDiff ℝ ∞ (blend (fun _ => t) f g) :=
    (contDiff_const.mul hf.1).add (contDiff_const.mul hg.1)
  refine ⟨hc,fun x => deriv_blend hf hg contDiff_const x ht (by simp),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hf.2.2 y
  obtain ⟨z,hz⟩ := hg.2.2 y
  have mf := (strictMono_of_deriv_pos hf.2.1).monotone
  have mg := (strictMono_of_deriv_pos hg.2.1).monotone
  have ht' := sub_nonneg.mpr ht.2
  have he : (1-t)*y+t*y = y := by ring
  refine intermediate_value_univ (min x z) (max x z) hc.continuous ?_
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left ((mf (min_le_left x z)).trans_eq hx) ht')
      (mul_le_mul_of_nonneg_left ((mg (min_le_right x z)).trans_eq hz) ht.1)).trans_eq he
  · exact he.ge.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hx.ge.trans (mf (le_max_left x z))) ht')
      (mul_le_mul_of_nonneg_left (hz.ge.trans (mg (le_max_right x z))) ht.1))

theorem path (hf : Regular f) :
    ∃ F : ℝ → ℝ ≃ₘ[ℝ] ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) ∧
      (∀ x, F 0 x = x) ∧ (F 1 : ℝ → ℝ) = f := by
  let t := Real.smoothTransition
  have ht (s : ℝ) : t s ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  refine ⟨fun s => diffeo _ (fixed_regular regular_id hf (ht s)),?_,?_,?_⟩
  · have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => t z.1) :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hc).mul contDiff_snd).add (hc.mul (hf.1.comp contDiff_snd))
  · intro x
    change (1-t 0)*x+t 0*f x = x
    simp [t]
  · funext x
    change (1-t 1)*x+t 1*f x = f x
    simp [t]

theorem isotopy (l : List Segment) (ho : Ordered l) (hg : ∀ p ∈ l, Good p) :
    ∃ F : ℝ → ℝ ≃ₘ[ℝ] ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) ∧
      (∀ x, F 0 x = x) ∧ ∀ p ∈ l, ∀ x ∈ Icc p.a p.b, (F 1 : ℝ → ℝ) =ᶠ[𝓝 x] p.f := by
  obtain ⟨f,hf,hd,hs,he⟩ := interpolate l ho hg
  obtain ⟨F,hF,h₀,h₁⟩ := path ⟨hf,hd,hs⟩
  exact ⟨F,hF,h₀,by rw [h₁]; exact he⟩

#print axioms interpolate
#print axioms isotopy
end Closing.Speed

