module

public import ClosingVerification.BaseTraps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Compare all four legs of the fold with the inverse local maps. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold
open Local Speed Angular

def rows (r : Rates) (x u w : ℝ) : Fin 4 → X :=
  ![(14+(1-x)/r.σ,1/2-16*r.σ*u,16*r.σ*w),
    (2+(2-x)/r.b,-r.σ*u,r.σ*w),
    (x-6,-1/2+u/16,w/16),
    (14+(x-14)/r.σ,r.b*((-3*u+4*w)/5),r.b*((-4*u-3*w)/5))]

def physical (s : Formulas) (i : Fin 4) (p : Base) :=
  s.backwards i (baseRead (target i) p).1 (baseRead (target i) p).2

theorem coords (s : Formulas) (i : Fin 4) (p : Base) :
    physical s i p = pack3 (rows s.rates (p 0) (p 1) (p 2) i) := by
  apply (show Function.LeftInverse pack3 unpack3 from pack_unpack).injective
  rw [unpack_pack]
  let u := p 1
  let w := p 2
  let x := p 0
  let b := s.rates.b
  let σ := s.rates.σ
  fin_cases i
  · change (((2-x)-1)/σ+14,(2:ℝ)⁻¹ * (σ * (-(32*u))+1),(2:ℝ)⁻¹ * (σ*(32*w)+0)) =
      (14+(1-x)/σ,1/2-16*σ*u,16*σ*w)
    apply Prod.ext <;> [skip; apply Prod.ext] <;> dsimp only <;> ring
  · change (2-(-(2-x)/b),(32:ℝ)⁻¹ * (-(-(σ * (-(32*u))))),(32:ℝ)⁻¹ * (σ*(32*w))) =
      (2+(2-x)/b,-σ*u,σ*w)
    apply Prod.ext <;> [skip; apply Prod.ext] <;> dsimp only <;> ring
  · change (2-(-6-(x-14)),(32:ℝ)⁻¹ * (-(-(2*u)+16*1)),(32:ℝ)⁻¹ * (2*w+16*0)) =
      (x-6,-1/2+u/16,w/16)
    apply Prod.ext <;> [skip; apply Prod.ext] <;> dsimp only <;> ring
  · change ((x-14)/σ+14,(2:ℝ)⁻¹ * ((-3*(b*(2*u))+4*(b*(2*w)))/5),
      (2:ℝ)⁻¹ * ((-4*(b*(2*u))-3*(b*(2*w)))/5)) =
      (14+(x-14)/σ,b*((-3*u+4*w)/5),b*((-4*u-3*w)/5))
    apply Prod.ext <;> [skip; apply Prod.ext] <;> dsimp only <;> ring

variable {r : Rates} {x u w : ℝ} {f : ℝ → ℝ}

theorem strict_rad (h : Small r) (x : ℝ) : radius r x ∈ Ioo (0:ℝ) (1/10) := by
  have aux {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/10)) (hb : b ∈ Ioo (0:ℝ) (1/10)) (t : ℝ) :
      mix a b t ∈ Ioo (0:ℝ) (1/10) :=
    convex_Ioo _ _ ha hb (sub_nonneg.mpr (ramp_bounds t).2) (ramp_bounds t).1 (by ring)
  exact aux (aux (aux ⟨by linarith [r.hσ],by linarith [h.σ]⟩
    ⟨r.hσ,by linarith [h.σ]⟩ _) ⟨by norm_num,by norm_num⟩ _)
    ⟨r.hb,by linarith [h.b]⟩ _

theorem strict_v (h : Small r) (x : ℝ) (hu : |u| ≤ 1) (hw : |w| ≤ 1) :
    |v r x u w| < 1/10 := by
  rcases le_total x 11 with hx|hx
  · have hr := strict_rad h x
    rw [(straight r hx u w).1,abs_mul,abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hu).trans_lt hr.2
  have hl : |cos (angle x)*u+sin (angle x)*w| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [(mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one (angle x))).trans hu,
      (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one (angle x))).trans hw]
  rw [v,abs_mul,r3 r hx,abs_of_pos r.hb]
  linarith [mul_le_mul_of_nonneg_left hl r.hb.le,h.b]

def safe (r : Rates) : Fin 4 → Set ℝ :=
  ![{x | x < 5/4 ∧ 15/4 < 14+(1-x)/r.σ},
    {x | (7/4 < x ∧ x < 3) ∧ (-1 < 2+(2-x)/r.b ∧ 2+(2-x)/r.b < 13/4)},
    {x | 5 < x ∧ x < 37/4},
    {x | 12 < x ∧ 15/4 < 14+(x-14)/r.σ}]

theorem safe_open (r : Rates) (i : Fin 4) : IsOpen (safe r i) := by
  have ha {p q : ℝ → Prop} (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) :
      IsOpen {x | p x ∧ q x} := hp.inter hq
  fin_cases i <;> norm_num [safe] <;> repeat' first | apply ha | apply isOpen_lt <;> fun_prop

theorem safe_sub (h : Small r) (i : Fin 4) : zone r.b r.σ i ⊆ safe r i := by
  intro x hx
  fin_cases i <;> norm_num [zone,safe] at hx ⊢
  · have ha : -10 ≤ (1-x)/r.σ := (le_div_iff₀ r.hσ).mpr (by linarith)
    exact ⟨by linarith [h.σ],by linarith⟩
  · have ha : -2 ≤ (2-x)/r.b := (le_div_iff₀ r.hb).mpr (by linarith)
    have hb : (2-x)/r.b ≤ 1 := (div_le_iff₀ r.hb).mpr (by linarith)
    exact ⟨⟨by linarith [h.b],by linarith [h.b]⟩,by constructor <;> linarith⟩
  · constructor <;> linarith
  · have ha : -10 ≤ (x-14)/r.σ := (le_div_iff₀ r.hσ).mpr (by linarith)
    exact ⟨by linarith [h.σ],by linarith⟩

theorem compute (i : Fin 4) (hx : x ∈ safe r i) (he : f x = row r.b r.σ i x)
    (hv : |v r x u w| ≤ 1/10) : mapping r f (x,u,w) = rows r x u w i := by
  unfold mapping
  dsimp only
  fin_cases i <;> norm_num [safe,row,rows] at hx he ⊢
  · obtain ⟨a,c⟩ := upper (by linarith [hx.2] : f x ≤ -3/4) hv
    have hb := drift_Q (by linarith [hx.2] : 15/4 ≤ out (f x) (v r x u w))
    have hs := straight r (by linarith [hx.1] : x ≤ 11) u w
    rw [c,hb,a,he,hs.1,hs.2,r0 r hx.1.le]
    exact ⟨by ring,by ring,by ring⟩
  · obtain ⟨a,c⟩ := upper (by linarith [hx.2.1] : f x ≤ -3/4) hv
    have hb := drift_P (by linarith [hx.2.2] : out (f x) (v r x u w) ≤ 13/4)
    have hs := straight r (by linarith [hx.1.2] : x ≤ 11) u w
    rw [c,hb,a,he,hs.1,hs.2,r1 r hx.1.1.le hx.1.2.le]
    exact ⟨by ring,by ring,by ring⟩
  · obtain ⟨a,c⟩ := lower (by linarith : 3/4 ≤ f x) hv
    have hb := drift_P (by linarith : out (f x) (v r x u w) ≤ 13/4)
    have hs := straight r (by linarith : x ≤ 11) u w
    rw [c,hb,a,he,hs.1,hs.2,r2 r (by linarith) (by linarith)]
    exact ⟨by ring,by ring,by ring⟩
  · obtain ⟨a,c⟩ := lower (by linarith [hx.2] : 3/4 ≤ f x) hv
    have hb := drift_Q (by linarith [hx.2] : 15/4 ≤ out (f x) (v r x u w))
    have hs := rotated r hx.1.le u w
    rw [c,hb,a,he,hs.1,hs.2]
    exact ⟨by ring,by ring,by ring⟩

end Closing.Fold
