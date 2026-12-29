module

public import ClosingVerification.PerturbRowsObserve
public import ClosingVerification.PerturbArcMatch

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Strong comparison at the four centers. This evaluates the comparison
at the central inputs of the new row without assuming later bounds. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000
variable {s D A P H B W Δ τ C a p q t ρ v : ℝ}
  {d : Switch.Data Δ} {arc : Nominal.Arcs d} {x : StripStep.Entry}
  {f E J : Perturb.Arcs} {X : State} {g : CellsAt} {e k : Fin 4}

def input (X : State) (s τ q : ℝ) (g : CellsAt) (f : Perturb.Arcs) (e k : Fin 4) :=
  run (rows X (s^4) τ g e) (s^4) q f e (Tuning.center (s^4) e) k.val

def output (X : State) (s τ q : ℝ) (g : CellsAt) (f : Perturb.Arcs) (e k : Fin 4) :=
  let w := input X s τ q g f e k
  w+disp X s k w

def remainder (X : State) (s τ q : ℝ) (g : CellsAt) (f : Perturb.Arcs) (e k : Fin 4) :=
  output X s τ q g f e k - ((1+slopes X s k)*input X s τ q g f e k + centers X s k)

def lowInput (X : State) (s τ q : ℝ) (g : CellsAt) (f : Perturb.Arcs) (e : Fin 4) (i : Fin 3) :=
  output X s τ q g f e i.castSucc

def records (X : State) (s τ q : ℝ) (g : CellsAt) (f : Perturb.Arcs)
    (arc : Nominal.Arcs d) (E J : Perturb.Arcs) :=
  PerturbArc.lows arc s E J (lowInput X s τ q g f)

structure Comparison (X : State) (s τ p q t a A ρ H B D P W C : ℝ)
    (g : CellsAt) (f : Perturb.Arcs) (arc : Nominal.Arcs d) (x : StripStep.Entry)
    (E J : Perturb.Arcs) : Prop where
  step : Step X (s^4) s τ p q t a (sensitivity s) (error s) (hessian s D)
      (amplitude s B) (shiftBound A) H B (target s B) (bound s D) g f
  improved : Improved X s A ρ x
  central : PerturbArc.Central arc s (Window.U x) (Window.W x) τ C H W P (Window.z x) (Window.jet x) E J
  low : f = PerturbArc.family arc s (Window.U x) (Window.W x) E J
  large : 1 ≤ D
  coeff : 15*D ≤ P
  wide : 10+10*D ≤ W
  enough : 1200*roundConstant A ≤ W
  small : P*s ≤ 1
  start : |q/s^4-1| ≤ s^6
  finish : |s^4/p-1| ≤ s^6

namespace Comparison
variable (u : Comparison X s τ p q t a A ρ H B D P W C g f arc x E J)
include u

theorem one : s ≤ 1 := by
  have hs := u.step.region.s_pos
  linarith [u.small,mul_le_mul_of_nonneg_right u.coeff hs.le,
    mul_le_mul_of_nonneg_right u.large hs.le]

theorem place (e k : Fin 4) :
    |input X s τ q g f e k| ≤ 21/10 ∧
    |output X s τ q g f e k-digit e| ≤ H*s ∧ |output X s τ q g f e k| ≤ 2 := by
  have hs := u.step.source e
  have hr := u.step.cfg.pos
  have hpos := u.step.region.s_pos
  have ht := mul_nonneg u.step.region.shift hpos.le
  have hw : |input X s τ q g f e k-digit e| ≤ 6*s^4 + 2*(k.val:ℝ)*(shiftBound A*s) :=
    hs.run_bound (box_base hr e) k.val (by omega)
  have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
  have hh := mul_le_mul_of_nonneg_right hk ht
  have hd : |digit e| ≤ 1 := DigitsReal.digit_abs e
  have hx : |input X s τ q g f e k| ≤ 21/10 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hw,u.step.region.length,u.step.region.small,hr,
      ht,hh,abs_le.mp hd]
  have hy := u.step.improved k _ hx
  have hz : |output X s τ q g f e k-digit e| ≤ H*s := by
    simp only [output,add_sub_right_comm (input X s τ q g f e k)]
    exact (abs_add_le _ _).trans ((add_le_add hw hy).trans
      (by linarith only [u.step.region.length,hr,hh]))
  refine ⟨hx,hz,?_⟩
  rw [abs_le]
  constructor <;> linarith only [u.step.region.small,abs_le.mp hz,abs_le.mp hd]

theorem equation (e : Fin 4) (i : Fin 3) :
    input X s τ q g f e i.succ = lowInput X s τ q g f e i +
      Window.inc s x i + records X s τ q g f arc E J e i := by
  have he : input X s τ q g f e i.succ = f i e (lowInput X s τ q g f e i) := by
    unfold input
    rw [Fin.val_succ,run,dite_eq_left i.isLt]
    rfl
  rw [he,u.low]
  exact PerturbArc.low_eq_increment

theorem movement (e k : Fin 4) :
    |output X s τ q g f e k - input X s τ q g f e k - centers X s k| ≤ 3*D*s^3 := by
  have hs := u.step.region.s_pos
  have hd := zero_lt_one.trans_le u.large
  have hm := u.step.old.move hs (by unfold bound; positivity) k _ (u.place e k).1
  simp only [output,add_sub_cancel_left]
  exact hm.trans_eq (by unfold bound;ring)

theorem ingress (e : Fin 4) :
    |input X s τ q g f e 0 - (1-s^4)*digit e| ≤ s^6 ∧
    |input X s τ q g f e 0 - digit e| ≤ 2*s^3 := by
  have hs := u.step.region.s_pos
  have hd : |digit e| ≤ 1 := DigitsReal.digit_abs e
  have hc : |(1-s^4)*digit e| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_le]
      constructor <;> linarith [u.step.cfg.pos,u.step.cfg.narrow])).trans hd
  have he : |input X s τ q g f e 0 - (1-s^4)*digit e| ≤ s^6 := by
    change |q/s^4*((1-s^4)*digit e)-(1-s^4)*digit e| ≤ _
    rw [← sub_one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans u.start
  have hm : |s^4*digit e| ≤ s^4 := by
    rw [abs_mul,abs_of_pos u.step.cfg.pos]
    exact mul_le_of_le_one_right u.step.cfg.pos.le hd
  refine ⟨he,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hm,
    pow_le_pow_of_le_one hs.le u.one (by decide : (3:ℕ) ≤ 4),
    pow_le_pow_of_le_one hs.le u.one (by decide : (3:ℕ) ≤ 6)]

theorem center (e : Fin 4) (i : Fin 3) :
    |lowInput X s τ q g f e i - digit e - Window.shift s x i -
       s*StripStep.normalized s x (centers X s) i.castSucc| ≤ W*s^3 := by
  have hs := u.step.region.s_pos
  let v := centers X s
  let L := lowInput X s τ q g f e
  let T := fun i : Fin 3 => L i-digit e-Window.shift s x i-
    s*StripStep.normalized s x v i.castSucc
  let G := records X s τ q g f arc E J e
  have hu : ‖StripStep.normalized s x v‖ ≤ W := u.improved.norm.trans u.enough
  have hl (i : Fin 3) (hi : |T i| ≤ W*s^3) : |G i| ≤ s^3 := by
    have ht : |StripStep.normalized s x v i.castSucc| ≤ ‖StripStep.normalized s x v‖ :=
      by rw [← Real.norm_eq_abs];exact norm_le_pi_norm _ _
    have hh := u.central.error i e (L i) _ _ (u.place e i.castSucc).2.1 hi ht hu
    exact hh.1.trans (by linarith only [mul_le_mul_of_nonneg_right u.small (pow_pos hs 3).le])
  have h₀ : T 0 = L 0-digit e-v 0 := by
    norm_num [T,StripStep.normalized,extend,offset]
    field_simp; ring
  have h₁ : T 1 = T 0 + G 0 + (output X s τ q g f e 1-input X s τ q g f e 1-v 1) := by
    have hq : input X s τ q g f e 1 = output X s τ q g f e 0 + Window.inc s x 0 + G 0 :=
      u.equation e 0
    rw [hq]
    norm_num [T,L,lowInput,StripStep.normalized,extend,offset]
    field_simp; ring
  have h₂ : T 2 = T 1 + G 1 + (output X s τ q g f e 2-input X s τ q g f e 2-v 2) := by
    have hq : input X s τ q g f e 2 = output X s τ q g f e 1 + Window.inc s x 1 + G 1 :=
      u.equation e 1
    rw [hq]
    norm_num [T,L,lowInput,StripStep.normalized,extend,offset]
    field_simp; ring
  have hh := mul_le_mul_of_nonneg_right u.wide (pow_pos hs 3).le
  have hk := mul_le_mul_of_nonneg_right u.large (pow_pos hs 3).le
  have hv := (u.ingress e).2
  have h₃ (k) : |output X s τ q g f e k - input X s τ q g f e k - v k| ≤ 3*D*s^3 :=
    u.movement e k
  have h₄ : |L 0 - input X s τ q g f e 0 - v 0| ≤ 3*D*s^3 := h₃ 0
  have ha : |T 0| ≤ W*s^3 := by
    rw [h₀,abs_le]
    constructor <;> linarith only [hh,hk,abs_le.mp hv,abs_le.mp h₄,pow_pos hs 3]
  have hb : |T 1| ≤ W*s^3 := by
    rw [h₁,h₀,abs_le]
    constructor <;> linarith only [hh,hk,abs_le.mp hv,abs_le.mp h₄,pow_pos hs 3,
      abs_le.mp (hl 0 ha),abs_le.mp (h₃ 1)]
  have hc : |T 2| ≤ W*s^3 := by
    rw [h₂,h₁,h₀,abs_le]
    constructor <;> linarith only [hh,hk,abs_le.mp hv,abs_le.mp h₄,pow_pos hs 3,
      abs_le.mp (hl 0 ha),abs_le.mp (h₃ 1),abs_le.mp (hl 1 hb),abs_le.mp (h₃ 2)]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem composite (e : Fin 4) :
    CarryImprovement.round (centers X s) (slopes X s) (remainder X s τ q g f e)
      (Window.inc s x) (records X s τ q g f arc E J e) (input X s τ q g f e 0) =
      output X s τ q g f e 3 := by
  let w := input X s τ q g f e
  let y := output X s τ q g f e
  let d := centers X s
  let h := slopes X s
  let v := remainder X s τ q g f e
  let b := Window.inc s x
  let l := records X s τ q g f arc E J e
  have hj (k) : y k = (1+h k)*w k + d k + v k := by
    unfold y h w d v remainder
    ring
  have h₀ : w 1 = (1+h 0)*w 0 + d 0 + v 0 + b 0 + l 0 :=
    (show w 1 = y 0 + b 0 + l 0 from u.equation e 0).trans (by rw [hj])
  have h₁ : w 2 = (1+h 1)*w 1 + d 1 + v 1 + b 1 + l 1 :=
    (show w 2 = y 1 + b 1 + l 1 from u.equation e 1).trans (by rw [hj])
  have h₂ : w 3 = (1+h 2)*w 2 + d 2 + v 2 + b 2 + l 2 :=
    (show w 3 = y 2 + b 2 + l 2 from u.equation e 2).trans (by rw [hj])
  change CarryImprovement.round d h v b l (w 0) = y 3
  rw [hj 3,h₂,h₁,h₀]
  rfl

theorem transfer :
    (64*error s + 81*sensitivity s)/p ≤ s^6 := by
  have hs := u.step.region.s_pos
  have hr := u.step.cfg.pos
  have hb : s^4 ≤ 1 := by linarith [u.step.cfg.narrow]
  have hη : sensitivity s ≤ (s^4)^4 := pow_le_pow_of_le_one hr.le hb (by decide)
  have hm : (s^4)^2 ≤ s^6 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hs.le u.one (by decide)
  apply (div_le_iff₀ u.step.cfg.ppos).mpr
  have ht := mul_le_mul hm u.step.cfg.pmin (half_pos hr).le (pow_pos hs 6).le
  linarith only [u.step.cfg.error,hη,ht,
    mul_le_mul_of_nonneg_right u.step.cfg.small (pow_pos hr 3).le,pow_pos hr 3]

theorem terminal (v : ℝ) (e : Fin 4) :
    let Y := advance X (s^4) τ p q t a v g
    |s^4*Window.weightedD (centers Y s) e -
      (output X s τ q g f e 3-input X s τ q g f e 0)| ≤ P*s^4*s^2 := by
  intro Y
  let c := rows X (s^4) τ g e
  let z := Tuning.center (s^4) e
  let y := output X s τ q g f e 3
  have hs := u.step.region.s_pos
  have hr := u.step.cfg.pos
  have hw := DigitsReal.width_pos e
  have h₁ : s^4*Window.weightedD (centers Y s) e = scalar Y z-z := by
    simp only [centers,Window.centerD,Window.weightedD,disp,StripOrbit.displacement,
      StripOrbit.cell,mul_zero,add_zero,z,Tuning.center]
    field_simp
  have h₂ : c.scalar 3 (path c (s^4) q f e z 3) = (1-s^4)+s^4*y := by
    let w := input X s τ q g f e 3
    have he := StripOrbit.cell_displacement hr (scalar X) 3 w
    change scalar X (StripOrbit.cell (s^4) 3 w) = _
    rw [← he]
    change StripOrbit.cell (s^4) 3 y = _
    norm_num [StripOrbit.cell,digit,width]
  have h₃ : |scalar Y z-predicted c (s^4) p q f e z| ≤ s^6 :=
    (u.step.comparison v (box_base hr e)).trans u.transfer
  rw [predicted,h₂] at h₃
  change |scalar Y z-(1-(1-((1-s^4)+s^4*y))/p)| ≤ s^6 at h₃
  have h₄ : |1-y| ≤ 3 := by
    have hy : |y| ≤ 2 := (u.place e 3).2.2
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hy]
  have h₅ : |(1-(1-((1-s^4)+s^4*y))/p)-y| ≤ s^6*3 := by
    rw [show 1-(1-((1-s^4)+s^4*y))/p-y = -(s^4/p-1)*(1-y) by ring,
      abs_mul,abs_neg]
    exact mul_le_mul u.finish h₄ (abs_nonneg _) (by positivity)
  have h₆ : |input X s τ q g f e 0-z| ≤ s^6 := (u.ingress e).1
  rw [h₁]
  change |scalar Y z-z-(y-input X s τ q g f e 0)| ≤ _
  have hP : 5 ≤ P := by linarith [u.coeff,u.large]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₅,abs_le.mp h₆,
    mul_le_mul_of_nonneg_right hP (pow_pos hs 6).le]

theorem weights_bound :
    (∀ i, |weights (slopes X s) i| ≤ 2) ∧
    (∀ i, |weights (slopes X s) i-1| ≤ P*s^3) ∧ |CarryImprovement.slope (slopes X s)| ≤ 1 := by
  have hs := u.step.region.s_pos
  have hd (j : Fin 4) : |slopes X s j| ≤ bound s D :=
    u.step.old.slope j _ (box_base u.step.cfg.pos j).1
  have hk := u.step.lsmall
  obtain ⟨hw,hl⟩ := products hd (by linarith)
  have hm : 15*bound s D ≤ P*s^3 := by
    unfold bound
    linarith only [mul_le_mul_of_nonneg_right u.coeff (pow_pos hs 3).le]
  have hp : P*s^3 ≤ 1 := by
    have hP : 0 ≤ P := by linarith [u.coeff,u.large]
    exact (mul_le_mul_of_nonneg_left
      (show s^3 ≤ s by simpa using pow_le_pow_of_le_one hs.le u.one (show 1 ≤ 3 by decide))
      hP).trans u.small
  refine ⟨fun i => ?_,fun i => (hw i).trans ?_,hl.trans (hm.trans hp)⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (hw i)]
  · linarith [(abs_nonneg _).trans (hd 0)]

def linkData (v : ℝ) : PerturbArc.LinkData arc E J P s W H x (centers X s)
    (Window.weightedD (centers (advance X (s^4) τ p q t a v g) s)) := by
  have hs := u.step.region.s_pos
  obtain ⟨hp,hp',hd⟩ := u.weights_bound
  refine ⟨slopes X s,(fun e => input X s τ q g f e 0),remainder X s τ q g f,lowInput X s τ q g f,
    hp,hp',?_,u.improved.norm.trans u.enough,
    fun e i => (u.place e i.castSucc).2.1,u.center,?_,?_⟩
  · intro e i
    exact (u.step.old.affine hs (u.place e i).1 i).trans
      (by linarith only [mul_le_mul_of_nonneg_right u.coeff (pow_pos hs 6).le])
  · intro e
    rw [abs_mul]
    have hP : 1 ≤ P := by linarith [u.coeff,u.large]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans ((u.ingress e).1.trans
      (by linarith only [mul_le_mul_of_nonneg_right hP (pow_pos hs 6).le]))
  · intro e
    change |s^4*Window.weightedD _ e - (CarryImprovement.round _ _ _ _
      (records X s τ q g f arc E J e) _ - _)| ≤ _
    rw [u.composite]
    exact u.terminal v e

theorem tested (v : ℝ) :
    Nonempty (StripStep.Comparison d.response P s x (centers X s)
      (Window.weightedD (centers (advance X (s^4) τ p q t a v g) s))) :=
  ⟨u.central.comparison (u.linkData v)⟩

#print axioms tested
end Comparison
end Closing.Fold.Perturb
