module

public import ClosingVerification.PerturbRowsFirst

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Place the actual arguments on the regular branches after the displacement improvement. -/
noncomputable section
open Filter Set Topology Function
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved
set_option maxHeartbeats 1800000

variable {Δ b R s σ l δ L P t a h p q τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e j : Fin 4} {x y : Node M} {vs : List Visit}


open DigitsReal

private theorem between {w u : V} {c H T s : ℝ} (hs : 0 < s) (hT : 100 ≤ T) (hH : 7*T ≤ H)
    (hw : |w 0-c| ≤ 8*s) (hu : |u 3-c| ≤ 8*s)
    (hl : ∀ k, |u k-w k| ≤ T*s+s)
    (ha : (∀ k : Fin 3, -(4*s) ≤ w k.succ-u k.castSucc) ∨
          (∀ k : Fin 3, w k.succ-u k.castSucc ≤ 4*s)) (k : Fin 3) :
    |u k.castSucc-c| ≤ H*s := by
  have h₀ := abs_le.mp (hl 0)
  have h₁ := abs_le.mp (hl 1)
  have h₂ := abs_le.mp (hl 2)
  have h₃ := abs_le.mp (hl 3)
  have h₄ := mul_le_mul_of_nonneg_right hT hs.le
  have h₅ := mul_le_mul_of_nonneg_right hH hs.le
  rw [abs_le] at hw hu ⊢
  rcases ha with hh|hh <;>
    have h₆ := hh 0 <;> have h₇ := hh 1 <;> have h₈ := hh 2 <;>
    fin_cases k <;> norm_num at h₆ h₇ h₈ ⊢ <;> constructor <;> linarith

variable {k : Scale arc s L P} {f E J : Perturb.Arcs} {r : StripStep.Entry}
    {G : CellsAt} {u : Crossing C g D root p q i e x y}

theorem low_distance (k : Scale arc s L P) (hm : Window.mass r ≤ 1)
    {i : Fin 3} {y : Oval.Plane} {t w : ℝ}
    (h : LowError s L (Window.U r) (Window.W r) i e y t w) :
    |w-t-(1-s^4)/width i.succ*y.2| ≤ 4*s := by
  have hs := k.fine.pos
  have h₀ : L*s^5 ≤ s := by
    have h₁ : L*s^5 ≤ s^4 := by
      linarith only [mul_le_mul_of_nonneg_right k.fine.coarse (pow_pos hs 4).le]
    exact h₁.trans (by simpa using pow_le_pow_of_le_one hs.le k.fine.one (by decide : 1 ≤ (4:ℕ)))
  have hi := (StripStep.size_inc hs (show (2:ℝ) ≤ 2 by norm_num) hm i).1
  obtain ⟨ha,hb⟩ := h
  rw [abs_le] at ha hb hi ⊢
  simp only [Window.inc,div_eq_mul_inv] at ha hb hi ⊢
  constructor <;> linarith only [h₀,ha,hb,hi]

theorem StateAt.place (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (hr : Window.mass r ≤ 1)
    (hm : Measured d s L (Window.U r) (Window.W r) u) (j : Fin 3) :
    |T u j.castSucc - digit e| ≤ k.H*s := by
  have hs := k.fine.pos
  have hh := Comparison.step ht
  have hA : 1 ≤ k.A := by linarith [k.gain.large]
  have hB := (CarryImprovement.constants hA).2
  have hv : 100 ≤ shiftBound k.A := by unfold shiftBound;linarith
  have hH : 7*shiftBound k.A ≤ k.H := by
    have h₁ := hh.region.length
    exact le_of_mul_le_mul_right (by linarith [hh.cfg.pos]) hs
  have h₄ : s^4 ≤ s := by simpa using pow_le_pow_of_le_one hs.le k.fine.one (by decide : 1 ≤ (4:ℕ))
  have h₆ : s^6 ≤ s := by simpa using pow_le_pow_of_le_one hs.le k.fine.one (by decide : 1 ≤ (6:ℕ))
  refine between (u := T u) (w := W u) hs hv hH (hm.start.trans (by linarith))
    (hm.finish.trans (by linarith)) ?_ ?_ j
  · intro j
    have hc := h.child hd u j
    obtain ⟨hw,hv,_,_,_⟩ := StripObserved.Data.observed_link hd u j
    have hl : (children u z.t j).1 = cell (s^4) j (W u j) := hw
    have hu : X.F (children u z.t j) = cell (s^4) j (T u j) := hc.2.1.trans hv
    obtain ⟨hy,hz⟩ := hh.old.actual hs k.fine.one hc.1 hl hu
    have ha : |disp X s j (W u j)| ≤ shiftBound k.A*s := hh.improved j _ hy
    rw [abs_le] at hz ha ⊢
    constructor <;> linarith only [hz,ha,h₆]
  · choose y hy hlow using hm.low
    have hy' (l) := (d.geom.ovals (l,e)).sign (y l) (hy l)
    have hm' (l) := low_distance k hr (hlow l)
    have hf (l : Fin 3) : 0 ≤ (1-s^4)/width l.succ :=
      div_nonneg (by linarith [k.fine.one]) (DigitsReal.width_pos _).le
    rcases le_total 0 (centered e) with hz|hz
    · left
      intro l
      have hn : 0 ≤ (y l).2 := by
        rcases hy' l with h₀|h₀
        · rw [h₀];simp
        · by_contra! h₁
          exact (not_le.mpr h₀) (mul_nonpos_of_nonneg_of_nonpos hz h₁.le)
      linarith only [abs_le.mp (hm' l),mul_nonneg (hf l) hn]
    · right
      intro l
      have hn : (y l).2 ≤ 0 := by
        rcases hy' l with h₀|h₀
        · rw [h₀];simp
        · by_contra! h₁
          exact (not_le.mpr h₀) (mul_nonpos_of_nonpos_of_nonneg hz h₁.le)
      linarith only [abs_le.mp (hm' l),mul_nonpos_of_nonneg_of_nonpos (hf l) hn]

theorem StateAt.place_exit (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (hr : Window.mass r ≤ 1)
    (hm : Measured d s L (Window.U r) (Window.W r) u) (j : Fin 3) :
    |W u j.succ - digit e| ≤ 2*k.H*s := by
  have hs := k.fine.pos
  have hh := Comparison.step ht
  have hA : 1 ≤ k.A := by linarith [k.gain.large]
  have hB := (CarryImprovement.constants hA).2
  have hv : 100 ≤ shiftBound k.A := by unfold shiftBound;linarith
  have h₄ : s^4 ≤ s := by simpa using pow_le_pow_of_le_one hs.le k.fine.one (by decide : 1 ≤ (4:ℕ))
  have h₆ : s^6 ≤ s := by simpa using pow_le_pow_of_le_one hs.le k.fine.one (by decide : 1 ≤ (6:ℕ))
  have hj (j : Fin 4) : |T u j-W u j| ≤ shiftBound k.A*s+s := by
    have hc := h.child hd u j
    obtain ⟨hw,hv,_,_,_⟩ := StripObserved.Data.observed_link hd u j
    have hl : (children u z.t j).1 = cell (s^4) j (W u j) := hw
    have hu : X.F (children u z.t j) = cell (s^4) j (T u j) := hc.2.1.trans hv
    obtain ⟨hy,hz⟩ := hh.old.actual hs k.fine.one hc.1 hl hu
    have ha : |disp X s j (W u j)| ≤ shiftBound k.A*s := hh.improved j _ hy
    rw [abs_le] at hz ha ⊢
    constructor <;> linarith only [hz,ha,h₆]
  have hH := mul_le_mul_of_nonneg_right hv hs.le
  have h₁ : |T u j.succ-digit e| ≤ k.H*s := by
    fin_cases j
    · exact h.place hd ht hr hm 1
    · exact h.place hd ht hr hm 2
    · exact hm.finish.trans (by linarith only [hH,h₄,hh.region.length,hs])
  rw [abs_le]
  constructor <;> linarith only [hH,hs,abs_le.mp h₁,abs_le.mp (hj j.succ),hh.region.length,
    hh.cfg.pos]

theorem StateAt.branch (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (hr : Window.mass r ≤ 1)
    (hm : Measured d s L (Window.U r) (Window.W r) u) (j : Fin 3) :
    Branch (s^4) k.τ j e (arguments X (children u z.t) j) := by
  have hh := Comparison.step ht
  have hc := h.child hd u j.castSucc
  have hc' := h.child hd u j.succ
  have hs := hh.source e
  have h₁ := (hs.stable j.castSucc hc.1).2
  have h₂ := (hs.stable j.succ hc'.1).1
  have h₃ := (StripObserved.Data.observed_link hd u j.castSucc).2.1
  have ht' : X.F (children u z.t j.castSucc) = cell (s^4) j.castSucc (T u j.castSucc) :=
    hc.2.1.trans h₃
  constructor
  · change |unchart (s^4) j (X.F (children u z.t j.castSucc))-digit e| ≤ k.τ
    rw [ht']
    change |unchart (s^4) j (Tuning.chart (s^4) j.castSucc _)-digit e| ≤ _
    rw [unchart_chart hh.cfg.pos]
    exact (h.place hd ht hr hm j).trans hh.region.wide
  · rw [Prod.norm_def]
    exact max_le (h₁.trans (by norm_num)) (h₂.trans (by norm_num))

def targetAt (C : Frame (nominal m u₀)) (g : Global.Diff) (q t : ℝ)
    (i : ℕ) (x : Node M) : Ends := actual C g q t i x x

structure AtVisit (C : Frame (nominal m u₀)) (g : Global.Diff) (D : Regions M) (root : M)
    (z : Plan m) (X : State) (p q L H : ℝ) (r : StripStep.Entry) (i : ℕ) (j : Fin 3) (e : Fin 4)
    (x : Node M) (w : Arguments) : Prop where
  kept : Kept (g : M → M) D i root x
  length : x.2 = (i+1,i+1)
  entry : w.1 = enter (g : M → M) (readings C g) p (i+1) x.1
  stableP : z.DR X i j.castSucc w.2.1 = StripMark.sP (atEntry C g x)
  stableQ : z.DL X i j.succ w.2.2 = StripMark.sQ (atExit C g x)
  inside : |unchart (s^4) j w.1 - digit e| ≤ H*s
  low : ∃ y ∈ Oval.component d.τ (j,e), ∃ v',
    cell (s^4) j.succ v' = (targetAt C g q z.t i x).1 ∧
    |v'-digit e| ≤ 2*H*s ∧
    LowError s L (Window.U r) (Window.W r) j e y (unchart (s^4) j w.1) v'

def Accurate (C : Frame (nominal m u₀)) (g : Global.Diff) (D : Regions M) (root : M)
    (z : Plan m) (X : State) (p q L H τ : ℝ) (r : StripStep.Entry) (i : ℕ) (G : CellsAt) :=
  ∀ j e x w, Branch (s^4) τ j e w → AtVisit C g D root z X p q L H r i j e x w →
    G e j w = targetAt C g q z.t i x

theorem StateAt.assigned (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (hr : Window.mass r ≤ 1)
    (hm : Measured d s L (Window.U r) (Window.W r) u)
    (ha : Accurate C g D root z X p q L k.H k.τ r i G) :
    Assigned X u k.τ z.t G := by
  intro j
  have hb := h.branch hd ht hr hm j
  refine ⟨hb,?_⟩
  have h₁ := h.child hd u j.castSucc
  have h₂ := h.child hd u j.succ
  have hp := h₁.2.2.2
  have hq := h₂.2.2.1
  have ht' := h₁.2.1
  conv_rhs at hp => rw [u.next_cast]
  conv_rhs at ht' => rw [u.next_cast]
  conv_rhs at hq => rw [u.prev_succ]

  have hh : internal (children u z.t) j = targetAt C g q z.t i (u.low j) := by
    simp only [internal,children,actual,targetAt,u.prev_succ,u.next_cast]
  rw [hh]
  apply ha _ _ _ _ hb
  have hr' := (StripObserved.Data.observed_link hd u j.castSucc).2.1
  have harg : (arguments X (children u z.t) j).1 =
      Tuning.chart (s^4) j.castSucc (T u j.castSucc) := h₁.2.1.trans hr'
  refine ⟨u.kept j,hm.length j,ht',hp,hq,?_,?_⟩
  · rw [harg,unchart_chart (pow_pos m.scale.pos 4)]
    exact h.place hd ht hr hm j
  obtain ⟨y,hy,he⟩ := hm.low j
  refine ⟨y,hy,W u j.succ,?_,?_,?_⟩
  · have ho := (StripObserved.Data.observed_link hd u j.succ).1
    conv_lhs at ho => rw [u.prev_succ]
    exact ho.symm
  · exact h.place_exit hd ht hr hm j
  · rw [harg,unchart_chart (pow_pos m.scale.pos 4)]
    exact he

#print axioms StateAt.place
#print axioms StateAt.assigned
end Closing.Fold.Perturb
