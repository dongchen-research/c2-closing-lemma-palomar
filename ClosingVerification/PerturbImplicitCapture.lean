module

public import ClosingVerification.PerturbImplicitVisit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Low observations determine a point in the uniqueness ball. -/
noncomputable section
namespace Closing.Fold.Perturb
open Filter Set Topology Function
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved StripDomain Angular Local.Split DigitsReal CarryTrace
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 130000
variable {Δ b R s σ l δ L P t a h p q τ W ε H T U V B : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e : Extension m u₀ C} {c : Verified m u₀ C} {j : Fin 3} {k : Fin 4}
  {x y : Node M} {vs : List Visit}

def planeBound (H T : ℝ) := 4*(3*H+2+2*T)

theorem low_plane (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : s^4 ≤ 1/1024) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (hu : |U| ≤ 1) (hv : |V| ≤ 1) {x y : ℝ} {u : Oval.Plane}
    (hx : |x-digit k| ≤ H*s) (hy : |y-digit k| ≤ 2*H*s)
    (hw : LowError s T U V j k u x y) :
    ‖u‖ ≤ planeBound H T*s := by
  have h₁ : s^4 ≤ s := by simpa using pow_le_pow_of_le_one hs.le hs₁ (by decide : (1:ℕ) ≤ 4)
  have h₂ : s^5 ≤ s := by simpa using pow_le_pow_of_le_one hs.le hs₁ (by decide : (1:ℕ) ≤ 5)
  have hf {a : ℝ} (ha : |a| ≤ 1) (i : Fin 4) : |s*a/width i| ≤ s := by
    rw [mul_div_assoc,abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (PerturbArc.unit_div _ ha)
  have h₃ : |s^4*digit k| ≤ s := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < s^4)]
    exact (mul_le_of_le_one_right (by positivity) (dig _)).trans h₁
  have h₄ : T*s^5 ≤ T*s := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have h₅ : |(1-s^4)*u.1| ≤ (H+2+T)*s := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hw.1,abs_le.mp hx,abs_le.mp h₃,
      abs_le.mp (hf hu j.castSucc),h₄]
  have h₆ : |(1-s^4)*(u.2/width j.succ)| ≤ (3*H+2+2*T)*s := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hw.1,abs_le.mp hw.2,abs_le.mp hx,abs_le.mp hy,
      abs_le.mp (hf hu j.castSucc),abs_le.mp (hf hv j.succ),h₄]
  have hp : 0 < 1-s^4 := by linarith
  have h₇ (x A : ℝ) (h : |(1-s^4)*x| ≤ A) : |x| ≤ 2*A := by
    rw [abs_mul,abs_of_pos hp] at h
    linarith only [h,mul_le_mul_of_nonneg_right hs₂ (abs_nonneg x),abs_nonneg x]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold planeBound
  apply max_le
  · linarith only [h₇ _ _ h₅,mul_le_mul_of_nonneg_right hH hs.le,
      mul_le_mul_of_nonneg_right hT hs.le,hs]
  · have hh := h₇ _ _ h₆
    have hw := wid j.succ
    rw [abs_div,abs_of_pos (by linarith : 0 < width j.succ),
      div_le_iff₀ (by linarith : 0 < width j.succ)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hw.2
      ((abs_nonneg _).trans (h₇ _ _ h₆))]

theorem near_cell {u v : ℝ} (hs : 0 < s) (hr : s^4 ≤ 1/1024) (ht : H*s ≤ 1/32)
    (hw : |v-digit k| ≤ H*s) (hu : StripOrbit.cell (s^4) j.castSucc v = u) :
    Near (StripOrbit.observe (s^4) u) (j.castSucc,k) ∧
      (StripOrbit.observe (s^4) u).2 = v := by
  have hv : |v| ≤ 3 := by rw [abs_le];constructor <;> linarith [abs_le.mp hw,abs_le.mp (dig k)]
  rw [← hu,observe_cell (pow_pos hs _) hr hv]
  exact ⟨⟨(cell_near (pow_pos hs 4) hr hv _).trans (by norm_num),hw.trans ht⟩,rfl⟩

theorem guide_equality (arc : Nominal.Arcs d) (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, ∀ y ∈ Oval.component d.τ (i,j), ‖y‖ ≤ η →
      |y.1| ≤ t ∧ ∀ z, lifted d z i j y = PerturbArc.nominal (arc i j) z.val y.1 := by
  choose η hη h using fun i j => on_guide (arc i j) ht
  obtain ⟨r,hr,hh⟩ := PerturbImplicit.common_pos hη
  exact ⟨r,hr,fun i j y hy hb => h i j y hy (hb.trans (hh i j))⟩

variable {n : Functions e g} {w : Arguments} {b₀ : StripStep.Entry}

theorem AtVisit.retained (h : AtVisit C g D root z X p q L H b₀ i j k x w) :
    Retained (g : M → M) D i root x.1 (i+1,i+1) := by
  rw [← h.length]; exact h.kept

theorem PassageAt.fitted {u : StripDomain.Unknown}
    (h : PassageAt e g S F Q c z W ε i X j n)
    (hr : root ∈ (m.member u₀).regions.O)
    (ho : OrbitList (g : M → M) (m.member u₀).regions root vs)
    (hx : AtVisit C g (m.member u₀).regions root z X (F g) (Q g) L H b₀ i j k x w)
    (hm : Match e g (traceP C g x.1 (i+1)) (traceQ C g x.1 (i+1,i+1) (i+1))
      (unscale e g (Center.axis (c.recentered.shift g)) ((-S.β g)^(i+1)) u).1
      (unscale e g (Center.axis (c.recentered.shift g)) ((-S.β g)^(i+1)) u).2) :
    n.equations (w,u) = PerturbImplicit.keep w ∧
      n.output (w,u) = targetAt C g (Q g) z.t i x := by
  let p := traceP C g x.1
  let q := traceQ C g x.1 (i+1,i+1)
  have h₀ : atExit C g x = qPath C g x.1 (i+1,i+1) 0 := by
    simp only [atExit,StripObserved.exit,hx.length,qPath,Nat.sub_zero]
  have h₁ : atEntry C g x = pPath C g x.1 0 := rfl
  have h₂ : Match e g (p (i+1)) (q (i+1)) (n.lift (w,u)).1 (n.lift (w,u)).2 := by
    rw [Functions.lift,h.origin,h.signed]; exact hm
  have h₃ : n.L w.2.1 = (p 0).1 := by rw [h.left,hx.stableP,h₁]; rfl
  have h₄ : n.U w.2.2 = ((q 0).1.1.ofLp,(q 0).1.2) := by rw [h.right,hx.stableQ,h₀]; rfl
  have h₅ : w.1 = 1-(p 0).2.1/n.pRate := by rw [h.first]; exact hx.entry
  obtain ⟨hp,hq⟩ := h.trace root hr vs ho x.1 hx.retained
  obtain ⟨ha,hb⟩ := Functions.actual (m := n) (x := (w,u)) (u := p) (w := q)
    (n := i+1) (k := i+1) h₂ hp hq h₃ h₄ h₅
  refine ⟨ha,hb.trans ?_⟩
  rw [h.second,h.scale,targetAt,actual,qFree,pFree,h₀,h₁,StripObserved.exit,hx.length]
  rfl

def Aligned (arc : Nominal.Arcs d) (s H T t : ℝ) :=
  ∀ i j, ∀ y ∈ Oval.component d.τ (i,j), ‖y‖ ≤ planeBound H T*s →
    |y.1| ≤ t ∧ ∀ z, lifted d z i j y = PerturbArc.nominal (arc i j) z.val y.1

theorem eventual_aligned (arc : Nominal.Arcs d) (ht : 0 < t) (H T : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Aligned arc s H T t := by
  obtain ⟨η,hη,he⟩ := guide_equality arc ht
  have hh : ∀ᶠ s : ℝ in 𝓝 0, planeBound H T*s ≤ η :=
    (show Continuous (fun s => planeBound H T*s) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using hη))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs i j y hy hw
  exact he i j y hy (hw.trans hs)

#print axioms PassageAt.fitted

theorem PassageAt.located (h : PassageAt e g S F Q c z W ε i X j n)
    (hr : root ∈ (m.member u₀).regions.O)
    (ho : OrbitList (g : M → M) (m.member u₀).regions root vs)
    (hx : AtVisit C g (m.member u₀).regions root z X (F g) (Q g) L H (level c S g i) i j k x w)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : s^4 ≤ 1/1024)
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hhs : H*s ≤ 1/32)
    (ha : Aligned arc s H T t)
    (hi : Switch.magnitude s i (c.recentered.seed (s^4) S.β S.θ S.ratio g) ≤ 1)
    (hp : PackedVisits e g S F Q c T) :
    let r := level c S g i
    ∃ u : StripDomain.Unknown, n.equations (w,u) = PerturbImplicit.keep w ∧
      n.output (w,u) = targetAt C g (Q g) z.t i x ∧
      PerturbImplicit.Located (arc j k) (System.angles (Window.z r)) (auxMap (s^4))
        t s (Window.U r) T (w,u) := by
  let r := level c S g i
  let A := enter (g : M → M) (readings C g) (F g) (i+1) x.1
  let B := leave (readings C g) (Q g) (i+1) (g^[duration (i+1,i+1)] x.1)
  let v := unchart (s^4) j w.1
  have h₀ : StripOrbit.cell (s^4) j.castSucc v = A :=
    (chart_unchart (pow_pos hs 4) j w.1).trans hx.entry
  obtain ⟨hn,hn'⟩ := near_cell hs hs₂ hhs hx.inside h₀
  obtain ⟨u,y,hu⟩ := hp root hr vs ho i hi x.1 hx.retained j k hn
  obtain ⟨_,_,b',hb',hw',_⟩ := hx.low
  have hb : StripOrbit.cell (s^4) j.succ b' = B := by
    refine hb'.trans ?_
    simp only [targetAt,actual,StripObserved.exit,hx.length,B]
  have hb₁ : |b'| ≤ 3 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hw',abs_le.mp (dig k)]
  have hb₂ : (StripOrbit.observe (s^4) B).2 = b' := by
    rw [← hb,observe_cell (pow_pos hs _) hs₂ hb₁]
  have hw : |Window.U r|+|Window.W r| ≤ 1 := (le_max_right _ _).trans
    (show Window.mass r ≤ 1 from (Switch.mass_eq s
      (c.recentered.seed (s^4) S.β S.θ S.ratio g) (fun _ => 0) i).trans_le hi)
  have hl : LowError s T (Window.U r) (Window.W r) j k y v b' := by
    unfold v
    rw [← hn',← hb₂]
    exact hu.low
  have h₁ := low_plane hs hs₁ hs₂ hH hT (by linarith [abs_nonneg (Window.W r)])
    (by linarith [abs_nonneg (Window.U r)]) hx.inside hw' hl
  obtain ⟨hy,hy'⟩ := ha j k y hu.oval h₁
  obtain ⟨hhom,ht⟩ := h.fitted hr ho hx hu.match_at
  refine ⟨u,hhom,ht,⟨y.1,hy,?_⟩,hu.aux,?_⟩
  · rw [← hy' (System.angles (Window.z r))]
    exact hu.point
  · change |(1-s^4)*(Local.X₀ u.1+s^4*Local.X₁ u.1)+s^5*Window.U r-w.1| ≤ T*s^9
    rw [hx.entry]
    exact hu.scalar

#print axioms PassageAt.located

#print axioms low_plane
end Closing.Fold.Perturb
