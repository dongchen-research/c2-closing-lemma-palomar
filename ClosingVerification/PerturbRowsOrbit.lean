module

public import ClosingVerification.PerturbRowsStart

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The invariant on the actual gaps includes both stable endpoints. -/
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

def atExit (C : Frame (nominal m u₀)) (g : Global.Diff) (x : Node M) :=
  C.Q g (Local.Escape.recover true (StripObserved.exit (g : M → M) x))

def atEntry (C : Frame (nominal m u₀)) (g : Global.Diff) (x : Node M) :=
  C.P g (Local.Escape.recover false (g x.1))

def qFree (C : Frame (nominal m u₀)) (g : Global.Diff) (x : Node M) : Left :=
  ((atExit C g x).1.1,(atExit C g x).2)

def pFree (C : Frame (nominal m u₀)) (g : Global.Diff) (x : Node M) : Right :=
  ((atEntry C g x).1.2.1,(atEntry C g x).1.2.2.2)

def actual (C : Frame (nominal m u₀)) (g : Global.Diff) (q t : ℝ)
    (i : ℕ) (x y : Node M) : Ends :=
  (leave (readings C g) q (i+1) (StripObserved.exit (g : M → M) x),
    (t^(i+1))⁻¹ • qFree C g x,(t^(i+1))⁻¹ • pFree C g y)

def Fast (C : Frame (nominal m u₀)) (g : Global.Diff)
    (D : Regions M) (root : M) (t : ℝ) : Prop :=
  ∀ i x, Kept (g : M → M) D i root x → ‖qFree C g x‖ ≤ t^(i+1) ∧ ‖pFree C g x‖ ≤ t^(i+1)

def Connected (C : Frame (nominal m u₀)) (g : Global.Diff) (z : Plan m)
    (p q : ℝ) (i : ℕ) (X : State) (x y : Node M) (j : Fin 4) : Prop :=
  let w := actual C g q z.t i x y
  w ∈ bset (s^4) j ∧
  X.F w = enter (g : M → M) (readings C g) p (i+1) y.1 ∧
  z.DL X i j (X.L w) = StripMark.sQ (atExit C g x) ∧
  z.DR X i j (X.R w) = StripMark.sP (atEntry C g y)

structure StateAt (C : Frame (nominal m u₀)) (g : Global.Diff) (D : Regions M) (root : M)
    (z : Plan m) (p q : ℝ) (i : ℕ) (X : State) : Prop where
  left : ∀ j, ‖X.DL j‖ ≤ z.κ-2*z.radius i
  right : ∀ j, ‖X.DR j‖ ≤ z.κ-2*z.radius i
  joins : ∀ x y, Kept (g : M → M) D i root x → Kept (g : M → M) D i root y →
    Edge (g : M → M) D i x y → ∀ j,
      |(actual C g q z.t i x y).1-Tuning.center (s^4) j| ≤ RoundBox.radius (s^4) j →
      Connected C g z p q i X x y j

theorem scalar_cell {r y : ℝ} (hr : 0 < r) (hw : |y| ≤ 21/10) (j : Fin 4) :
    |cell r j y-Tuning.center r j| ≤ RoundBox.radius r j := by
  have hh := mul_pos hr (DigitsReal.width_pos j)
  unfold cell Tuning.center RoundBox.radius
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hw hh.le

theorem StateAt.realized (h : StateAt C g D root z p q i X) :
    Realized (g : M → M) D root (readings C g) s p q i X := by
  intro x v hx y u hg hy w hw
  obtain ⟨j,l,hl,hx'⟩ := hw
  have ht : |(actual C g q z.t i (x,v) (y,u)).1-Tuning.center (s^4) j| ≤
      RoundBox.radius (s^4) j := by
    change |w - Tuning.center (s^4) j| ≤ _
    rw [hx']
    exact scalar_cell (pow_pos m.scale.pos 4) hl j
  have hh := h.joins (x,v) (y,u) hx hy hg j ht
  exact ⟨j,_,hh.1,rfl,hh.2.1⟩

theorem Fast.bound (h : Fast C g D root t) (ht : 0 < t)
    (hx : Kept (g : M → M) D i root x) (hy : Kept (g : M → M) D i root y) :
    ‖(actual C g q t i x y).2‖ ≤ 1 := by
  have hp := pow_pos ht (i+1)
  rw [Prod.norm_def]
  simp only [actual,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  apply max_le
  · exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one];exact (h i x hx).1)
  · exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one];exact (h i y hy).2)

def internal (U : Fin 4 → Ends) : Internal :=
  fun j => ((U j.succ).1,(U j.succ).2.1,(U j.castSucc).2.2)

def arguments (X : State) (U : Fin 4 → Ends) (j : Fin 3) : Arguments :=
  (X.F (U j.castSucc),X.R (U j.castSucc),X.L (U j.succ))

abbrev Crossing (C : Frame (nominal m u₀)) (g : Global.Diff)
    (D : Regions M) (root : M) (p q : ℝ) (i : ℕ) (e : Fin 4) (x y : Node M) :=
  StripObserved.Round (g : M → M) D root (readings C g) (s^4) p q i e x y

def children (u : Crossing C g D root p q i e x y) (t : ℝ) (j : Fin 4) :=
  actual C g q t i (u.prev j) (u.next j)

/-- The three solved physical cells agree at the observed visits with
their own fast boundary data. -/
def Assigned (X : State) (u : Crossing C g D root p q i e x y) (τ t : ℝ) (G : CellsAt) :=
  ∀ j, Branch (s^4) τ j e (arguments X (children u t) j) ∧
    G e j (arguments X (children u t) j) = internal (children u t) j

theorem subscale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ht : 0 < t) (i : ℕ) (x : V) : t • ((t^(i+1+1))⁻¹ • x) = (t^(i+1))⁻¹ • x := by
  rw [smul_smul,show t*(t^(i+1+1))⁻¹ = (t^(i+1))⁻¹ by field_simp;ring]

theorem actual_arg (u : Crossing C g D root p q i e x y) (ht : 0 < t) (hq : 0 < q)
    (j : Fin 4) :
    arg (endData q t (actual C g q t (i+1) x y)) (internal (children u t)) j = children u t j := by
  fin_cases j
  · change (q * leave (readings C g) q (i+1+1) (StripObserved.exit (g : M → M) x),
      t • ((t^(i+1+1))⁻¹ • qFree C g x),(children u t 0).2.2) = children u t 0
    rw [← leave_step hq,subscale ht]
    rfl
  · rfl
  · rfl
  · change ((children u t 3).1,(children u t 3).2.1,
      t • ((t^(i+1+1))⁻¹ • pFree C g y)) = children u t 3
    rw [subscale ht]
    rfl

variable {u : Crossing C g D root p q i e x y} {G : CellsAt}

theorem Assigned.solved (h : Assigned X u τ t G) (ht : 0 < t) (hq : 0 < q)
    (hm : ∀ j, children u t j ∈ bset (s^4) j) :
    (rows X (s^4) τ G e).Solves (endData q t (actual C g q t (i+1) x y))
      (internal (children u t)) := by
  have he (j : Fin 3) :
      (rows X (s^4) τ G e).input (endData q t (actual C g q t (i+1) x y))
        (internal (children u t)) j = arguments X (children u t) j := by
    rw [LinkRound.Data.input,actual_arg u ht hq,actual_arg u ht hq]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    rw [actual_arg u ht hq]
    exact hm j
  · intro j
    rw [he]
    exact (h j).1
  · funext j
    rw [LinkRound.Data.H,he]
    exact (h j).2

def AtDepth (d : Switch.Data Δ) (C : Frame (nominal m u₀)) (g : Global.Diff)
    (D : Regions M) (root : M) (p q : ℝ) (X : State) (i : ℕ) :=
  StripObserved.Data d (g : M → M) D root (readings C g) (s^4) p q (disp X s) i

theorem StateAt.child (h : StateAt C g D root z p q i X)
    (ht : AtDepth d C g D root p q X i) (u : Crossing C g D root p q i e x y) (j : Fin 4) :
    Connected C g z p q i X (u.prev j) (u.next j) j := by
  obtain ⟨ha,hb,hc,_⟩ := u.vertices j
  obtain ⟨h₁,_,_,_,h₂,_⟩ := StripObserved.Data.observed_link ht u j
  apply h.joins _ _ ha hb hc j
  unfold actual
  dsimp only
  rw [h₁]
  exact scalar_cell (pow_pos m.scale.pos 4) h₂ j

#print axioms Assigned.solved
#print axioms StateAt.child

variable {k : Scale arc s L P} {f E J : Perturb.Arcs} {r : StripStep.Entry}

theorem StateAt.cross (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (hf : Fast C g D root z.t)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (hx : Endpoint Δ (s^4) e (leave (readings C g) q (i+1+1) (StripObserved.exit (g : M → M) x)))
    (ha : Assigned X u k.τ z.t G) :
    Connected C g z p q (i+1) (advance X (s^4) k.τ p q z.t z.a (z.radius i) G) x y e := by
  let Y := advance X (s^4) k.τ p q z.t z.a (z.radius i) G
  let w := actual C g q z.t (i+1) x y
  have hs := Comparison.step ht
  have hq := hs.cfg.qpos
  have hp := hs.cfg.ppos
  have hm : w ∈ bset (s^4) e := by
    refine ⟨?_,hf.bound z.tpos u.left u.right⟩
    obtain ⟨l,j,hl,_,hv⟩ := hx
    change |leave (readings C g) q (i+1+1) (StripObserved.exit (g : M → M) x) -
      Tuning.center (s^4) e| ≤ _
    rw [hl]
    exact scalar_cell hs.cfg.pos hv e
  have hb := ha.solved z.tpos hq (fun j => (h.child hd u j).1)
  have hh := hs.identify (z.radius i) hm hb
  dsimp only at hh
  rw [actual_arg u z.tpos hq,actual_arg u z.tpos hq] at hh
  obtain ⟨he,hL,hR⟩ := hh
  have h₁ : X.F (children u z.t 3) =
      enter (g : M → M) (readings C g) p (i+1) y.1 := (h.child hd u 3).2.1
  have h₂ : z.DL X i 0 (X.L (children u z.t 0)) = StripMark.sQ (atExit C g x) :=
    (h.child hd u 0).2.2.1
  have h₃ : z.DR X i 3 (X.R (children u z.t 3)) = StripMark.sP (atEntry C g y) :=
    (h.child hd u 3).2.2.2
  have hv : z.radius (i+1) = z.radius i*z.a := by rw [Plan.radius,Plan.radius,pow_succ,mul_assoc]
  refine ⟨hm,?_,?_,?_⟩
  · rw [he,h₁,enter_step (k := i+1) hp]
    field_simp
    ring
  · rw [Plan.DL,hv,add_assoc,hL,← add_assoc]
    exact h₂
  · rw [Plan.DR,hv,add_assoc,hR,← add_assoc]
    exact h₃

theorem StateAt.next (h : StateAt C g D root z p q i X)
    (hd : AtDepth d C g D root p q X i)
    (hf : Fast C g D root z.t)
    (ht : k.TestedAt r X p q z.t z.a G f E J)
    (ha : ∀ {e x y} (u : Crossing C g D root p q i e x y),
      Endpoint Δ (s^4) e (leave (readings C g) q (i+1+1) (StripObserved.exit (g : M → M) x)) ∧
      Assigned X u k.τ z.t G) :
    StateAt C g D root z p q (i+1) (advance X (s^4) k.τ p q z.t z.a (z.radius i) G) := by
  have hs := Comparison.step ht
  have hv : z.radius (i+1) ≤ z.radius i/2 := by
    rw [show z.radius (i+1) = z.radius i*z.a by rw [Plan.radius,Plan.radius,pow_succ,mul_assoc]]
    linarith only [mul_le_mul_of_nonneg_left z.asmall (z.radius_pos i).le]
  constructor
  · intro j
    exact (hs.drift (z.radius_pos i).le j).1.trans (by linarith only [hv,h.left 0])
  · intro j
    exact (hs.drift (z.radius_pos i).le j).2.trans (by linarith only [hv,h.right 3])
  · intro x y hx hy hg j hj
    obtain ⟨e,⟨u⟩⟩ := StripObserved.Data.every_gap hd (x := x) (y := y) hx hy hg
    obtain ⟨h₁,h₂⟩ := ha u
    have hu := h.cross hd hf ht h₁ h₂
    have htag (k : Fin 4) (hh : |(actual C g q z.t (i+1) x y).1-Tuning.center (s^4) k| ≤
        RoundBox.radius (s^4) k) : tag (s^4) (actual C g q z.t (i+1) x y).1 = k :=
      tag_eq z.small (hh.trans_lt ((radius_le hs.cfg.pos k).trans_lt (by linarith [hs.cfg.pos])))
    have he := (htag j hj).symm.trans (htag e hu.1.1)
    rw [he]
    exact hu

#print axioms StateAt.next
end Closing.Fold.Perturb
