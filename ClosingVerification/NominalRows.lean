module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import ClosingVerification.NominalVariation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Iteration with the actual nominal cells. The stable center at each end
is stored as a physical offset from the center of the initial mark.
The radius shrinks geometrically. A prefix of correct scalar jets suffices
to carry all three old-link maps to the next step. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Nominal.Rows
open LinkRound Tuning Local Angular RoundBox
set_option maxHeartbeats 1300000

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Tuning.Point} {n : ℕ}

structure Plan (m : Family d b R s σ l δ K) where
  A : Arcs d
  M : ℝ
  H : ℝ
  η : ℝ
  ε : ℝ
  t : ℝ
  a : ℝ
  v : ℝ
  κ : ℝ
  small : s^4 < 1/200
  pos : 0 < H
  tpos : 0 < t
  tsmall : 256*t ≤ s^4
  astart : 6*s^4 ≤ a
  asmall : a ≤ 1/2
  vpos : 0 < v
  vsmall : 2*v < κ
  fastRate : m.r.lam ≤ m.r.b^2
  srate : m.r.σ/t < κ
  lrate : m.r.lam/t < κ
  sstart : m.r.σ*t ≤ v
  lstart : m.r.lam*t ≤ v
  sizes : Sizes (s^4) η ε H M
  tiny : 65*ε ≤ s^4*s^10/8
  bend : Bend (s^4) M (passages A (s^4))
  round : ∀ D, OldBounds H s D → Round (s^4) (s^10) D (passages A (s^4))
  solve : ∀ i j, SolvesCells d A s ε κ i j

/-- Explicit order of the uniform choices. These work simultaneously for
all members of the trapping family with the prescribed rates. -/
theorem plans (d : Switch.Data Δ) (A : Arcs d) (hb : 0 < b) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ m : Family d b R s σ l δ K, Nonempty (Plan m) := by
  obtain ⟨M,H,hM,hH,hu⟩ := nominal_setup A
  filter_upwards [hu,self_mem_nhdsWithin] with s hs hs'
  have hsp : 0 < s := hs'
  obtain ⟨hB,hS,hE,hR,hC⟩ := hs
  obtain ⟨κ,hsolve,hκ⟩ := (hC.and (show ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ from self_mem_nhdsWithin)).exists
  have hκ' : 0 < κ := hκ
  let t := s^4/256
  let v := κ/4
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v; positivity
  have he (a : ℝ) (ha : 0 < a) : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  filter_upwards [he (b^2) (by positivity),he (κ*t) (by positivity),
    he (v/t) (by positivity)] with σ hb' hs hv' l hl m
  refine ⟨⟨A,M,H,(s^4)^28,(s^4)^32,t,6*s^4,v,κ,by linarith [hS.small],hH,ht,
    by unfold t;linarith,le_rfl,by linarith [hS.small],hv,by unfold v;linarith,
    ?_,?_,?_,?_,?_,hS,hE,hB,hR,hsolve⟩⟩
  · rw [m.contraction,m.rate]
    exact (hl.2.trans hb').le
  · rw [m.transverse,div_lt_iff₀ ht]
    exact hs
  · rw [m.contraction,div_lt_iff₀ ht]
    exact hl.2.trans hs
  · rw [m.transverse]
    exact ((lt_div_iff₀ ht).mp hv').le
  · rw [m.contraction]
    exact ((lt_div_iff₀ ht).mp (hl.2.trans hv')).le

structure State where
  F : Ends → ℝ
  L : Ends → Right
  R : Ends → Left
  DL : Fin 4 → Right
  DR : Fin 4 → Left

def State.disp (X : State) (x : ℝ) := X.F (x,0,0)-x

def State.table (X : State) (r : ℝ) (C : CellsAt) (j : Fin 4) : Cells where
  link := RoundBox.box r
  cell := fun i => {w | OnBranch r i j w}
  F := fun _ => X.F
  L := fun _ => X.L
  R := fun _ => X.R
  C := C j

namespace Plan
variable (u : Plan m) (X : State)

theorem apos : 0 < u.a := by linarith [u.astart,pow_pos m.scale.pos 4]
theorem tle : u.t ≤ s^4 := by linarith [u.tsmall,u.tpos]

def radius (n : ℕ) := u.v*u.a^n
theorem radius_pos (n : ℕ) : 0 < u.radius n := mul_pos u.vpos (pow_pos u.apos _)
theorem radius_lt (n : ℕ) : |u.radius n| < u.κ := by
  rw [abs_of_pos (u.radius_pos n)]
  exact (mul_le_of_le_one_right u.vpos.le
    (pow_le_one₀ u.apos.le (by linarith [u.asmall]))).trans_lt (by linarith [u.vpos,u.vsmall])

def DL (n : ℕ) (j : Fin 4) (v : Right) := ((e,0) : Right) + X.DL j + u.radius n • v
def DR (n : ℕ) (j : Fin 4) (v : Left) := ((1,0) : Left) + X.DR j + u.radius n • v

def offset (n : ℕ) (i : Fin 3) :=
  Cell.offsets m.r (n+1) u.t (u.radius n) (X.DR i.castSucc) (X.DL i.succ)

/-- The same solution chart works at every level for its pair of branches. -/
def cells (n : ℕ) : CellsAt := fun j i =>
  Cell.cell (u.solve i j).choose (u.offset X n i) (Cell.rates m.r (n+1))

def rows (n : ℕ) := X.table (s^4) (u.cells X n)

def Drift (n : ℕ) : Prop :=
  ∀ j : Fin 4, ‖X.DL j‖ ≤ 2*u.v-2*u.radius n ∧ ‖X.DR j‖ ≤ 2*u.v-2*u.radius n

theorem cells_data (h : u.Drift X n) (j : Fin 4) (i : Fin 3) :
    CellEstimate (s^4) u.ε (passages u.A (s^4)) i j (u.cells X n j i) ∧
    ∀ w, OnBranch (s^4) i j w → m.CellEquation n u.t (u.DL X n i.succ)
      (u.DR X n i.castSucc) w (u.cells X n j i w) := by
  have hR : ‖X.DR i.castSucc‖ < u.κ := by
    linarith [(h i.castSucc).2,u.radius_pos n,u.vsmall]
  have hL : ‖X.DL i.succ‖ < u.κ := by
    linarith [(h i.succ).1,u.radius_pos n,u.vsmall]
  exact (u.solve i j).choose_spec m u.fastRate u.tpos u.srate u.lrate n _ hR _ hL _ (u.radius_lt n)

def Good (n : ℕ) : Prop := u.Drift X n ∧
  ∀ j, Curved (u.rows X n j) (s^4) (s^10) u.η u.ε u.H u.M X.disp (passages u.A (s^4)) j

def oldL (n : ℕ) (j : Fin 4) := X.L ∘ child (u.rows X n j) (s^4) u.t 0
def oldR (n : ℕ) (j : Fin 4) := X.R ∘ child (u.rows X n j) (s^4) u.t 3

def step (n : ℕ) : State where
  F := glue (s^4) fun j => (u.rows X n j).scaled (s^4) (s^4) u.t
  L := glue (s^4) fun j => recenter (s^4) u.a j (u.oldL X n j)
  R := glue (s^4) fun j => recenter (s^4) u.a j (u.oldR X n j)
  DL := fun j => X.DL 0 + u.radius n • u.oldL X n j (base (s^4) j)
  DR := fun j => X.DR 3 + u.radius n • u.oldR X n j (base (s^4) j)

theorem rows_step (n : ℕ) : u.rows (u.step X n) (n+1) =
    nextRows (u.rows X n) (s^4) u.t u.a (u.cells (u.step X n) (n+1)) := rfl

theorem disp_step (n : ℕ) : (u.step X n).disp = update (u.rows X n) (s^4) := by
  funext x
  exact slice_next ((u.rows X n) (tag (s^4) x)) (s^4) u.t x

theorem drift_step (h : u.Good X n) : u.Drift (u.step X n) (n+1) := by
  intro j
  let r := s^4
  have hr : 0 < s^4 := pow_pos m.scale.pos _
  have h₁ := (h.2 j).row
  have hx := box_base hr j
  have hl : ‖u.oldL X n j (base r j)‖ ≤ 1 :=
    (h₁.stable 0 (h₁.child_mem u.tpos.le u.tle hx 0)).1
  have hu : ‖u.oldR X n j (base r j)‖ ≤ 1 :=
    (h₁.stable 3 (h₁.child_mem u.tpos.le u.tle hx 3)).2
  have hd : 2*u.radius (n+1) ≤ u.radius n := by
    rw [show u.radius (n+1) = u.radius n*u.a by rw [radius,radius,pow_succ,mul_assoc]]
    linarith only [mul_le_mul_of_nonneg_left u.asmall (u.radius_pos n).le]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (u.radius_pos n)]
    exact (add_le_add (h.1 0).1 (mul_le_of_le_one_right (u.radius_pos n).le hl)).trans
      (by linarith)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (u.radius_pos n)]
    exact (add_le_add (h.1 3).2 (mul_le_of_le_one_right (u.radius_pos n).le hu)).trans
      (by linarith)

theorem good_step (h : u.Good X n) (hb : jet (u.step X n).disp ∈ parameterBox (s^10)) :
    u.Good (u.step X n) (n+1) := by
  have hd := u.drift_step X h
  refine ⟨hd,?_⟩
  rw [u.disp_step,u.rows_step]
  rw [u.disp_step] at hb
  exact iterate_rows u.round u.bend h.2 u.tiny u.tpos.le u.tsmall u.astart hb
    (fun k i => (u.cells_data _ hd k i).1)

section Mark
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fast (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) : E × Y →L[ℝ] E × Y :=
  (a • ContinuousLinearMap.fst ℝ E Y).prod (b • ContinuousLinearMap.snd ℝ E Y)

theorem fast_dist {x y : E × Y} {a c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1) :
    dist (fast E a c x) (fast E a c y) ≤ dist x y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  let v := x-y
  change ‖(a • v.1,c • v.2)‖ ≤ ‖v‖
  rw [Prod.norm_def,Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ha)
    (mul_le_of_le_one_left (norm_nonneg _) hc)
end Mark

def left0 : Ends →L[ℝ] Right :=
  (fast Clock (m.r.σ*u.t/u.v) (m.r.lam*u.t/u.v)).comp
    ((ContinuousLinearMap.snd ℝ Left Right).comp (ContinuousLinearMap.snd ℝ ℝ (Left × Right)))

def right0 : Ends →L[ℝ] Left :=
  (fast ℝ (m.r.σ*u.t/u.v) (m.r.lam*u.t/u.v)).comp
    ((ContinuousLinearMap.fst ℝ Left Right).comp (ContinuousLinearMap.snd ℝ ℝ (Left × Right)))

def scalar0 (p : Tuning.Point) := (1+p.2) • ContinuousLinearMap.fst ℝ ℝ (Left × Right)

def mark (p : Tuning.Point) : State where
  F := fun x => scalar0 p x + p.1
  L := u.left0
  R := u.right0
  DL := fun _ => 0
  DR := fun _ => 0

theorem mark_scalar (p : Tuning.Point) (x : Ends) :
    (u.mark p).F x = x.1+p.1+p.2*x.1 := by
  change (1+p.2)*x.1 + p.1 = _
  ring

theorem mark_disp (p : Tuning.Point) : (u.mark p).disp = fun x => p.1+p.2*x := by
  funext x
  rw [State.disp,u.mark_scalar]
  dsimp only
  ring

theorem mark_bounds (hp : p ∈ parameterBox (s^10)) : OldBounds u.H s (u.mark p).disp := by
  rw [u.mark_disp]
  have he : deriv (fun x : ℝ => p.1+p.2*x) = fun _ => p.2 := by funext x;simp
  have hpos := pow_pos m.scale.pos 10
  refine ⟨?_,?_,?_⟩
  · rw [jet,he,mul_zero,add_zero]; exact hp
  · intro x _
    rw [he]
    simp only [mul_zero,add_zero,add_sub_cancel_left,sub_self,abs_zero]
    exact ⟨hpos.le,hpos.le⟩
  · intro x _
    rw [he]
    refine ⟨by fun_prop,by fun_prop,?_⟩
    simpa using (mul_nonneg u.pos.le (sq_nonneg ((s:ℝ)^4)))

theorem mark_control (hp : p ∈ parameterBox (s^10)) (j : Fin 4) :
    Control (u.mark p).F (u.mark p).L (u.mark p).R (s^4) u.η u.H j := by
  have hη := u.sizes.nonneg.trans u.sizes.error
  have ht := u.tpos
  have hσ := m.r.hσ
  have hl := m.r.hl
  have hv := u.vpos
  have ha : |m.r.σ*u.t/u.v| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hv,one_mul];exact u.sstart
  have hc : |m.r.lam*u.t/u.v| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hv,one_mul];exact u.lstart
  have hζ : |1+p.2| ≤ 5/4 := by
    have he : |p.2| ≤ 100*s^10 := abs_le.mpr ⟨hp.1.2,hp.2.2⟩
    rw [abs_le] at he ⊢
    constructor <;> linarith [m.scale.tune]
  constructor
  · change fast Clock _ _ 0 = 0 ∧ fast ℝ _ _ 0 = 0
    exact ⟨map_zero _,map_zero _⟩
  · intro x hx y hy h
    rw [mark_scalar,mark_scalar,h,dist_self]
    exact mul_nonneg hη dist_nonneg
  · intro x hx y hy
    refine ⟨?_,?_,?_⟩
    · change dist ((1+p.2)*x.1+p.1) ((1+p.2)*y.1+p.1) ≤ _
      rw [Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,abs_mul,← Real.dist_eq]
      exact (mul_le_mul_of_nonneg_right hζ dist_nonneg).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (fast_dist (x := x.2.2) (y := y.2.2) ha hc).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (fast_dist (x := x.2.1) (y := y.2.1) ha hc).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · intro x _
    exact ⟨(scalar0 p).contDiff.contDiffAt.add contDiffAt_const,
      u.left0.contDiff.contDiffAt,u.right0.contDiff.contDiffAt⟩
  · intro x _
    have he : fderiv ℝ (u.mark p).F = fun _ => scalar0 p := by
      funext y
      exact (((scalar0 p).hasFDerivAt (x := y)).add_const p.1).fderiv
    change ‖second (u.mark p).F x‖ ≤ _ ∧ ‖second u.left0 x‖ ≤ 1 ∧ ‖second u.right0 x‖ ≤ 1
    rw [second_linear,second_linear]
    have h₀ : second (u.mark p).F x = 0 := by rw [second,he];simp
    rw [h₀]
    rw [@norm_zero (Ends →L[ℝ] Ends →L[ℝ] ℝ) _,@norm_zero (Ends →L[ℝ] Ends →L[ℝ] Right) _,
      @norm_zero (Ends →L[ℝ] Ends →L[ℝ] Left) _]
    exact ⟨mul_nonneg u.pos.le (sq_nonneg _),zero_le_one,zero_le_one⟩

theorem mark_good (hp : p ∈ parameterBox (s^10)) : u.Good (u.mark p) 0 := by
  have hd : u.Drift (u.mark p) 0 := by simp [Drift,mark,radius]
  refine ⟨hd,fun j => assemble (u.round _ (u.mark_bounds hp)) u.small u.sizes u.bend
    (fun _ => rfl) (fun _ => rfl) ?_ (u.mark_control hp) (fun i => (u.cells_data _ hd j i).1)⟩
  intro k x _
  change (u.mark p).F (x,0,0) = x + ((u.mark p).F (x,0,0)-x)
  ring

theorem mark_left (p : Tuning.Point) (j : Fin 4) (x : Ends) :
    u.DL (u.mark p) 0 j ((u.mark p).L x) =
      (m.r.σ • (u.t • x.2.2.1)+e,m.r.lam • (u.t • x.2.2.2)) := by
  change (e,0)+(0 : Right)+(u.v*u.a^0) •
      ((m.r.σ*u.t/u.v) • x.2.2.1,(m.r.lam*u.t/u.v) • x.2.2.2) = _
  simp only [pow_zero,mul_one,add_zero,Prod.smul_mk,Prod.mk_add_mk,zero_add,
    smul_smul,mul_div_cancel₀ _ u.vpos.ne']
  rw [add_comm e]

theorem mark_right (p : Tuning.Point) (j : Fin 4) (x : Ends) :
    u.DR (u.mark p) 0 j ((u.mark p).R x) =
      (1+m.r.σ*(u.t*x.2.1.1),m.r.lam • (u.t • x.2.1.2)) := by
  change (1,0)+(0 : Left)+(u.v*u.a^0) •
      ((m.r.σ*u.t/u.v) • x.2.1.1,(m.r.lam*u.t/u.v) • x.2.1.2) = _
  simp only [pow_zero,mul_one,add_zero,Prod.smul_mk,Prod.mk_add_mk,zero_add,
    smul_smul,mul_div_cancel₀ _ u.vpos.ne',smul_eq_mul]
  rw [← mul_assoc u.v,mul_div_cancel₀ _ u.vpos.ne',mul_assoc]

private theorem decode {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ) (x z y w : W) :
    x + (z+u.radius n • w) + u.radius (n+1) • (u.a⁻¹ • (y-w)) =
      x+z+u.radius n • y := by
  rw [show u.radius (n+1) = u.radius n*u.a by rw [radius,radius,pow_succ,mul_assoc],
    smul_smul,mul_assoc,mul_inv_cancel₀ u.apos.ne',mul_one,smul_sub]
  abel

theorem decoded_step {j : Fin 4} {x : Ends} (hx : x ∈ RoundBox.box (s^4) j) (n : ℕ) :
    let y := child (u.rows X n j) (s^4) u.t 0 x
    let z := child (u.rows X n j) (s^4) u.t 3 x
    (u.step X n).F x = 1-(1-X.F z)/(s^4) ∧
    u.DL (u.step X n) (n+1) j ((u.step X n).L x) = u.DL X n 0 (X.L y) ∧
    u.DR (u.step X n) (n+1) j ((u.step X n).R x) = u.DR X n 3 (X.R z) := by
  have hr := pow_pos m.scale.pos 4
  dsimp only [step]
  rw [(glue_local hr u.small hx _).eq_of_nhds,(glue_local hr u.small hx _).eq_of_nhds,
    (glue_local hr u.small hx _).eq_of_nhds]
  exact ⟨rfl,u.decode n _ _ (u.oldL X n j x) (u.oldL X n j (base (s^4) j)),
    u.decode n _ _ (u.oldR X n j x) (u.oldR X n j (base (s^4) j))⟩

def state (p : Tuning.Point) : ℕ → State
  | 0 => u.mark p
  | n+1 => u.step (state p n) n

def scalar : Tuning.Sequence := fun n p => (u.state p n).disp

theorem initial (p : Tuning.Point) :
    u.scalar 0 p = Global.firstDisplacement (s^4) p := by
  rw [scalar,state,u.mark_disp]
  funext x
  exact (Global.first_formula m.scale.pos p x).symm

theorem valid (hp : p ∈ parameterBox (s^10))
    (h : ∀ k ≤ n, pairs u.scalar k p ∈ parameterBox (s^10)) :
    u.Good (u.state p n) n := by
  induction n with
  | zero => exact u.mark_good hp
  | succ n ih =>
    exact u.good_step _ (ih (fun i hi => h i (by omega))) (h _ le_rfl)

theorem localStep
    (hp : p ∈ admissible (s^4) (s^10) u.scalar (fun _ _ => True) (n+1))
    (x : ℝ) (hx : x ∈ intervals (s^4)) :
    ∃ (c : Cells) (P : Passages) (ε : ℝ),
      c.Certified (s^4) (s^10) ε (u.scalar n p) P x ∧
      u.scalar (n+1) p =ᶠ[𝓝 x] c.next (s^4) := by
  have hg := u.valid (n := n) hp.1 fun k hk => (hp.2 k (by omega)).1
  have hr := pow_pos m.scale.pos 4
  obtain ⟨j,hj⟩ := intervals_box hr hx
  refine ⟨u.rows (u.state p n) n j,_,_,(hg.2 j).certified hj u.tiny,?_⟩
  rw [scalar,state,u.disp_step]
  exact update_local hr u.small hj.1

def InBox (p : Rect s) := ∀ n, pairs u.scalar n p.val ∈ parameterBox (s^10)

theorem all_good {p : Rect s} (h : u.InBox p) (n : ℕ) :
    u.Good (u.state p.val n) n := u.valid p.property (fun k _ => h k)

def levels {p : Rect s} (h : u.InBox p) : Levels (RoundBox.box (s^4)) Right Left where
  row := fun n => u.rows (u.state p.val n) n
  r := s^4
  δ := fun _ => u.t
  rate := by linarith [u.small]
  ends := fun _ => ⟨u.tpos.le,u.tle⟩
  bounds := fun n j => ((u.all_good h n).2 j).row.bounds
  box := fun _ _ _ => Set.Subset.rfl
  enclosure := fun n j _ hx => ((u.all_good h n).2 j).row.encloses u.tpos.le u.tle hx

/-- Decode all levels into physical passage equations for the prescribed
piecewise scalar solution. No additional matching tables are needed. -/
def system {p : Rect s} (h : u.InBox p) : m.CellSystem p where
  B := RoundBox.box (s^4)
  compact := box_compact _ _
  some := ⟨_,box_base (pow_pos m.scale.pos 4) _⟩
  unit := fun j => box_unit (pow_pos m.scale.pos 4) (by linarith [u.small]) j
  level := u.levels h
  t := u.t
  pos := u.tpos.le
  small := u.tle
  rate := rfl
  scale := fun _ => rfl
  DL := fun n => u.DL (u.state p.val n) n
  DR := fun n => u.DR (u.state p.val n) n
  same := fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩
  start := fun j x _ => ⟨u.mark_scalar _ x,u.mark_left _ j x,u.mark_right _ j x⟩
  update := fun n j x => u.decoded_step (u.state p.val n) x.property n
  cell := fun n j i w hw => (u.cells_data _ (u.all_good h n).1 j i).2 w hw

theorem recurrence {p : Rect s} (h : u.InBox p) (hb : SwitchBound d R) :
    ∃ x ∈ (m.member p).regions.O,
      Tendsto (fun k : ℕ => (m.member p).stage.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) :=
  (u.system h).recurrence hb

section Limits
variable {I : Type} {f : Filter I} {T : I → State} {X₀ : State}

/-- Convergence of the centers and of the three link maps along the
given parameter filter. Only inputs in the appropriate branch are used. -/
structure Limit (r : ℝ) (f : Filter I) (T : I → State) (X₀ : State) : Prop where
  dl : ∀ j, Tendsto (fun i => (T i).DL j) f (𝓝 (X₀.DL j))
  dr : ∀ j, Tendsto (fun i => (T i).DR j) f (𝓝 (X₀.DR j))
  map : ∀ {j x} {y : I → Ends}, x ∈ RoundBox.box r j →
    (∀ᶠ i in f, y i ∈ RoundBox.box r j) → Tendsto y f (𝓝 x) →
    Tendsto (fun i => (T i).F (y i)) f (𝓝 (X₀.F x)) ∧
    Tendsto (fun i => (T i).L (y i)) f (𝓝 (X₀.L x)) ∧
    Tendsto (fun i => (T i).R (y i)) f (𝓝 (X₀.R x))

def adjust (n : ℕ) (j : Fin 3) (X Z : State) (w : Arguments) : Arguments :=
  (w.1,w.2.1 + (u.radius n)⁻¹ • (Z.DR j.castSucc-X.DR j.castSucc),
    w.2.2 + (u.radius n)⁻¹ • (Z.DL j.succ-X.DL j.succ))

theorem cells_adjust (n : ℕ) (j : Fin 3) (k : Fin 4) (X Z : State) (w : Arguments) :
    u.cells Z n k j w = u.cells X n k j (u.adjust n j X Z w) := by
  have hl : Cell.left (u.offset X n j) (u.adjust n j X Z w).2.1 =
      Cell.left (u.offset Z n j) w.2.1 := by
    change ((1,0) : Left)+X.DR j.castSucc + u.radius n • (w.2.1 + (u.radius n)⁻¹ •
      (Z.DR j.castSucc-X.DR j.castSucc)) = ((1,0) : Left)+Z.DR j.castSucc+u.radius n • w.2.1
    rw [smul_add,smul_inv_smul₀ (u.radius_pos n).ne']
    abel
  have hr : Cell.right (u.offset X n j) (u.adjust n j X Z w).2.2 =
      Cell.right (u.offset Z n j) w.2.2 := by
    change ((e,0) : Right)+X.DL j.succ + u.radius n • (w.2.2 + (u.radius n)⁻¹ •
      (Z.DL j.succ-X.DL j.succ)) = ((e,0) : Right)+Z.DL j.succ+u.radius n • w.2.2
    rw [smul_add,smul_inv_smul₀ (u.radius_pos n).ne']
    abel
  simp only [cells,Cell.cell,Cell.output,Cell.args,hl,hr]
  rfl

theorem cells_limit {j : Fin 3} {k : Fin 4} {w : Arguments} {v : I → Arguments}
    (h : Limit (s^4) f T X₀) (hg : u.Good X₀ n) (hw : OnBranch (s^4) j k w)
    (hv : Tendsto v f (𝓝 w)) :
    Tendsto (fun i => u.cells (T i) n k j (v i)) f (𝓝 (u.cells X₀ n k j w)) := by
  have h₁ := (continuous_fst.tendsto _).comp hv
  have h₂ := (continuous_snd.tendsto _).comp hv
  have hl := ((continuous_fst.tendsto _).comp h₂).add (tendsto_const_nhds (x := (u.radius n)⁻¹) |>.smul
    ((h.dr j.castSucc).sub (tendsto_const_nhds (x := X₀.DR j.castSucc))))
  have hr := ((continuous_snd.tendsto _).comp h₂).add (tendsto_const_nhds (x := (u.radius n)⁻¹) |>.smul
    ((h.dl j.succ).sub (tendsto_const_nhds (x := X₀.DL j.succ))))
  have ht : Tendsto (fun i => u.adjust n j X₀ (T i) (v i)) f (𝓝 w) := by
    simpa only [sub_self,smul_zero,add_zero,Prod.mk.eta] using!
      h₁.prodMk_nhds (hl.prodMk_nhds hr)
  have hc := ((u.cells_data X₀ hg.1 k j).1.smooth w hw).continuousAt
  exact (hc.tendsto.comp ht).congr' (Eventually.of_forall fun i =>
    (u.cells_adjust n j k X₀ (T i) (v i)).symm)

theorem internal_limit {j : Fin 4} {x : Ends} {y : I → Ends}
    (h : Limit (s^4) f T X₀) (hg : u.Good X₀ n)
    (hG : ∀ᶠ i in f, u.Good (T i) n)
    (hx : x ∈ RoundBox.box (s^4) j) (hy : ∀ᶠ i in f, y i ∈ RoundBox.box (s^4) j)
    (ht : Tendsto y f (𝓝 x)) :
    Tendsto (fun i => (u.rows (T i) n j).solution (endData (s^4) u.t (y i))) f
      (𝓝 ((u.rows X₀ n j).solution (endData (s^4) u.t x))) := by
  let c := u.rows X₀ n j
  let C := fun i => u.rows (T i) n j
  let L : Ends →L[ℝ] Ends := endLinear (s^4) u.t
  let z := L x
  let w := c.solution z
  let v := fun i => (C i).solution (L (y i))
  have hs : c.Solves z w := (hg.2 j).row.encloses u.tpos.le u.tle hx |>.solve (hg.2 j).row.bounds
  have h₀ : ∀ k, arg z w k ∈ RoundBox.box (s^4) k := hs.1.1
  have hv (k : Fin 4) := h.map (h₀ k) (Eventually.of_forall fun _ => h₀ k) tendsto_const_nhds
  have hin (k : Fin 3) : Tendsto (fun i => (C i).input z w k) f (𝓝 (c.input z w k)) :=
    (hv k.castSucc).1.prodMk_nhds ((hv k.castSucc).2.2.prodMk_nhds (hv k.succ).2.1)
  have hd : ∀ᶠ i in f, w ∈ (C i).domain z := by
    have had (k : Fin 3) : ∀ᶠ i in f, (C i).input z w k ∈ (C i).cell k :=
      (hin k).eventually ((hg.2 j).row.cell_open u.tpos.le u.tle hx
        ((hg.2 j).graph_dist u.tpos.le u.tle hx) k)
    filter_upwards [eventually_all.mpr had] with i hi
    exact ⟨h₀,hi⟩
  have hH : Tendsto (fun i => (C i).H z w) f (𝓝 w) := by
    have he : Tendsto (fun i => (C i).H z w) f (𝓝 (c.H z w)) :=
      tendsto_pi_nhds.mpr fun k => u.cells_limit (k := j) (j := k) h hg (hs.1.2 k) (hin k)
    rwa [hs.2] at he
  have ha : Tendsto (fun i => (C i).residualMap (z,w)) f (𝓝 ((z,0) : RoundBox.Joint)) := by
    have hzero : Tendsto (fun i => w-(C i).H z w) f (𝓝 (0 : Internal)) := by
      simpa only [sub_self] using! (tendsto_const_nhds (x := w)).sub hH
    exact tendsto_const_nhds.prodMk_nhds hzero
  have hb : Tendsto (fun i => (L (y i),(0 : Internal))) f (𝓝 ((z,0) : RoundBox.Joint)) :=
    (L.continuous.continuousAt.tendsto.comp ht).prodMk_nhds tendsto_const_nhds
  have hbound : Tendsto (fun i => 32 * dist ((C i).residualMap (z,w)) (L (y i),(0 : Internal)))
      f (𝓝 0) := by
    simpa only [dist_self,mul_zero] using! (tendsto_const_nhds (x := (32:ℝ))).mul (ha.dist hb)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hbound
  filter_upwards [hG,hy,hd] with i hi hyi hdi
  have hs' : (C i).Solves (L (y i)) (v i) :=
    ((hi.2 j).row.encloses u.tpos.le u.tle hyi).solve (hi.2 j).row.bounds
  have he := (hi.2 j).row.bounds.lower hs' hdi
  have hres : (C i).residualMap (L (y i),v i) = (L (y i),0) := by
    change (L (y i),v i-(C i).H (L (y i)) (v i)) = _
    rw [hs'.2,sub_self]
  rw [hres] at he
  change dist (v i) w ≤ _
  rw [dist_comm]
  exact (le_max_right _ _).trans he

theorem child_limit {j : Fin 4} {x : Ends} {y : I → Ends}
    (h : Limit (s^4) f T X₀) (hg : u.Good X₀ n)
    (hG : ∀ᶠ i in f, u.Good (T i) n)
    (hx : x ∈ RoundBox.box (s^4) j) (hy : ∀ᶠ i in f, y i ∈ RoundBox.box (s^4) j)
    (ht : Tendsto y f (𝓝 x)) (k : Fin 4) :
    let z := child (u.rows X₀ n j) (s^4) u.t k x
    let v := fun i => child (u.rows (T i) n j) (s^4) u.t k (y i)
    Tendsto (fun i => (T i).F (v i)) f (𝓝 (X₀.F z)) ∧
    Tendsto (fun i => (T i).L (v i)) f (𝓝 (X₀.L z)) ∧
    Tendsto (fun i => (T i).R (v i)) f (𝓝 (X₀.R z)) := by
  let L : Ends →L[ℝ] Ends := endLinear (s^4) u.t
  let R : RoundBox.Joint →L[ℝ] Ends := argLinear k
  have hL := L.continuous.continuousAt.tendsto.comp ht
  have hR := R.continuous.continuousAt.tendsto.comp
    (hL.prodMk_nhds (u.internal_limit h hg hG hx hy ht))
  refine h.map ((hg.2 j).row.child_mem u.tpos.le u.tle hx k) ?_ hR
  filter_upwards [hG,hy] with i hi hyi using (hi.2 j).row.child_mem u.tpos.le u.tle hyi k

theorem step_eq (X : State) (n : ℕ) {j : Fin 4} {x : Ends}
    (hx : x ∈ RoundBox.box (s^4) j) :
    (u.step X n).F x = 1-(1-X.F (child (u.rows X n j) (s^4) u.t 3 x))/(s^4) ∧
    (u.step X n).L x = recenter (s^4) u.a j (u.oldL X n j) x ∧
    (u.step X n).R x = recenter (s^4) u.a j (u.oldR X n j) x := by
  have hr := pow_pos m.scale.pos 4
  dsimp only [step]
  rw [(glue_local hr u.small hx _).eq_of_nhds,(glue_local hr u.small hx _).eq_of_nhds,
    (glue_local hr u.small hx _).eq_of_nhds]
  exact ⟨rfl,rfl,rfl⟩

theorem step_limit (h : Limit (s^4) f T X₀) (hg : u.Good X₀ n)
    (hG : ∀ᶠ i in f, u.Good (T i) n) :
    Limit (s^4) f (fun i => u.step (T i) n) (u.step X₀ n) := by
  have hbase (j : Fin 4) := box_base (pow_pos m.scale.pos 4) j
  have hc (j k : Fin 4) := u.child_limit h hg hG (hbase j)
    (Eventually.of_forall fun _ => hbase j) tendsto_const_nhds k
  constructor
  · intro j
    exact (h.dl 0).add ((tendsto_const_nhds (x := u.radius n)).smul (hc j 0).2.1)
  · intro j
    exact (h.dr 3).add ((tendsto_const_nhds (x := u.radius n)).smul (hc j 3).2.2)
  · intro j x y hx hy ht
    have hv := u.child_limit h hg hG hx hy ht
    have ha := u.step_eq X₀ n hx
    rw [ha.1,ha.2.1,ha.2.2]
    have h₁ : Tendsto (fun _ => (1:ℝ)) f (𝓝 1) := tendsto_const_nhds
    refine ⟨?_,?_,?_⟩
    · apply (h₁.sub ((h₁.sub (hv 3).1).div_const (s^4))).congr'
      filter_upwards [hy] with i hi using (u.step_eq (T i) n hi).1.symm
    · apply ((tendsto_const_nhds (x := u.a⁻¹)).smul ((hv 0).2.1.sub (hc j 0).2.1)).congr'
      filter_upwards [hy] with i hi using (u.step_eq (T i) n hi).2.1.symm
    · apply ((tendsto_const_nhds (x := u.a⁻¹)).smul ((hv 3).2.2.sub (hc j 3).2.2)).congr'
      filter_upwards [hy] with i hi using (u.step_eq (T i) n hi).2.2.symm

def admiss (n : ℕ) := admissible (s^4) (s^10) u.scalar (fun _ _ => True) n

theorem state_limit {q : I → Point} (hp : p ∈ u.admiss n)
    (hq : ∀ᶠ i in f, q i ∈ u.admiss n) (hi : Tendsto q f (𝓝 p)) :
    Limit (s^4) f (fun i => u.state (q i) n) (u.state p n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds,?_⟩
    intro j x y hx hy ht
    have h₁ := (continuous_fst.tendsto _).comp hi
    have h₂ := (continuous_snd.tendsto _).comp hi
    exact ⟨(((tendsto_const_nhds (x := (1:ℝ))).add h₂).mul
      ((continuous_fst.tendsto _).comp ht)).add h₁,
      (u.left0.continuous.tendsto _).comp ht,(u.right0.continuous.tendsto _).comp ht⟩
  | succ n ih =>
    have hs : u.admiss (n+1) ⊆ u.admiss n := fun _ hq => ⟨hq.1,fun k hk => hq.2 k (by omega)⟩
    have hg (q : Point) (hq : q ∈ u.admiss (n+1)) : u.Good (u.state q n) n :=
      u.valid hq.1 fun k hk => (hq.2 k (by omega)).1
    exact u.step_limit (ih (hs hp) (hq.mono fun _ h => hs h)) (hg p hp)
      (hq.mono fun i h => hg (q i) h)

#print axioms state_limit

end Limits

/-- A uniform bound for the one-sided scalar curvature at the new level.
Only the earlier jets have been selected. -/
theorem curve (hp : p ∈ u.admiss (n+1)) {x : ℝ} (hx : x ∈ Icc 0 (s^4)) :
    ContDiffAt ℝ 2 (u.scalar (n+1) p) x ∧
      |deriv (deriv (u.scalar (n+1) p)) x| ≤ u.H*(s^4)^2 := by
  have hg := u.valid (n := n) hp.1 fun k hk => (hp.2 k (by omega)).1
  let X := u.state p n
  let c := u.rows X n 0
  have hr := pow_pos m.scale.pos 4
  have hz : (x,0,0) ∈ RoundBox.box (s^4) 0 := by
    refine ⟨?_,by simp⟩
    change |x-Tuning.center (s^4) 0| ≤ RoundBox.radius (s^4) 0
    norm_num [Tuning.center,DigitsReal.digit,RoundBox.radius,DigitsReal.width,abs_of_nonneg hx.1]
    linarith [hx.2]
  have he : u.scalar (n+1) p =ᶠ[𝓝 x] fun y => slice (c.scaled (s^4) (s^4) u.t) 0 y - y := by
    rw [scalar,state,u.disp_step]
    exact (update_local (b := u.rows X n) hr u.small hz.1).trans
      (Eventually.of_forall fun y => (slice_next c (s^4) u.t y).symm)
  obtain ⟨hs,hk⟩ := (hg.2 0).scalar_jet u.tpos.le u.tle hz
  obtain ⟨hd,hb⟩ := control_slice hs hk
  exact ⟨hd.congr_of_eventuallyEq he,
    le_trans (le_of_eq (congrArg (fun z : ℝ => |z|) he.deriv.deriv_eq)) hb⟩

theorem scalar_limit (hp : p ∈ u.admiss n) {x : ℝ} (hx : x ∈ Icc 0 (s^4)) :
    Tendsto (fun q => u.scalar n q x) (𝓝[u.admiss n] p) (𝓝 (u.scalar n p x)) := by
  have hs := u.state_limit (q := id) (f := 𝓝[u.admiss n] p) hp
    self_mem_nhdsWithin nhdsWithin_le_nhds
  have hz : (x,0,0) ∈ RoundBox.box (s^4) 0 := by
    refine ⟨?_,by simp⟩
    change |x-Tuning.center (s^4) 0| ≤ RoundBox.radius (s^4) 0
    norm_num [Tuning.center,DigitsReal.digit,RoundBox.radius,DigitsReal.width,abs_of_nonneg hx.1]
    linarith [hx.1,hx.2]
  exact (hs.map hz (Eventually.of_forall fun _ => hz) tendsto_const_nhds).1.sub
    (tendsto_const_nhds (x := x))

private theorem slope_estimate (hp : p ∈ u.admiss (n+1)) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ s^4) :
    let F := u.scalar (n+1) p
    dist (deriv F 0) ((F x-F 0)/x) ≤ u.H*(s^4)^2*x := by
  let F := u.scalar (n+1) p
  have hh (y : ℝ) (hy : y ∈ Icc 0 x) := u.curve hp (x := y) ⟨hy.1,hy.2.trans hx'⟩
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : DifferentiableAt ℝ F y :=
    (hh y hy).1.differentiableAt (by decide)
  have hd' (y : ℝ) (hy : y ∈ Icc 0 x) : DifferentiableAt ℝ (deriv F) y := by
    have hu := ((hh y hy).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (hu.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) y)).differentiableAt
  have hD : DifferentiableOn ℝ F (Icc 0 x) := fun y hy => (hd y hy).differentiableWithinAt
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope F hx hD.continuousOn (hD.mono Ioo_subset_Icc_self)
  have hm := (convex_Icc (𝕜 := ℝ) (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le hd'
    (fun z hz => by rw [Real.norm_eq_abs];exact (hh z hz).2)
    (left_mem_Icc.mpr hx.le) (Ioo_subset_Icc_self hy)
  change dist (deriv F 0) ((F x-F 0)/x) ≤ _
  rw [sub_zero] at he
  rw [sub_zero,Real.norm_eq_abs y,abs_of_pos hy.1] at hm
  rw [← he,dist_comm,dist_eq_norm]
  exact hm.trans (mul_le_mul_of_nonneg_left hy.2.le (mul_nonneg u.pos.le (sq_nonneg _)))

theorem slope_limit (hp : p ∈ u.admiss (n+1)) :
    Tendsto (fun q => deriv (u.scalar (n+1) q) 0) (𝓝[u.admiss (n+1)] p)
      (𝓝 (deriv (u.scalar (n+1) p) 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let A := u.H*(s^4)^2
  have hr := pow_pos m.scale.pos 4
  have hA : 0 < A := mul_pos u.pos (sq_pos_of_pos hr)
  let x := min (s^4) (ε/4/A)
  have hx : 0 < x := lt_min hr (by positivity)
  have hx' : x ≤ s^4 := min_le_left _ _
  have hd : A*x ≤ ε/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (min_le_right _ _)
  let G := fun q => (u.scalar (n+1) q x - u.scalar (n+1) q 0)/x
  have ht : Tendsto G (𝓝[u.admiss (n+1)] p) (𝓝 (G p)) :=
    ((u.scalar_limit hp ⟨hx.le,hx'⟩).sub (u.scalar_limit hp ⟨le_rfl,hr.le⟩)).div_const x
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp ht (ε/4) (by positivity)]
    with q hq h
  let D := fun q => deriv (u.scalar (n+1) q) 0
  have h₁ : dist (D q) (G q) ≤ ε/4 := (u.slope_estimate hq hx hx').trans hd
  have h₂ : dist (D p) (G p) ≤ ε/4 := (u.slope_estimate hp hx hx').trans hd
  change dist (D q) (D p) < ε
  rw [dist_comm] at h₂
  exact lt_of_le_of_lt (dist_triangle (D q) (G q) (D p)) (by
    linarith only [h₁,h₂,h,dist_triangle (G q) (G p) (D p),he])

theorem cont (n : ℕ) : ContinuousOn (pairs u.scalar n) (u.admiss n) := by
  cases n with
  | zero =>
    have he : pairs u.scalar 0 = id := by
      funext q
      rw [pairs,scalar,state,u.mark_disp]
      simp [jet]
    rw [he]
    exact continuous_id.continuousOn
  | succ n =>
    intro p hp
    exact (u.scalar_limit hp ⟨le_rfl,(pow_pos m.scale.pos 4).le⟩).prodMk_nhds (u.slope_limit hp)

/-- The nested choice is now unconditional for a plan. -/
theorem selected (u : Plan m) : ∃ p : Rect s, u.InBox p := by
  have step (n : ℕ) (q : Point) (hq : q ∈ u.admiss (n+1)) :
      Tuning.Comparison (s^4) (s^10) (u.scalar n q) (u.scalar (n+1) q) ∧ True := by
    have hg := u.valid (n := n) hq.1 fun k hk => (hq.2 k (by omega)).1
    refine ⟨?_,trivial⟩
    change Tuning.Comparison _ _ (u.state q n).disp (u.state q (n+1)).disp
    rw [state,u.disp_step]
    exact update_comparison hg.2 u.tiny
  obtain ⟨p,hp,h⟩ := Tuning.select (pow_pos m.scale.pos 4) (by linarith [u.small])
    (pow_pos m.scale.pos 10) u.scalar (fun _ _ => True)
    (fun q _ => ⟨fun x => by rw [u.initial,Global.first_formula m.scale.pos],trivial⟩)
    u.cont step
  exact ⟨⟨p,hp⟩,fun n => (h n).1⟩

theorem recurrent (u : Plan m) (hb : SwitchBound d R) :
    ∃ p : Rect s, ∃ x ∈ (m.member p).regions.O,
      Tendsto (fun k : ℕ => (m.member p).stage.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) := by
  obtain ⟨p,h⟩ := u.selected
  exact ⟨p,u.recurrence h hb⟩
#print axioms cont
#print axioms selected
#print axioms recurrent

#print axioms system
#print axioms recurrence
#print axioms localStep
#print axioms decoded_step
#print axioms mark_good

#print axioms good_step
#print axioms cells_data
#print axioms plans
end Plan

/-- A nominal recurrent point for the global trapping model, with the
rate order from the construction. Neither a matched tree nor a parameter
selection is assumed. -/
theorem nominal_family (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100) :
    ∀ᶠ R : ℝ in atTop, ∃ K : Set Concrete.V, IsCompact K ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ l ∈ Ioo 0 σ, ∃ (m : Family d b R s σ l δ K) (p : Rect s),
        ∃ x ∈ (m.member p).regions.O,
          Tendsto (fun k : ℕ => (m.member p).stage.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) := by
  filter_upwards [global_trapping d hb hb',switch_bound d] with R hr hR
  obtain ⟨K,hK,h⟩ := hr
  refine ⟨K,hK,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ,plans (K := K) (R := R) (δ := δ) d (canonicalArcs d) hb]
    with s hs hplan
  filter_upwards [hs,hplan] with σ hσ hp l hl
  obtain ⟨m⟩ := hσ l hl
  obtain ⟨u⟩ := hp l hl m
  exact ⟨m,u.recurrent hR⟩

#print axioms nominal_family

end Closing.Fold.Nominal.Rows
