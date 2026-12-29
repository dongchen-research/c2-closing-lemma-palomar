module

public import ClosingVerification.GlobalLinks
public import ClosingVerification.NominalAngle
public import ClosingVerification.TranslatedSaddle
public import ClosingVerification.LocalGrowthBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Sections 5 and 6, nominal gluing. An exact switch match at the two
ends of a gap between marks gives a path in the compactified map. The
radius is fixed before the scalar and strong rates. No bounds on the
unknowns at the switch, or on the intermediate iterates, are needed. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold
open Local Angular LinkRound Unfold
set_option maxHeartbeats 1300000
variable {Δ b s σ l R δ t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}

/-- A test independent of all rates and both lengths. -/
def SwitchBound (d : Switch.Data Δ) (R : ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) (1/2), ∀ y : ℝ, ‖y‖ ≤ 2 → ∀ z : Clock, ‖z‖ ≤ 2 →
    ∀ U : Local.Last, ‖Gph d.B r (y,z,U)‖ ≤ 2*R → ‖U‖ ≤ R

theorem switch_bound (d : Switch.Data Δ) : ∀ᶠ R in atTop, SwitchBound d R := by
  obtain ⟨c,hc,hlo⟩ := Gph_lower d.geom
  obtain ⟨L,hL,hup⟩ := Gph_diff d.B 2
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((2+2*L)/c)]
    with R hR hbig
  intro r hr y hy z hz U hU
  by_contra! hh
  have hquad := hlo r hr U
  have hdiff := hup r hr y hy z hz U
  have hsum := norm_le_norm_sub_add (Gph d.B r (0,0,U)) (Gph d.B r (y,z,U))
  rw [norm_sub_rev] at hsum
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp (hbig.trans hh.le))
    (norm_nonneg U)
  have hlin := mul_le_mul_of_nonneg_left (hR.trans hh.le) hL.le
  nlinarith only [hquad,hdiff,hU,hsum,hmul,hlin,hh]

private theorem iterate_entry {q : Bool} {x : Model} {r : Rates}
    (h : Entry R q x) (hs : Small r) (hf : Escape.Fast r) (n : ℕ) :
    Entry R q ((loop r q)^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next hs hf

private theorem iterate_exit {q : Bool} {x : Model} {r : Rates}
    (hs : Small r) (hf : Escape.Fast r) (n : ℕ)
    (h : Exit R q ((loop r q)^[n] x)) : Exit R q x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (h.prev hs hf)

private theorem marker_bounds {r : Rates} (hs : Small r) (hf : Escape.Fast r)
    (hR : 1 ≤ R) {x : Model} (hx : x ∈ Escape.marker r.σ R)
    (ρ ξ ζ : ℝ) : Stay R true x ∧ Entry R false (r.mark ρ ξ ζ x) := by
  obtain ⟨hy,hz,hu⟩ := hx
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hu
  have hm := abs_le.mp hy
  have he := hs.σ
  have ho := r.hσ
  have hl : ‖r.lam • x.2‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf.lam])).trans
      (by linarith [hu.2])
  have h₀ : |x.1.2.1 0 - 1| ≤ r.σ := (norm_le_pi_norm (x.1.2.1-e) 0).trans hz
  have h₁ : |x.1.2.1 1 - 0| ≤ r.σ := (norm_le_pi_norm (x.1.2.1-e) 1).trans hz
  refine ⟨⟨⟨?_,by linarith [hu.2], fun _ => by linarith [hu.1.1]⟩,
    ⟨?_,by linarith [hu.1.2],by simp⟩⟩,⟨?_,hl,by simp⟩⟩
  · change x.1.1 ∈ Icc (-10:ℝ) 2
    constructor <;> linarith
  · intro i
    change |x.1.2.1 i| ≤ 2
    rw [abs_le] at h₀ h₁ ⊢
    fin_cases i <;> norm_num <;> constructor <;> linarith
  · change 1+r.σ*x.1.1 ∈ Icc (-1:ℝ) 2
    constructor <;> nlinarith [hm.1,hm.2]

private theorem switch_endpoints (hb : SwitchBound d R) (hr : s^4 ∈ Icc (0:ℝ) (1/2))
    {v : Model} (hv : Entry R false v)
    (hw : Exit R true (switch (Gph d.B (s^4)) v)) :
    Exit R false v ∧ Entry R true (switch (Gph d.B (s^4)) v) := by
  let z := Local.flip (v.1.2.1 - (16:ℝ) • e)
  have hy : v.1.1 ∈ Icc (-1:ℝ) 2 := hv.y
  have hy' : ‖v.1.1‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hy.1],hy.2⟩
  have hz : ∀ i, |z i| ≤ 2 := hw.clock
  have hzn : ‖z‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr hz
  have hG : ‖Gph d.B (s^4) (v.1.1,z,v.1.2.2) - v.2‖ ≤ R := hw.fast
  have hG' : ‖Gph d.B (s^4) (v.1.1,z,v.1.2.2)‖ ≤ 2*R := by
    linarith only [norm_le_norm_sub_add (Gph d.B (s^4) (v.1.1,z,v.1.2.2)) v.2,hG,hv.stable]
  have hu := hb _ hr _ hy' _ hzn _ hG'
  rw [Prod.norm_def,max_le_iff] at hu
  have hR := (norm_nonneg _).trans hu.1
  refine ⟨⟨?_,hu.2,fun _ => hu.1⟩,⟨?_,?_,?_⟩⟩
  · have h₀ : |-(v.1.2.1 0 - 16*1)| ≤ 2 := hz 0
    have h₁ : |v.1.2.1 1 - 16*0| ≤ 2 := hz 1
    intro i
    change |v.1.2.1 i| ≤ 32
    rw [abs_le] at h₀ h₁ ⊢
    fin_cases i <;> norm_num <;> constructor <;> linarith
  · change -6-v.1.1 ∈ Icc (-10:ℝ) 2
    constructor <;> linarith [hy.1,hy.2]
  · change ‖cons v.1.2.2.1 (tail v.1.2.2.2)‖ ≤ R
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hu.1
    | succ i =>
      rw [cons_succ]
      exact (norm_le_pi_norm v.1.2.2.2 i.succ).trans hu.2
  · intro _
    exact (norm_le_pi_norm v.1.2.2.2 0).trans hu.2

namespace Family
variable (a : Family d b R s σ l δ K) (p : Rect s)

/-- The only equation at the joint. Both ends use purely linear iterates
in their respective Euclidean charts, with no domain conditions. -/
def joint (n : ℕ) (x y : Model) : Prop :=
  switch (Gph d.B (s^4)) (a.r.P^[n+1] (a.r.mark (s^4) p.val.1 p.val.2 x)) =
    a.r.invQ^[n+1] y

theorem joint_passage (hb : SwitchBound d R) (ht : 0 ≤ t) (hu : t ≤ s^4)
    {x y : Ends} (hx : x ∈ unitEnds) (hy : y ∈ unitEnds) {n : ℕ}
    (h : a.joint p n (a.visit t x) (a.visit t y)) :
    a.Passage p n (a.visit t x) (a.visit t y) := by
  obtain ⟨hx',hi⟩ := marker_bounds a.small a.fast a.radius (a.read_marker ht hu hx)
    (s^4) p.val.1 p.val.2
  have hy' := (marker_bounds a.small a.fast a.radius (a.read_marker ht hu hy)
    (s^4) p.val.1 p.val.2).1.2
  let u := a.r.mark (s^4) p.val.1 p.val.2 (a.visit t x)
  let v := a.r.P^[n+1] u
  let w := switch (Gph d.B (s^4)) v
  have hq : Function.LeftInverse a.r.Q a.r.invQ :=
    fun z => a.r.qMap.apply_symm_apply z
  have he : (loop a.r true)^[n+1] w = a.visit t y := by
    change a.r.Q^[n+1] w = _
    rw [show w = a.r.invQ^[n+1] (a.visit t y) from h]
    exact hq.iterate _ _
  have hw := iterate_exit a.small a.fast (n+1) (x := w) (q := true) (he.symm ▸ hy' :
    Exit R true ((loop a.r true)^[n+1] w))
  have hv : Entry R false v := iterate_entry hi a.small a.fast (n+1)
  obtain ⟨h₁,h₂⟩ := switch_endpoints hb
    (show s^4 ∈ Icc (0:ℝ) (1/2) from ⟨by positivity,by linarith [a.scale.shift]⟩) hv hw
  exact ⟨hx',hi,h₁,h₂,hy',he⟩
/-- Physical data at the initial Q boundary and final P boundary of a
level n+1 link. Here ρ is the common weak quotient and t the common
fast scale. The two stable vectors have already been decoded. -/
def Qend (ρ t : ℝ) (n : ℕ) (X : ℝ) (s : Left) (L : Right) : Model :=
  (((t^(n+1))*s.1,L.1,ρ^(n+1)*X,L.2), (t^(n+1)) • s.2)

def Pend (ρ t : ℝ) (n : ℕ) (Y : ℝ) (u : Right) (R : Left) : Model :=
  ((R.1,(t^(n+1)) • u.1,ρ^(n+1)*(1-Y),(t^(n+1)) • u.2),R.2)

/-- A cell is checked in isolation. Its inputs are (F,R,L) and its
outputs (X',s',u). The stable components are decoded by the two
supplied affine changes of scale. -/
def CellEquation (n : ℕ) (t : ℝ) (decodeL : Right → Right) (decodeR : Left → Left)
    (w : ℝ × Left × Right) (z : Ends) : Prop :=
  switch (Gph d.B (s^4))
    (a.r.P^[n+1] (Pend (s^4) t n w.1 z.2.2 (decodeR w.2.1))) =
  a.r.invQ^[n+1] (Qend (s^4) t n z.1 z.2.1 (decodeL w.2.2))

/-- The nominal hypotheses now require only the individual cell solves,
the numerical link estimates in Levels and the one-round update rules.
There is no gluing, path, or full tree assumption. -/
structure CellSystem where
  B : Boxes Left Right
  compact : IsCompact (B 1)
  some : (B 1).Nonempty
  unit : ∀ j, B j ⊆ unitEnds
  level : Levels B Right Left
  t : ℝ
  pos : 0 ≤ t
  small : t ≤ s^4
  rate : level.r = s^4
  scale : ∀ n, level.δ n = t
  DL : ℕ → Digit → Right → Right
  DR : ℕ → Digit → Left → Left
  same : ∀ n e j, ∀ x ∈ B j,
    (level.row n e).F j x = (level.row n 0).F j x ∧
    (level.row n e).L j x = (level.row n 0).L j x ∧
    (level.row n e).R j x = (level.row n 0).R j x
  start : ∀ j, ∀ x ∈ B j,
    (level.row 0 0).F j x = x.1 + p.val.1 + p.val.2*x.1 ∧
    DL 0 j ((level.row 0 0).L j x) =
      (a.r.σ • (t • x.2.2.1)+e, a.r.lam • (t • x.2.2.2)) ∧
    DR 0 j ((level.row 0 0).R j x) =
      (1+a.r.σ*(t*x.2.1.1),a.r.lam • (t • x.2.1.2))
  update : ∀ n j (x : Domain B j),
    let u := level.child n j x 0
    let v := level.child n j x 3
    (level.row (n+1) 0).F j x = 1-(1-(level.row n 0).F 3 v)/(s^4) ∧
    DL (n+1) j ((level.row (n+1) 0).L j x) = DL n 0 ((level.row n 0).L 0 u) ∧
    DR (n+1) j ((level.row (n+1) 0).R j x) = DR n 3 ((level.row n 0).R 3 v)
  cell : ∀ n j i, ∀ w ∈ (level.row n j).cell i,
    a.CellEquation n t (DL n i.succ) (DR n i.castSucc) w ((level.row n j).C i w)

namespace CellSystem
variable {a : Family d b R s σ l δ K} {p : Rect s} (c : a.CellSystem p)

abbrev tree := c.level.tree (value c.B)

theorem bottom_bounds (n : ℕ) (j : Digit) (x : Domain c.B j) :
    c.tree.first n j x ∈ unitEnds ∧ c.tree.last n j x ∈ unitEnds := by
  induction n generalizing j with
  | zero => exact ⟨c.unit j x.property,c.unit j x.property⟩
  | succ n ih =>
    exact ⟨(ih 0 (c.level.child n j x 0)).1,(ih 3 (c.level.child n j x 3)).2⟩

theorem first (n : ℕ) (j : Digit) (x : Domain c.B j) :
    a.visit c.t (c.tree.first n j x) =
      Qend (s^4) c.t n x.val.1 x.val.2.1 (c.DL n j ((c.level.row n 0).L j x)) := by
  induction n generalizing j with
  | zero =>
    rw [(c.start j _ x.property).2.1]
    simp only [Qend,Nat.zero_add,pow_one]
    rfl
  | succ n ih =>
    let u := c.level.child n j x 0
    change a.visit c.t (c.tree.first n 0 u) = _
    have h₁ : u.val.1 = (s^4)*x.val.1 := by
      change c.level.r*x.val.1 = _
      rw [c.rate]
    have h₂ : u.val.2.1 = c.t • x.val.2.1 := by
      change c.level.δ n • x.val.2.1 = _
      rw [c.scale]
    rw [ih 0 u,(c.update n j x).2.1,h₁,h₂]
    simp only [Qend,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_smul,mul_assoc,
      pow_succ _ (n+1)]
    rfl

theorem last (n : ℕ) (j : Digit) (x : Domain c.B j) :
    a.r.mark (s^4) p.val.1 p.val.2 (a.visit c.t (c.tree.last n j x)) =
      Pend (s^4) c.t n ((c.level.row n 0).F j x) x.val.2.2
        (c.DR n j ((c.level.row n 0).R j x)) := by
  induction n generalizing j with
  | zero =>
    change (a.f p).step 0 (readMark (a.f p).rates (a.f p).r c.t x.val) = _
    rw [readMark_step,(c.start j _ x.property).1,(c.start j _ x.property).2.2]
    simp only [Pend,Nat.zero_add,pow_one]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) rfl
    change s^4*(1-p.val.1)-(1+p.val.2)*(s^4*x.val.1) =
      (s^4)*(1-(x.val.1+p.val.1+p.val.2*x.val.1))
    ring
  | succ n ih =>
    let v := c.level.child n j x 3
    change a.r.mark _ _ _ (a.visit c.t (c.tree.last n 3 v)) = _
    have h₁ : v.val.2.2 = c.t • x.val.2.2 := by
      change c.level.δ n • x.val.2.2 = _
      rw [c.scale]
    have h₂ (Y : ℝ) :
        (s^4)^(n+1+1)*(1-(1-(1-Y)/(s^4))) = (s^4)^(n+1)*(1-Y) := by
      rw [sub_sub_cancel,pow_succ,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 4 a.scale.pos.ne')]
    rw [ih 3 v,(c.update n j x).1,(c.update n j x).2.2,h₁]
    simp only [Pend,h₂,Prod.smul_fst,Prod.smul_snd,smul_smul,pow_succ c.t (n+1)]
    rfl

theorem glue (hb : SwitchBound d R) (n : ℕ) (j : Digit) (i : Fin 3)
    (x : Domain c.B i.castSucc) (y : Domain c.B i.succ)
    (h : (c.level.row n j).joined i x y) :
    a.Passage p n (a.visit c.t (c.tree.last n i.castSucc x))
      (a.visit c.t (c.tree.first n i.succ y)) := by
  apply a.joint_passage p hb c.pos c.small (c.bottom_bounds n _ x).2 (c.bottom_bounds n _ y).1
  obtain ⟨_,_,hw,he⟩ := h
  have hh := c.cell n j i _ hw
  obtain ⟨hf,_,hr⟩ := c.same n j i.castSucc _ x.property
  have hl := (c.same n j i.succ _ y.property).2.1
  rw [he,hf,hr,hl] at hh
  rw [joint,c.last,c.first]
  exact hh

def matchesOfCells (hb : SwitchBound d R) : a.Matches p where
  B := c.B
  compact := c.compact
  some := c.some
  unit := c.unit 1
  level := c.level
  t := c.t
  pos := c.pos
  small := c.small
  glue n j i x y h _ _ := c.glue hb n j i x y h

include c in
theorem recurrence (hb : SwitchBound d R) :
    ∃ x ∈ (a.member p).regions.O,
      Tendsto (fun k : ℕ => (a.member p).stage.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) :=
  a.recurrence p (c.matchesOfCells hb)
end CellSystem


end Family


namespace Nominal
open Local.TranslatedSaddle

/-- The signed plane clock for a passage read backwards. -/
def turn (z : Clock) := -rotInv z

private theorem rotate_smul (u : ℝ) (z : Clock) : rotInv (u • z) = u • rotInv z := by
  funext i
  fin_cases i <;> simp [rotInv] <;> ring

private theorem signed_step (r h : ℝ) (z : Clock) :
    rotInv (r • h • z) = (-r*h) • turn z := by
  rw [rotate_smul,rotate_smul,turn,neg_mul,neg_smul,smul_neg,neg_neg,smul_smul]

theorem P_power (r : Rates) (k : ℕ) (x : Model) :
    r.P^[k] x =
    (((-r.b)^k*x.1.1,r.σ⁻¹^k • Local.flip^[k] x.1.2.1,(-r.a)^k*x.1.2.2.1,
        r.lam⁻¹^k • x.1.2.2.2), r.lam^k • Local.flip^[k] x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [Rates.P,flip_smul,smul_smul,Function.iterate_succ_apply',pow_succ',mul_assoc]

theorem invQ_power (r : Rates) (k : ℕ) (x : Model) :
    r.invQ^[k] x =
    ((r.σ⁻¹^k*x.1.1,(-r.b)^k • turn^[k] x.1.2.1,(-r.a)^k*x.1.2.2.1,
        r.lam^k • x.1.2.2.2), r.lam⁻¹^k • Local.flip^[k] x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [Rates.invQ,signed_step]
    simp only [flip_smul,smul_smul,Function.iterate_succ_apply',pow_succ',mul_assoc,div_eq_mul_inv]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    ring

private theorem reflect_cancel {j : ℕ} (k : ℕ) (z : Fin (j+1) → ℝ) :
    Local.flip^[k] (Local.flip^[k] z) = z :=
  (show Function.LeftInverse (Local.flip (n:=j)) Local.flip from flip_flip).iterate k z

private theorem reflect_smul {j : ℕ} (k : ℕ) (c : ℝ) (z : Fin (j+1) → ℝ) :
    Local.flip^[k] (c • z) = c • Local.flip^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,flip_smul,Function.iterate_succ_apply']

/-- The twelve unknowns V give the scalar X' followed by the eleven
remaining components of the P exit divided by the signed clock. -/
def Equation (B : Sample.Polar) (ρ : ℝ) (r : Rates) (k : ℕ) (Y₀ : ℝ)
    (A : Left) (D : Right) (V : Y) : Prop :=
  Gph B ρ (A.1,turn^[k] D.1,1-Y₀,V) =
    (r.lam / r.b^2)^k • (D.2 + Local.flip^[k] A.2)

/-- Explicit recovery of the scalar, the free end on the Q side, and
the free end on the P side. The time k is the common stay length. -/
def recover (r : Rates) (t : ℝ) (k : ℕ) (Y₀ : ℝ)
    (A : Left) (D : Right) (V : Y) : Ends :=
  let h := (-r.b)^k
  let z := Local.flip (h • turn^[k] D.1) + (16:ℝ) • e
  let l := cons (h*(1-Y₀)) (tail (h • V))
  (V 0,
   ((t^k)⁻¹ * (r.σ^k * (-6 - h*A.1)),(t^k)⁻¹ • (r.lam^k • Local.flip^[k] l)),
   ((t^k)⁻¹ • (r.σ^k • Local.flip^[k] z),(t^k)⁻¹ • (r.lam^k • (h • V))))

private theorem cancel_a {ρ : ℝ} {r : Rates} (ha : r.a*ρ = r.b) (k : ℕ) (x : ℝ) :
    (-r.a)^k*(ρ^k*x) = (-r.b)^k*x := by
  rw [← mul_assoc,← mul_pow,neg_mul,ha]

private theorem cancel_fast {j : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (k : ℕ)
    (z : Fin (j+1) → ℝ) :
    u⁻¹^k • Local.flip^[k] (t^k • (t^k)⁻¹ • u^k • Local.flip^[k] z) = z := by
  rw [smul_inv_smul₀ (pow_ne_zero _ ht.ne'),reflect_smul,reflect_cancel,inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ hu.ne')]

variable {r : Rates} {ρ : ℝ}

theorem P_endpoint (ha : r.a*ρ = r.b) (ht : 0 < t) (n : ℕ) (Y₀ : ℝ)
    (A : Left) (D : Right) (V : Y) :
    let k := n+1
    let h := (-r.b)^k
    let out := recover r t k Y₀ A D V
    r.P^[k] (Family.Pend ρ t n Y₀ out.2.2 A) =
      ((h*A.1,Local.flip (h • turn^[k] D.1) + (16:ℝ) • e, h*(1-Y₀), h • V),
          r.lam^k • Local.flip^[k] A.2) := by
  dsimp only [recover,Family.Pend]
  rw [P_power]
  dsimp only
  rw [cancel_fast ht r.hσ,cancel_a ha,smul_inv_smul₀ (pow_ne_zero _ ht.ne'),
    inv_pow,inv_smul_smul₀ (pow_ne_zero _ r.hl.ne')]

theorem Q_endpoint (ha : r.a*ρ = r.b) (ht : 0 < t) (n : ℕ) (Y₀ : ℝ)
    (A : Left) (D : Right) (V : Y) :
    let k := n+1
    let h := (-r.b)^k
    let out := recover r t k Y₀ A D V
    r.invQ^[k] (Family.Qend ρ t n out.1 out.2.1 D) =
      ((-6 - h*A.1,h • turn^[k] D.1,h*(V 0),r.lam^k • D.2),
        cons (h*(1-Y₀)) (tail (h • V))) := by
  dsimp only [recover,Family.Qend]
  rw [invQ_power]
  dsimp only
  rw [cancel_fast ht r.hl,cancel_a ha,mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne'),
    inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ r.hσ.ne')]

private theorem scaled_eq (r : Rates) (k : ℕ) :
    ((-r.b)^k)^2*(r.lam/r.b^2)^k = r.lam^k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_sq, ← mul_pow,mul_div_cancel₀ _ (sq_pos_of_pos r.hb).ne']

theorem exact_cell {B : Sample.Polar} (ha : r.a*ρ = r.b) (ht : 0 < t) (n : ℕ) (Y₀ : ℝ)
    (A : Left) (D : Right) (V : Y) (h : Equation B ρ r (n+1) Y₀ A D V) :
    let out := recover r t (n+1) Y₀ A D V
    switch (Gph B ρ) (r.P^[n+1] (Family.Pend ρ t n Y₀ out.2.2 A)) =
      r.invQ^[n+1] (Family.Qend ρ t n out.1 out.2.1 D) := by
  have hG := Gph_smul B ρ ((-r.b)^(n+1))
    (A.1,turn^[n+1] D.1,1-Y₀,V)
  rw [show Gph B ρ (A.1,turn^[n+1] D.1,1-Y₀,V) = _ from h,smul_smul,scaled_eq,smul_add] at hG
  dsimp only
  rw [P_endpoint ha ht n Y₀ A D V,Q_endpoint ha ht n Y₀ A D V]
  simp only [switch,add_sub_cancel_right,Local.flip_flip]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
  exact sub_eq_of_eq_add hG


theorem tail_bound {B : Sample.Polar} {k : ℕ} {Y₀ : ℝ} {A : Left} {D : Right} {V : Y}
    (h : Equation B ρ r k Y₀ A D V) :
    ‖Gph B ρ (A.1,turn^[k] D.1,1-Y₀,V)‖ ≤ (r.lam/r.b^2)^k * (‖D.2‖+‖A.2‖) := by
  have hp : 0 ≤ (r.lam/r.b^2)^k := pow_nonneg (div_nonneg r.hl.le (sq_nonneg _)) _
  have hf : ‖Local.flip^[k] A.2‖ = ‖A.2‖ := by
    clear h hp
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Escape.flip_norm,ih]
  unfold Equation at h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [hf])) hp

/-- The normalized quadratic equation suffices to verify a single row
of the cell table. -/
theorem cell_equation (a : Family d b R s σ l δ K) (ht : 0 < t) (n : ℕ)
    (DL : Right → Right) (DR : Left → Left) (w : ℝ × Left × Right) (V : Y)
    (h : Equation d.B (s^4) a.r (n+1) w.1 (DR w.2.1) (DL w.2.2) V) :
    a.CellEquation n t DL DR w (recover a.r t (n+1) w.1 (DR w.2.1) (DL w.2.2) V) := by
  have ha : a.r.a*s^4 = a.r.b := by
    rw [a.expansion,a.rate,div_mul_cancel₀ _ (pow_ne_zero 4 a.scale.pos.ne')]
  exact exact_cell ha ht n _ _ _ _ h

/-! The fixed-scalar derivative at a contact is invertible. A tangent
to the lifted oval is obtained from the contact graph. Its first
physical derivative equals -(1-ρ)ρ times the digit width. -/
open scoped ContDiff
variable (d : Switch.Data Δ) (i : Fin 3) (j : Fin 4) (z : Direction)

def liftPhysical (ρ : ℝ) (z : Direction) (x : U) : Local.Last :=
  (Local.physical ρ (1,z.val,x)).2.2

def evalFiber (B : Sample.Polar) (ρ : ℝ) (z : Direction) (x : Local.Last) :=
  Gph B ρ (1,z.val,x)

theorem fiber_smooth (B : Sample.Polar) (ρ : ℝ) (z : Direction) :
    ContDiff ℝ ∞ (evalFiber B ρ z) :=
  (Gph_smooth B ρ).comp (show ContDiff ℝ ∞ (fun x : Local.Last => ((1,z.val,x) : Physical)) by fun_prop)

theorem lift_smooth (ρ : ℝ) (z : Direction) : ContDiff ℝ ∞ (liftPhysical ρ z) :=
  ((smooth_physical ρ).comp (show ContDiff ℝ ∞ (fun x : U => ((1,z.val,x) : V)) by fun_prop)).snd.snd


/-- The interval selected in the unscaled oval is fixed before ρ
(the scalar quotient), the clock direction and all strong rates. -/
structure Arc where
  h : ℝ → ℝ
  size : ℝ
  pos : 0 < size
  zero : h 0 = 0
  regular : ∀ u ∈ Icc (-size) size, DifferentiableAt ℝ h u
  graph : ∀ u ∈ Icc (-size) size, ∀ᶠ v in 𝓝 u, (v,h v) ∈ Oval.component d.τ (i,j)

theorem arc_exists : Nonempty (Arc d i j) := by
  obtain ⟨h,h0,hd,hg,_⟩ := (d.geom.ovals (i,j)).contact.2
  have he : ∀ᶠ u in 𝓝 (0:ℝ), (u,h u) ∈ Oval.component d.τ (i,j) := by
    have ht : Tendsto (fun u => (u,h u)) (𝓝 0) (𝓝 ((0:ℝ),0)) := by
      simpa only [ContinuousAt,id_eq,h0] using (continuousAt_id.prodMk hd.continuousAt :
        ContinuousAt (fun u => (u,h u)) (0:ℝ))
    filter_upwards [ht.eventually hg] with u hu
    exact hu.mpr rfl
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), ContDiffAt ℝ 1 h u :=
    (hd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  obtain ⟨r,hp,hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h₁.and (eventually_eventually_nhds.mpr he))
  have hb {u : ℝ} (hu : u ∈ Icc (-r) r) : u ∈ Metric.closedBall (0:ℝ) r := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
    exact hu
  exact ⟨⟨h,r,hp,h0,fun _ hu => (hr (hb hu)).1.differentiableAt one_ne_zero,
    fun _ hu => (hr (hb hu)).2⟩⟩

variable (a : Arc d i j)
abbrev coord := ↥(Icc (-a.size) a.size)
abbrev Index := Direction × coord d i j a

def pointOnArc (x : Index d i j a) := (x.2.val, a.h x.2.val)
def onArc (x : Index d i j a) (ρ : ℝ) :=
  liftPhysical ρ x.1 (Sample.path d.τ d.ρ i j x.1 (pointOnArc d i j a x))

theorem belongs (x : Index d i j a) : pointOnArc d i j a x ∈ Oval.component d.τ (i,j) :=
  (a.graph _ x.2.property).self_of_nhds

theorem arc_rank (x : Index d i j a) :
    Function.Surjective ((d.B (1,x.1.val,Sample.path d.τ d.ρ i j x.1 (pointOnArc d i j a x))).comp
      uAxis) := by
  let w : Concrete.U := WithLp.toLp 2 (Sample.path d.τ d.ρ i j x.1 (pointOnArc d i j a x))
  let L := (LinearMap.toContinuousLinearMap uAxis).comp Sample.forgetNorm
  let f : Concrete.U → V := fun u => (1,x.1.val,u.ofLp)
  have ha : HasFDerivAt f L w := by
    have he : f = fun u => ((1,x.1.val,0) : V) + L u := by
      funext u
      change (1,x.1.val,u.ofLp) = ((1,x.1.val,0) : V) + (0,0,u.ofLp)
      simp
    rw [he]
    exact L.hasFDerivAt.const_add _
  have hd := d.e.toContinuousLinearMap.hasFDerivAt.comp w ((d.system.derivative d.symm (f w)).comp w ha)
  have hz : Sample.inCoordinates d.B d.e (1,WithLp.toLp 2 x.1.val,w) = 0 :=
    (Sample.coord_zero d.B d.e 1 x.1.val _).mpr
      (Sample.on_ovals d.geom i j x.1 _ (belongs d i j a x))
  intro v
  obtain ⟨u,hu⟩ := d.geom.rank _ (Sample.unit x.1) w hz (d.e v)
  refine ⟨u.ofLp,d.e.injective ?_⟩
  change fderiv ℝ (d.e.toContinuousLinearMap ∘ d.system.G ∘ f) w u = d.e v at hu
  rw [hd.fderiv] at hu
  exact hu

variable (Z : Index d i j a)

theorem fiber_rank (hr : ρ ≤ 1/2) :
    Function.Surjective (fderiv ℝ (evalFiber d.B ρ Z.1) (onArc d i j a Z ρ)) := by
  let x := Sample.path d.τ d.ρ i j Z.1 (pointOnArc d i j a Z)
  let f : U → V := fun u => (1,Z.1.val,u)
  let F := liftPhysical ρ Z.1
  let G := evalFiber d.B ρ Z.1
  have hf : HasFDerivAt f (LinearMap.toContinuousLinearMap uAxis) x := by
    have he : f = fun u => ((1,Z.1.val,0) : V) + LinearMap.toContinuousLinearMap uAxis u := by
      funext u
      change (1,Z.1.val,u) = ((1,Z.1.val,0) : V) + (0,0,u)
      simp
    rw [he]
    exact (LinearMap.toContinuousLinearMap uAxis).hasFDerivAt.const_add _
  have hgf : G ∘ F = d.system.G ∘ f := by
    funext u
    change Gph d.B ρ (Local.physical ρ (f u)) = _
    rw [Gph,inverse_physical hr _]
    rfl
  have hi := ((fiber_smooth d.B ρ Z.1).differentiable (by simp) (F x)).hasFDerivAt.comp x
    ((lift_smooth ρ Z.1).differentiable (by simp) x).hasFDerivAt
  rw [hgf] at hi
  have he := hi.unique ((d.system.derivative d.symm (f x)).comp x hf)
  intro y
  obtain ⟨w,hw⟩ := arc_rank d i j a Z y
  refine ⟨fderiv ℝ F x w,?_⟩
  exact (congrArg (fun M : U →L[ℝ] Y => M w) he).trans hw

theorem fiber_tangent (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    ∃ v : Local.Last, v.1 ≠ 0 ∧ fderiv ℝ (evalFiber d.B ρ Z.1) (onArc d i j a Z ρ) v = 0 := by
  let g : ℝ → Oval.Plane := fun u => (u,a.h u)
  let t := Z.2.val
  have hgd : DifferentiableAt ℝ g t := differentiableAt_id.prodMk (a.regular t Z.2.property)
  have hm : ∀ᶠ u in 𝓝 t, g u ∈ Oval.component d.τ (i,j) := a.graph t Z.2.property
  let f := liftPhysical ρ Z.1 ∘ Sample.path d.τ d.ρ i j Z.1 ∘ g
  let v := deriv f t
  have hf : HasDerivAt f v t :=
    (((lift_smooth ρ Z.1).differentiable (by simp)).differentiableAt.comp t
      ((Sample.smooth_path d.τ d.ρ i j Z.1).differentiableAt.comp t hgd)).hasDerivAt
  have hc : f t = onArc d i j a Z ρ := rfl
  refine ⟨v,?_,?_⟩
  · have hy : HasDerivAt (fun u => 1-(f u).1)
        ((1-ρ)*(ρ*DigitsReal.width i.castSucc)) t := by
      have hh := ((((hasDerivAt_id' t).const_add (DigitsReal.digit j)).const_mul
        (DigitsReal.width i.castSucc)).const_mul ρ).const_add (DigitsReal.digit i.castSucc)
      have ht := hh.const_mul (1-ρ)
      simp only [mul_one] at ht
      apply ht.congr_of_eventuallyEq
      filter_upwards [hm] with u hu
      exact (physical_oval hr d.geom i j Z.1 _ hu).2.1
    have hv : HasDerivAt (fun t => (f t).1) v.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt _ hf
    have he := hy.unique (hv.const_sub 1)
    have hw := (Tuning.width_bounds i.castSucc).1
    intro hzero
    rw [hzero,neg_zero] at he
    exact (mul_pos (by linarith : 0 < 1-ρ) (mul_pos hp (by linarith : 0 < DigitsReal.width i.castSucc))).ne' he
  · rw [← hc]
    have hv : HasDerivAt (fun _ : ℝ => (0:Y))
        (fderiv ℝ (evalFiber d.B ρ Z.1) (f t) v) t := by
      apply (((fiber_smooth d.B ρ Z.1).differentiable (by simp) (f t)).hasFDerivAt.comp_hasDerivAt
        t hf).congr_of_eventuallyEq
      filter_upwards [hm] with u hu
      exact (physical_oval hr d.geom i j Z.1 _ hu).1.symm
    exact hv.unique (hasDerivAt_const t (0:Y))

theorem fixed_rank (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    Function.Surjective (fderiv ℝ (evalFiber d.B ρ Z.1) (onArc d i j a Z ρ) ∘L
      ContinuousLinearMap.inr ℝ ℝ Y) := by
  let D := fderiv ℝ (evalFiber d.B ρ Z.1) (onArc d i j a Z ρ)
  obtain ⟨v,hv,hz⟩ := fiber_tangent d i j a Z hp hr
  intro y
  obtain ⟨u,hu⟩ := fiber_rank d i j a Z hr y
  let w := u - (u.1/v.1) • v
  have h₁ : w.1 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
  have he : (0,w.2) = w := Prod.ext h₁.symm rfl
  refine ⟨w.2,?_⟩
  change D (0,w.2) = y
  rw [he]
  change fderiv ℝ _ _ (u - (u.1/v.1) • v) = _
  rw [map_sub,map_smul,hu,hz,smul_zero,sub_zero]


/-- A smooth branch for the actual physical polynomial, with all the
clock, scalar and forcing coordinates varied jointly. The last slot of
w stores the normalized forcing from the strong tails. -/
def inputs (ρ : ℝ) : Physical := (1,Z.1.val,(onArc d i j a Z ρ).1,0)

def residual (B : Sample.Polar) (ρ : ℝ) (p : Physical × Y) : Y :=
  Gph B ρ (p.1.1,p.1.2.1,p.1.2.2.1,p.2) - p.1.2.2.2

theorem contact_solve (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    ∃ f : Physical → Y,
      f (inputs d i j a Z ρ) = (onArc d i j a Z ρ).2 ∧
      ContDiffAt ℝ ∞ f (inputs d i j a Z ρ) ∧
      (∀ᶠ w in 𝓝 (inputs d i j a Z ρ),
        Gph d.B ρ (w.1,w.2.1,w.2.2.1,f w) = w.2.2.2) ∧
      (∀ᶠ p in 𝓝 (inputs d i j a Z ρ,(onArc d i j a Z ρ).2),
        Gph d.B ρ (p.1.1,p.1.2.1,p.1.2.2.1,p.2) = p.1.2.2.2 ↔ f p.1 = p.2) := by
  let w := inputs d i j a Z ρ
  let x := onArc d i j a Z ρ
  let F := residual d.B ρ
  have hF : ContDiffAt ℝ ∞ F (w,x.2) := by
    unfold F residual
    exact ((Gph_smooth d.B ρ).contDiffAt.comp _ (by fun_prop)).sub (by fun_prop)
  have h0 : F (w,x.2) = 0 := by
    apply sub_eq_zero.mpr
    exact (physical_oval hr d.geom i j Z.1 _ (belongs d i j a Z)).1
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := fderiv ℝ F (w,x.2) ∘L ContinuousLinearMap.inr ℝ Physical Y
  have he : L = fderiv ℝ (evalFiber d.B ρ Z.1) x ∘L ContinuousLinearMap.inr ℝ ℝ Y := by
    have heq : (fun W => F (w,W)) = (fun W => evalFiber d.B ρ Z.1 (x.1,W)) := by
      funext W
      exact sub_zero _
    have hh : HasFDerivAt (fun W => F (w,W)) L x.2 :=
      (hF.differentiableAt hn).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right w x.2)
    rw [heq] at hh
    exact hh.unique (((fiber_smooth d.B ρ Z.1).differentiable hn x).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right x.1 x.2))
  have hsur : Function.Surjective L := by rw [he]; exact fixed_rank d i j a Z hp hr
  have hinj : Function.Injective L.toLinearMap := LinearMap.injective_iff_surjective.mpr hsur
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,rfl⟩
  let f := hF.implicitFunction hn hinv
  refine ⟨f,hF.implicitFunction_apply_self hn hinv,hF.contDiffAt_implicitFunction hn hinv,?_,?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction hn hinv] with q hq
    rw [h0] at hq
    exact sub_eq_zero.mp hq
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction hn hinv] with q hq
    rw [h0] at hq
    exact sub_eq_zero.symm.trans hq



theorem path_continuous : Continuous (fun Z : Index d i j a =>
    Sample.path d.τ d.ρ i j Z.1 (pointOnArc d i j a Z)) := by
  have hh : Continuous (fun Z : Index d i j a => a.h Z.2.val) := by
    have ht : ContinuousOn a.h (Icc (-a.size) a.size) :=
      fun u hu => (a.regular u hu).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp ht).comp continuous_snd
  have hh₀ : Continuous (fun Z : Index d i j a => Z.1.val 0) :=
    (continuous_apply 0).comp (continuous_subtypeVal.comp continuous_fst)
  have hh₁ : Continuous (fun Z : Index d i j a => Z.1.val 1) :=
    (continuous_apply 1).comp (continuous_subtypeVal.comp continuous_fst)
  have hu : Continuous (fun Z : Index d i j a => Z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact (fig.regular d.τ d.ρ (i,j)).continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk (hu.prodMk hh))

theorem arc_continuous (ρ : ℝ) : Continuous (fun Z => onArc d i j a Z ρ) := by
  let g : Index d i j a → V := fun Z =>
    (1,Z.1.val,Sample.path d.τ d.ρ i j Z.1 (pointOnArc d i j a Z))
  have hg : Continuous g := continuous_const.prodMk
    ((continuous_subtypeVal.comp continuous_fst).prodMk (path_continuous d i j a))
  exact ((smooth_physical ρ).continuous.comp hg).snd.snd

theorem inputs_continuous (ρ : ℝ) : Continuous (fun Z => inputs d i j a Z ρ) :=
  continuous_const.prodMk ((continuous_subtypeVal.comp continuous_fst).prodMk
    ((arc_continuous d i j a ρ).fst.prodMk continuous_const))

/-- A single positive size works for all clock directions at this fixed
positive ρ. The branch controls the exact right hand side as well as
the clocks. The radius may shrink as ρ tends to zero. -/
theorem uniform_solve (hp : 0 < ρ) (hr : ρ ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Index d i j a, ∃ f : Physical → Y,
    ∀ w : Physical, dist w (inputs d i j a z ρ) ≤ δ →
      ContDiffAt ℝ 2 f w ∧
      dist (f w) (onArc d i j a z ρ).2 < ε ∧
      Gph d.B ρ (w.1,w.2.1,w.2.2.1,f w) = w.2.2.2 ∧
      ∀ v : Y, dist v (onArc d i j a z ρ).2 ≤ δ →
        (Gph d.B ρ (w.1,w.2.1,w.2.2.1,v) = w.2.2.2 ↔ f w = v) := by
  let u := fun z => inputs d i j a z ρ
  let v := fun z => (onArc d i j a z ρ).2
  have hu : Continuous u := inputs_continuous d i j a ρ
  have hv : Continuous v := (arc_continuous d i j a ρ).snd
  let P : ℝ → Index d i j a → Prop := fun δ z => ∃ f : Physical → Y,
    ∀ w : Physical, dist w (u z) ≤ δ →
      ContDiffAt ℝ 2 f w ∧ dist (f w) (v z) < ε ∧
      Gph d.B ρ (w.1,w.2.1,w.2.2.1,f w) = w.2.2.2 ∧
      ∀ V : Y, dist V (v z) ≤ δ →
        (Gph d.B ρ (w.1,w.2.1,w.2.2.1,V) = w.2.2.2 ↔ f w = V)
  have hc : IsCompact (univ : Set (Index d i j a)) := by
    have hd : IsCompact (univ : Set Direction) := by
      rw [← Set.range_eq_univ.mpr System.angles_surjective]
      exact isCompact_range System.angles_continuous
    simpa only [univ_prod_univ] using hd.prod (isCompact_univ (X := coord d i j a))
  have hall : ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ (univ : Set (Index d i j a)), P δ z := by
    apply hc.eventually_forall_of_forall_eventually
    intro z _
    obtain ⟨f,hf,hs,he,hj⟩ := contact_solve d i j a z hp hr
    have hf' : f (u z) = v z := hf
    have hdist : ∀ᶠ w in 𝓝 (u z), dist (f w) (v z) < ε/2 := by
      have hs' : ContinuousAt f (u z) := hs.continuousAt
      exact (hs'.dist continuousAt_const).eventually
        (gt_mem_nhds (by rw [hf',dist_self];exact half_pos hε))
    have hder : ∀ᶠ w in 𝓝 (u z), ContDiffAt ℝ 2 f w :=
      (hs.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
    obtain ⟨r,hr',h⟩ := Metric.eventually_nhds_iff.mp ((hder.and hdist).and he)
    obtain ⟨r',hr'',h'⟩ := Metric.eventually_nhds_iff.mp hj
    have ha : ∀ᶠ p : ℝ × Index d i j a in 𝓝 (0,z),
        p.1 + dist (u p.2) (u z) < min r r' :=
      (continuous_fst.add ((hu.comp continuous_snd).dist continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simp [hr',hr'']))
    have hb : ∀ᶠ p : ℝ × Index d i j a in 𝓝 (0,z),
        p.1 + dist (v p.2) (v z) < r' ∧ dist (v z) (v p.2) < ε/2 := by
      apply Eventually.and
      · exact (continuous_fst.add ((hv.comp continuous_snd).dist continuous_const)).continuousAt.eventually
          (gt_mem_nhds (by simp [hr'']))
      · exact (continuous_const.dist (hv.comp continuous_snd)).continuousAt.eventually
          (gt_mem_nhds (by simp [hε]))
    filter_upwards [ha,hb] with p ht ht'
    refine ⟨f,fun w hw => ?_⟩
    have hd := (dist_triangle w (u p.2) (u z)).trans_lt
      ((add_le_add_left hw _).trans_lt ht)
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h (lt_min_iff.mp hd).1
    refine ⟨h₁,?_,h₃,?_⟩
    · exact (dist_triangle _ (v z) _).trans_lt (by linarith [ht'.2])
    intro V hV
    have hv' := (dist_triangle V (v p.2) (v z)).trans_lt
      ((add_le_add_left hV _).trans_lt ht'.1)
    exact h' (show dist (w,V) (u z,v z) < r' from max_lt (lt_min_iff.mp hd).2 hv')
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hall
  have hm : dist (δ/2) 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨δ/2,half_pos hδ,fun z => h hm z (mem_univ z)⟩



theorem arc_readings (hr : ρ ≤ 1/2) :
    1-(onArc d i j a Z ρ).1 = (1-ρ)*(DigitsReal.digit i.castSucc +
      ρ*(DigitsReal.width i.castSucc*(DigitsReal.digit j + Z.2.val))) ∧
    (onArc d i j a Z ρ).2 0 = (1-ρ)*(DigitsReal.digit i.succ +
      ρ*(DigitsReal.width i.succ*(DigitsReal.digit j + Z.2.val) + a.h Z.2.val)) :=
  (physical_oval hr d.geom i j Z.1 _ (belongs d i j a Z)).2

theorem input_injective (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    Function.Injective (fun z => inputs d i j a z ρ) := by
  intro x y h
  have he : (onArc d i j a x ρ).1 = (onArc d i j a y ρ).1 :=
    by have he' := congrArg (fun p : Physical => p.2.2.1) h; exact he'
  have ht := congrArg (fun u : ℝ => 1-u) he
  change 1-(onArc d i j a x ρ).1 = 1-(onArc d i j a y ρ).1 at ht
  rw [(arc_readings d i j a x hr).1,(arc_readings d i j a y hr).1] at ht
  have hw : 0 < DigitsReal.width i.castSucc := by linarith [(Tuning.width_bounds i.castSucc).1]
  have h₁ := add_left_cancel (mul_left_cancel₀ (show 1-ρ ≠ 0 by linarith) ht)
  have h₂ := add_left_cancel (mul_left_cancel₀ hw.ne' (mul_left_cancel₀ hp.ne' h₁))
  exact Prod.ext (Subtype.ext (congrArg (fun p : Physical => p.2.1) h)) (Subtype.ext h₂)

theorem compact_index : IsCompact (univ : Set (Index d i j a)) := by
  have hd : IsCompact (univ : Set Direction) := by
    rw [← Set.range_eq_univ.mpr System.angles_surjective]
    exact isCompact_range System.angles_continuous
  simpa only [univ_prod_univ] using hd.prod (isCompact_univ (X := coord d i j a))

private theorem separation {X U W : Type} [TopologicalSpace X]
    [MetricSpace U] [MetricSpace W] (hc : IsCompact (univ : Set X))
    {u : X → U} {v : X → W} (hu : Continuous u) (hi : Function.Injective u)
    (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (u x) (u y) ≤ 2*r → dist (v x) (v y) < ε := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ ((univ : Set X) ×ˢ univ),
      dist (u p.1) (u p.2) ≤ 2*r → dist (v p.1) (v p.2) < ε := by
    apply (hc.prod hc).eventually_forall_of_forall_eventually
    intro p _
    by_cases hp : p.1 = p.2
    · have he : ∀ᶠ z : ℝ × X × X in 𝓝 (0,p), dist (v z.2.1) (v z.2.2) < ε :=
        ((hv.comp (continuous_fst.comp continuous_snd)).dist
          (hv.comp (continuous_snd.comp continuous_snd))).continuousAt.eventually
          (gt_mem_nhds (by simp [hp,hε]))
      exact he.mono fun _ hz _ => hz
    · have he : ∀ᶠ z : ℝ × X × X in 𝓝 (0,p), 2*z.1 < dist (u z.2.1) (u z.2.2) :=
        (continuous_const.mul continuous_fst).continuousAt.eventually_lt
          (((hu.comp (continuous_fst.comp continuous_snd)).dist
            (hu.comp (continuous_snd.comp continuous_snd))).continuousAt)
          (by simpa using dist_pos.mpr (hi.ne hp))
      exact he.mono fun _ hz hle => (hz.not_ge hle).elim
  obtain ⟨r,hr,h₁⟩ := Metric.eventually_nhds_iff.mp h
  have hm : dist (r/2) 0 < r := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨r/2,half_pos hr,fun x y => h₁ hm (x,y) ⟨mem_univ _,mem_univ _⟩⟩

/-- Uniqueness on the larger balls makes all overlapping implicit branches
agree. Thus one function suffices on the whole compact family of arcs. -/
theorem single_solve (hp : 0 < ρ) (hr : ρ ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ f : Physical → Y, ∀ z : Index d i j a,
      f (inputs d i j a z ρ) = (onArc d i j a z ρ).2 ∧
      ∀ w : Physical, dist w (inputs d i j a z ρ) ≤ η →
        ContDiffAt ℝ 2 f w ∧ dist (f w) (onArc d i j a z ρ).2 < ε ∧
        Gph d.B ρ (w.1,w.2.1,w.2.2.1,f w) = w.2.2.2 := by
  classical
  let u := fun z => inputs d i j a z ρ
  let v := fun z => (onArc d i j a z ρ).2
  obtain ⟨δ,hδ,hunique⟩ := uniform_solve d i j a hp hr (by norm_num : (0:ℝ) < 1)
  obtain ⟨r,hr',hs⟩ := separation (compact_index d i j a)
    (inputs_continuous d i j a ρ) (input_injective d i j a hp hr)
    (arc_continuous d i j a ρ).snd (half_pos hδ)
  obtain ⟨t,ht,hlocal⟩ := uniform_solve d i j a hp hr (lt_min hε (half_pos hδ))
  choose g hg using hlocal
  let τ := min r (min t δ)
  have hτ : 0 < τ := lt_min hr' (lt_min ht hδ)
  let f : Physical → Y := fun w =>
    if hz : ∃ z, dist w (u z) < τ then g hz.choose w else 0
  have heq (z : Index d i j a) (w : Physical) (hw : dist w (u z) < τ) : f w = g z w := by
    have hx : ∃ x, dist w (u x) < τ := ⟨z,hw⟩
    let x := hx.choose
    have hx' : dist w (u x) < τ := hx.choose_spec
    have h₁ := lt_min_iff.mp hw
    have h₂ := lt_min_iff.mp hx'
    have hv : dist (v x) (v z) < δ/2 := hs x z (by
      refine (dist_triangle _ w _).trans ?_
      rw [dist_comm _ w]
      change dist w (u x) + dist w (u z) ≤ 2*r
      linarith [h₁.1,h₂.1])
    obtain ⟨G,hG⟩ := hunique z
    have hu := (hG w (lt_min_iff.mp h₁.2).2.le).2.2.2
    have hzx := hg x w (lt_min_iff.mp h₂.2).1.le
    have hzz := hg z w (lt_min_iff.mp h₁.2).1.le
    have hdist : dist (g x w) (v z) ≤ δ := by
      refine (dist_triangle _ (v x) _).trans ?_
      have hd : dist (g x w) (v x) < δ/2 := (lt_min_iff.mp hzx.2.1).2
      linarith
    have hdist' : dist (g z w) (v z) ≤ δ := ((lt_min_iff.mp hzz.2.1).2.trans (half_lt_self hδ)).le
    dsimp only [f]
    rw [dite_eq_left hx]
    exact ((hu _ hdist).mp hzx.2.2.1).symm.trans ((hu _ hdist').mp hzz.2.2.1)
  refine ⟨τ/2,half_pos hτ,f,fun z => ⟨?_,?_⟩⟩
  · have hz : dist (u z) (u z) ≤ t := by simp [ht.le]
    rw [heq z _ (by change dist (u z) (u z) < τ; simp [hτ])]
    exact ((hg z _ hz).2.2.2 _ (by simp [ht.le])).mp
      (physical_oval hr d.geom i j z.1 _ (belongs d i j a z)).1
  · intro w hw
    have ht' : dist w (u z) < τ := hw.trans_lt (half_lt_self hτ)
    have hnear : f =ᶠ[𝓝 w] g z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball (u z) τ from ht')]
        with q hq using heq z q hq
    obtain ⟨hd,hc,hg',_⟩ := hg z w (lt_min_iff.mp (lt_min_iff.mp ht').2).1.le
    refine ⟨hd.congr_of_eventuallyEq hnear,?_⟩
    rw [hnear.self_of_nhds]
    exact ⟨(lt_min_iff.mp hc).1,hg'⟩

def atDepth (k : ℕ) : Direction := System.angles (k • (phase : Rotation.Direction))

private theorem rotate_bound (k : ℕ) (x : Clock) {η : ℝ} (hη : 0 ≤ η)
    (h : ‖x-e‖ ≤ η/2) : ‖turn^[k] x - (atDepth k).val‖ ≤ η := by
  have step (u v : Clock) :
      (turn u 0 - turn v 0)^2 + (turn u 1 - turn v 1)^2 =
      (u 0 - v 0)^2 + (u 1 - v 1)^2 := by
    simp [turn,rotInv]
    ring
  have hp : (turn^[k] x 0 - turn^[k] e 0)^2 + (turn^[k] x 1 - turn^[k] e 1)^2 =
      (x 0 - e 0)^2 + (x 1 - e 1)^2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' _ _ x,Function.iterate_succ_apply' _ _ e,step,ih]
  have h₀ : |x 0 - e 0| ≤ η/2 := (norm_le_pi_norm (x-e) 0).trans h
  have h₁ : |x 1 - e 1| ≤ η/2 := (norm_le_pi_norm (x-e) 1).trans h
  have hsum : (turn^[k] x 0 - turn^[k] e 0)^2 + (turn^[k] x 1 - turn^[k] e 1)^2 ≤ η^2 := by
    rw [hp]
    nlinarith [sq_le_sq.mpr (h₀.trans (le_abs_self _)),
      sq_le_sq.mpr (h₁.trans (le_abs_self _))]
  have he : (atDepth k).val = turn^[k] e := angle_power k
  rw [he]
  apply (pi_norm_le_iff_of_nonneg hη).mpr
  intro i
  change |turn^[k] x i - turn^[k] e i| ≤ η
  rw [← abs_of_nonneg hη,← sq_le_sq]
  fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (turn^[k] x 0 - turn^[k] e 0),
    sq_nonneg (turn^[k] x 1 - turn^[k] e 1)]

private theorem reflect_norm (k : ℕ) (u : Y) : ‖Local.flip^[k] u‖ = ‖u‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Escape.flip_norm,ih]

abbrev Arguments := ℝ × Left × Right

def parameters (r : Rates) (k : ℕ) (w : Arguments) : Physical :=
  (w.2.1.1,turn^[k] w.2.2.1,1-w.1,
    (r.lam/r.b^2)^k • (w.2.2.2 + Local.flip^[k] w.2.1.2))

theorem parameters_close (u : coord d i j a) (hf : r.lam ≤ r.b^2) (k : ℕ) (w : Arguments) (η : ℝ) (hη : 0 ≤ η)
    (hs : |1-w.1-(onArc d i j a (atDepth k,u) ρ).1| ≤ η)
    (ha : ‖w.2.1-((1,0) : Left)‖ ≤ η/2)
    (hb : ‖w.2.2-((e,0) : Right)‖ ≤ η/2) :
    dist (parameters r k w) (inputs d i j a (atDepth k,u) ρ) ≤ η := by
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff] at ha hb
  rw [dist_eq_norm]
  simp only [parameters,inputs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff]
  refine ⟨by linarith [ha.1],rotate_bound k _ hη hb.1,hs,?_⟩
  have hq := div_le_one_of_le₀ hf (sq_nonneg _)
  have hn := div_nonneg r.hl.le (sq_nonneg r.b)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hn _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hn hq)).trans
    ((norm_add_le _ _).trans ?_)
  rw [reflect_norm]
  linarith [ha.2,hb.2]


/-- A bound on the values and two total derivatives in normalized
variables. The bound is chosen after ρ but before all strong rates. -/
def JetBound (C : ℝ) (f : Physical → Y) (q : Physical) : Prop :=
  ‖f q‖ ≤ C ∧ ‖fderiv ℝ f q‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ C

theorem jet_bound {η : ℝ} (f : Physical → Y)
    (hf : ∀ z : Index d i j a, ∀ q : Physical, dist q (inputs d i j a z ρ) ≤ η →
      ContDiffAt ℝ 2 f q) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Index d i j a, ∀ q : Physical,
      dist q (inputs d i j a z ρ) ≤ η → JetBound C f q := by
  let u := fun z => inputs d i j a z ρ
  let add : Index d i j a × Physical → Physical := fun p => p.2 + u p.1
  let S := add '' (univ ×ˢ Metric.closedBall 0 η)
  have hc : IsCompact S :=
    ((compact_index d i j a).prod (isCompact_closedBall (0 : Physical) η)).image
      (continuous_snd.add ((inputs_continuous d i j a ρ).comp continuous_fst))
  have hd (q : Physical) (hq : q ∈ S) : ContDiffAt ℝ 2 f q := by
    obtain ⟨⟨z,v⟩,⟨_,hv⟩,rfl⟩ := hq
    apply hf z
    change dist (v + u z) (u z) ≤ η
    rw [dist_eq_norm,add_sub_cancel_right]
    exact (dist_zero_right v) ▸ (show dist v 0 ≤ η from hv)
  have h₁ : ContinuousOn f S := fun q hq =>
    (hd q hq).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ f) S := fun q hq =>
    ((hd q hq).continuousAt_fderiv (by decide)).continuousWithinAt
  have h₃ : ContinuousOn (fderiv ℝ (fderiv ℝ f)) S := fun q hq =>
    (((hd q hq).fderiv_right (m := 1) (by decide)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h₁
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn h₂
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) h₃
  refine ⟨max 1 (max A (max B D)),lt_max_of_lt_left (by norm_num),fun z q hq => ?_⟩
  have hm : q ∈ S := by
    refine ⟨(z,q-u z),⟨mem_univ _,?_⟩,sub_add_cancel _ _⟩
    change dist (q-u z) 0 ≤ η
    rw [dist_zero_right,← dist_eq_norm]
    exact hq
  unfold JetBound
  exact ⟨le_max_of_le_right (le_max_of_le_left (hA q hm)),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hB q hm))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hD q hm)))⟩

def incoming (u : ℝ) (ρ : ℝ) :=
  (1-ρ)*(DigitsReal.digit i.castSucc + ρ*(DigitsReal.width i.castSucc*(DigitsReal.digit j + u)))

def outgoing (u : ℝ) (ρ : ℝ) :=
  (1-ρ)*(DigitsReal.digit i.succ + ρ*(DigitsReal.width i.succ*(DigitsReal.digit j + u) + a.h u))

/-- One branch and one derivative bound for the normalized equations.
The two mark data are allowed to vary independently. -/
theorem normalized_solve (hp : 0 < ρ) (hr : ρ ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ f : Physical → Y,
      (∀ z : Direction, ∀ u : coord d i j a,
        f (1,z.val,1-incoming i j u.val ρ,0) 0 = outgoing d i j a u.val ρ) ∧
      ∀ r : Rates, r.lam ≤ r.b^2 → ∀ k : ℕ, ∀ u : coord d i j a, ∀ w : Arguments,
        |w.1-incoming i j u.val ρ| ≤ η →
        ‖w.2.1-((1,0) : Left)‖ ≤ η/2 → ‖w.2.2-((e,0) : Right)‖ ≤ η/2 →
        let q := parameters r k w
        let V := f q
        ContDiffAt ℝ 2 f q ∧ JetBound C f q ∧
        dist V (onArc d i j a (atDepth k,u) ρ).2 < ε ∧
        |V 0-outgoing d i j a u.val ρ| < ε ∧ Equation d.B ρ r k w.1 w.2.1 w.2.2 V := by
  obtain ⟨η,hη,f,hf⟩ := single_solve d i j a hp hr hε
  obtain ⟨C,hC,hb⟩ := jet_bound d i j a (ρ := ρ) (η := η) f
    (fun z q hq => ((hf z).2 q hq).1)
  refine ⟨η,C,hη,hC,f,?_,?_⟩
  · intro z u
    have h : 1-incoming i j u.val ρ = (onArc d i j a (z,u) ρ).1 := by
      rw [show incoming i j u.val ρ = _ from (arc_readings d i j a (z,u) hr).1.symm]
      exact sub_sub_cancel _ _
    rw [h]
    change f (inputs d i j a (z,u) ρ) 0 = _
    rw [(hf (z,u)).1]
    exact (arc_readings d i j a (z,u) hr).2
  · intro r hr' k u w hs ha hv
    have hu : 1-(onArc d i j a (atDepth k,u) ρ).1 = incoming i j u.val ρ :=
      (arc_readings d i j a (atDepth k,u) hr).1
    have hd := parameters_close d i j a (ρ := ρ) u hr' k w η hη.le
      (by rw [show 1-w.1-(onArc d i j a (atDepth k,u) ρ).1 =
        -(w.1-incoming i j u.val ρ) by linarith,abs_neg]; exact hs) ha hv
    obtain ⟨hc,hv',he⟩ := (hf (atDepth k,u)).2 _ hd
    refine ⟨hc,hb _ _ hd,hv',?_,he⟩
    rw [dist_eq_norm] at hv'
    have ho : outgoing d i j a u.val ρ = (onArc d i j a (atDepth k,u) ρ).2 0 :=
      (arc_readings d i j a (atDepth k,u) hr).2.symm
    rw [ho]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      lt_of_le_of_lt (norm_le_pi_norm
        (f (parameters r k w) - (onArc d i j a (atDepth k,u) ρ).2) 0) hv'

/-- Solve the actual normalized nominal cell for every length, on a
neighborhood of every point of the specified compact arc. For fixed ρ
both the neighborhood size and the allowed entrance errors are independent
of the length, direction and point on the arc. One and the same function
works for all these parameters. -/
theorem solve_all_depths (m : Family d b R s σ l δ K)
    (ht : 0 < t) (hf : m.r.lam ≤ m.r.b^2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ f : Physical → Y, ∀ n : ℕ, ∀ u : coord d i j a, ∀ w : Arguments,
      |1-w.1-(onArc d i j a (atDepth (n+1),u) (s^4)).1| ≤ η →
      ‖w.2.1-((1,0) : Left)‖ ≤ η/2 → ‖w.2.2-((e,0) : Right)‖ ≤ η/2 →
      let q := parameters m.r (n+1) w
      let V := f q
      ContDiffAt ℝ 2 f q ∧
      dist V (onArc d i j a (atDepth (n+1),u) (s^4)).2 < ε ∧
      Equation d.B (s^4) m.r (n+1) w.1 w.2.1 w.2.2 V ∧
      m.CellEquation n t id id w (recover m.r t (n+1) w.1 w.2.1 w.2.2 V) := by
  obtain ⟨η,hη,f,hsol⟩ := single_solve d i j a (pow_pos m.scale.pos 4)
    (by linarith [m.scale.shift]) hε
  refine ⟨η,hη,f,fun n u w hs ha hb => ?_⟩
  have he := (hsol (atDepth (n+1),u)).2
  obtain ⟨hd,hclose,hzero⟩ := he _ (parameters_close d i j a u hf (n+1) w η hη.le hs ha hb)
  exact ⟨hd,hclose,hzero,cell_equation m ht n id id w _ hzero⟩


namespace Cell

abbrev Control := Clock × ℝ × ℝ × ℝ
abbrev Error := Left × Right × ℝ × ℝ × ℝ
abbrev Data := (Error × Control) × Arguments

def rotate (z w : Clock) : Clock :=
  ![z 0 * w 0 - z 1 * w 1,z 1 * w 0 + z 0 * w 1]

def reflect {n : ℕ} (c : ℝ) (v : Fin (n+1) → ℝ) := cons (c*v 0) (tail v)

theorem rotate_power (k : ℕ) (w : Clock) :
    rotate (atDepth k).val w = turn^[k] w := by
  rw [show (atDepth k).val = turn^[k] e from angle_power k]
  induction k with
  | zero =>
    funext i
    fin_cases i <;> simp [rotate,e]
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ _ w,Function.iterate_succ_apply' _ _ e,← ih]
    funext i
    fin_cases i <;> simp [turn,rotInv,rotate] <;> ring

theorem reflect_power {n : ℕ} (k : ℕ) (v : Fin (n+1) → ℝ) :
    reflect ((-1)^k) v = Local.flip^[k] v := by
  induction k with
  | zero => simp [reflect]
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih]
    simp [Local.flip,reflect,pow_succ']

def left (b : Error) (x : Left) := ((1,0) : Left) + b.1 + b.2.2.1 • x
def right (b : Error) (x : Right) := ((e,0) : Right) + b.2.1 + b.2.2.1 • x

def args (b : Error) (c : Control) (w : Arguments) : Physical :=
  let A := left b w.2.1
  let D := right b w.2.2
  (A.1,rotate c.1 D.1,1-w.1,c.2.2.2 • (D.2 + reflect c.2.1 A.2))

def output (b : Error) (c : Control) (w : Arguments) (V : Y) : Ends :=
  let h := c.2.2.1
  let z := Local.flip (h • rotate c.1 (right b w.2.2).1) + (16:ℝ) • e
  let l := cons (h*(1-w.1)) (tail (h • V))
  (V 0,
   (b.2.2.2.1 * (-6 - h*(left b w.2.1).1),b.2.2.2.2 • reflect c.2.1 l),
   (b.2.2.2.1 • reflect c.2.1 z,b.2.2.2.2 • (h • V)))

def cell (f : Physical → Y) (b : Error) (c : Control) (w : Arguments) :=
  output b c w (f (args b c w))

def ideal (f : Physical → Y) (z : Clock) (w : Arguments) : Ends :=
  (f (1,z,1-w.1,0) 0,0,0)

theorem args_zero (c : Control) (w : Arguments) :
    args 0 c w = (1,c.1,1-w.1,0) := by
  have h : rotate c.1 e = c.1 := by
    funext i
    fin_cases i <;> simp [rotate,e]
  simp [args,left,right,h,reflect]
  exact Or.inr (cons_tail (0:Y))

theorem cell_zero (f : Physical → Y) (c : Control) : cell f 0 c = ideal f c.1 := by
  funext w
  simp [cell,ideal,output,args_zero]

def rates (r : Rates) (k : ℕ) : Control :=
  ((atDepth k).val,(-1)^k,(-r.b)^k,(r.lam/r.b^2)^k)
def offsets (r : Rates) (k : ℕ) (t u : ℝ) (A : Left) (D : Right) : Error :=
  (A,D,u,(r.σ/t)^k,(r.lam/t)^k)

theorem args_rates (r : Rates) (k : ℕ) (b : Error) (w : Arguments) :
    args b (rates r k) w = parameters r k (w.1,left b w.2.1,right b w.2.2) := by
  simp [args,rates,parameters,rotate_power,reflect_power]

theorem output_rates (r : Rates) (k : ℕ) (t u : ℝ) (A : Left) (D : Right) (w : Arguments) (V : Y) :
    let b := offsets r k t u A D
    output b (rates r k) w V = recover r t k w.1 (left b w.2.1) (right b w.2.2) V := by
  dsimp only [output,recover,rates,offsets]
  simp only [rotate_power,reflect_power,mul_pow,inv_pow,smul_smul,div_eq_inv_mul,mul_assoc]

private theorem smooth_rotate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z w : E → Clock} (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => rotate (z x) (w x)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rotate] <;> fun_prop

private theorem smooth_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {z : E → ℝ} {w : E → Fin (n+1) → ℝ} (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => reflect (z x) (w x)) :=
  smooth_cons (hz.mul (contDiff_pi.mp hw 0)) (smooth_tail hw)

private theorem mul_smooth {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → ℝ} {g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x • g x) := hf.smul hg

private theorem add_smooth {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x + g x) := hf.add hg

theorem smooth_args : ContDiff ℝ ∞ (fun x : Data => args x.1.1 x.1.2 x.2) := by
  unfold args left right
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk
    (smooth_rotate (by fun_prop) (by fun_prop)) (ContDiff.prodMk (by fun_prop) ?_))
  apply mul_smooth
  · fun_prop
  apply add_smooth
  · fun_prop
  apply smooth_reflect <;> fun_prop

theorem smooth_output : ContDiff ℝ ∞
    (fun x : Data × Y => output x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  dsimp only [output,left,right]
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk
    (ContDiff.prodMk (by fun_prop) ?_) (ContDiff.prodMk ?_ (by fun_prop)))
  · apply mul_smooth
    · fun_prop
    apply smooth_reflect
    · fun_prop
    apply smooth_cons
    · fun_prop
    apply smooth_tail
    fun_prop
  · apply mul_smooth
    · fun_prop
    apply smooth_reflect
    · fun_prop
    apply add_smooth
    · refine smooth_flip.comp ?_
      apply mul_smooth
      · fun_prop
      apply smooth_rotate <;> fun_prop
    · fun_prop

theorem smooth_cell (f : Physical → Y) (x : Data) (hf : ContDiffAt ℝ 2 f (args x.1.1 x.1.2 x.2)) :
    ContDiffAt ℝ 2 (fun y : Data => cell f y.1.1 y.1.2 y.2) x :=
  (smooth_output.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x
    (contDiffAt_id.prodMk (hf.comp x (smooth_args.of_le (by simp)).contDiffAt))


private theorem partial_right {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Error → Control → Arguments → W} {x : Data} {m : WithTop ℕ∞}
    (hg : ContDiffAt ℝ (m+1) (fun y : Data => g y.1.1 y.1.2 y.2) x) :
    ContDiffAt ℝ m (fun y : Data => fderiv ℝ (g y.1.1 y.1.2) y.2) x :=
  ContDiffAt.fderiv (f := fun y : Data => g y.1.1 y.1.2) (g := fun y : Data => y.2)
    (hg.comp (f := fun q : Data × Arguments => (q.1.1,q.2)) (x,x.2) (by fun_prop))
    contDiffAt_snd (le_refl _)

def JetNear (ε : ℝ) (f g : Arguments → Ends) (w : Arguments) : Prop :=
  dist (f w) (g w) < ε ∧
  dist (fderiv ℝ f w) (fderiv ℝ g w) < ε ∧
  dist (fderiv ℝ (fderiv ℝ f) w) (fderiv ℝ (fderiv ℝ g) w) < ε

private theorem jet_neighborhood {f : Physical → Y} {c : Control} {w : Arguments}
    (hf : ContDiffAt ℝ 2 f (1,c.1,1-w.1,0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Error × Control × Arguments in 𝓝 (0,c,w),
      JetNear ε (cell f p.1 p.2.1) (ideal f p.2.1.1) p.2.2 := by
  let x : Data := ((0,c),w)
  have h : ContDiffAt ℝ 2 (fun y : Data => cell f y.1.1 y.1.2 y.2) x :=
    smooth_cell f x (by dsimp [x]; rw [args_zero]; exact hf)
  have h₁ := partial_right (m := 1) (g := cell f) h
  have h₂ := partial_right (m := 0) (g := fun b c => fderiv ℝ (cell f b c)) h₁
  let a : Error × Control × Arguments → Data := fun p => ((p.1,p.2.1),p.2.2)
  let b : Error × Control × Arguments → Data := fun p => ((0,p.2.1),p.2.2)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hnear {W : Type} [MetricSpace W] {g : Data → W} (hg : ContinuousAt g x) :
      ∀ᶠ p in 𝓝 ((0,c,w) : Error × Control × Arguments), dist (g (a p)) (g (b p)) < ε :=
    by
      have hga : ContinuousAt g (a (0,c,w)) := hg
      have hgb : ContinuousAt g (b (0,c,w)) := hg
      exact ((hga.comp ha.continuousAt).dist (hgb.comp hb.continuousAt)).eventually
        (gt_mem_nhds (show dist (g (a (0,c,w))) (g (b (0,c,w))) < ε by
          change dist (g x) (g x) < ε
          simpa using hε))
  filter_upwards [hnear h.continuousAt,hnear h₁.continuousAt,hnear h₂.continuousAt]
    with p hp hq hr
  rw [← cell_zero f p.2.1]
  exact ⟨hp,hq,hr⟩


abbrev Box := (ℝ × ℝ × ℝ) × (Left × Right)

def packData (ρ : ℝ) (p : Index d i j a × Box) : Control × Arguments :=
  ((p.1.1.val,p.2.1),incoming i j p.1.2.val ρ,p.2.2)

theorem box_compact (ρ : ℝ) :
    IsCompact (packData d i j a ρ '' (univ ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 8))) := by
  apply ((compact_index d i j a).prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))).image
  unfold packData incoming
  fun_prop

private theorem error_neighborhood {c : Control} {w : Arguments} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : Error × Control × Arguments in 𝓝 (0,c,w),
      dist (args p.1 p.2.1 p.2.2) (1,p.2.1.1,1-p.2.2.1,0) < η := by
  have h : Continuous (fun p : Error × Control × Arguments => args p.1 p.2.1 p.2.2) :=
    smooth_args.continuous.comp (show Continuous
      (fun p : Error × Control × Arguments => ((p.1,p.2.1),p.2.2)) by fun_prop)
  have h' : Continuous (fun p : Error × Control × Arguments =>
      ((1,p.2.1.1,1-p.2.2.1,0) : Physical)) := by fun_prop
  exact (h.dist h').continuousAt.eventually (gt_mem_nhds (by simp [args_zero,hη]))

set_option maxHeartbeats 3000000 in
/-- Uniform approximation through second derivatives on the full boxes,
including all mixed derivatives with respect to both free ends. -/
theorem uniform_jets {f : Physical → Y} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hf : ∀ z : Index d i j a, ContDiffAt ℝ 2 f
      (1,z.1.val,1-incoming i j z.2.val ρ,0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Error, ‖b‖ < δ → ∀ z : Index d i j a,
      ∀ c : ℝ × ℝ × ℝ, ‖c‖ ≤ 1 → ∀ x : Left × Right, ‖x‖ ≤ 8 →
      let w : Arguments := (incoming i j z.2.val ρ,x)
      let C : Control := (z.1.val,c)
      JetNear ε (cell f b C) (ideal f C.1) w ∧
      dist (args b C w) (1,C.1,1-w.1,0) < η := by
  let U := packData d i j a ρ '' (univ ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 8))
  have hall : ∀ᶠ b : Error in 𝓝 0, ∀ q ∈ U,
      JetNear ε (cell f b q.1) (ideal f q.1.1) q.2 ∧
      dist (args b q.1 q.2) (1,q.1.1,1-q.2.1,0) < η := by
    apply (box_compact d i j a ρ).eventually_forall_of_forall_eventually
    rintro q ⟨⟨z,c,x⟩,_,rfl⟩
    let q := packData d i j a ρ (z,c,x)
    have hj := jet_neighborhood (f := f) (c := q.1) (w := q.2) (hf z) hε
    have he := error_neighborhood (c := q.1) (w := q.2) hη
    exact hj.and he
  obtain ⟨δ,hδ,hall'⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ,hδ,fun b hb z c hc x hx => ?_⟩
  have hq : packData d i j a ρ (z,c,x) ∈ U :=
    ⟨(z,c,x),⟨mem_univ _,Metric.mem_closedBall.mpr ((dist_zero_right c).trans_le hc),
      Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le hx)⟩,rfl⟩
  exact hall' ((dist_zero_right b).trans_lt hb) (packData d i j a ρ (z,c,x)) hq

private theorem small_power {x κ : ℝ} (hx : 0 < x) (hk : x < min κ 1) (n : ℕ) :
    |x^(n+1)| < κ := by
  rw [abs_of_pos (pow_pos hx _),pow_succ]
  exact (mul_le_of_le_one_left hx.le
    (pow_le_one₀ hx.le (lt_min_iff.mp hk).2.le)).trans_lt (lt_min_iff.mp hk).1

private theorem rates_bound (r : Rates) (k : ℕ) (hb : r.b ≤ 1) (hl : r.lam ≤ r.b^2) :
    ‖(rates r k).2‖ ≤ 1 := by
  simp only [rates,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_pow,abs_neg,
    abs_one,one_pow,le_refl,true_and,abs_of_pos r.hb,abs_of_pos
    (div_pos r.hl (sq_pos_of_pos r.hb))]
  exact ⟨pow_le_one₀ r.hb.le hb,pow_le_one₀ (div_nonneg r.hl.le (sq_nonneg _))
    (div_le_one_of_le₀ hl (sq_nonneg _))⟩

set_option maxHeartbeats 2700000 in
/-- The nominal regular-passage estimate in section 5. A single
tolerance works for all lengths, scalar points of this arc and both
free inputs in the radius-eight balls. The C² comparison controls the
actual uneliminated outputs, with the equations in physical variables. -/
theorem regular_cell (hs : 0 < s^4) (hr : s^4 ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ f : Physical → Y,
      (∀ z : Direction, ∀ u : coord d i j a,
        f (1,z.val,1-incoming i j u.val (s^4),0) 0 = outgoing d i j a u.val (s^4)) ∧
      ∀ {b R σ l δ t : ℝ} {K : Set Concrete.V}, ∀ m : Family d b R s σ l δ K,
      m.r.lam ≤ m.r.b^2 → 0 < t → m.r.σ/t < κ → m.r.lam/t < κ →
      ∀ n : ℕ, ∀ A : Left, ‖A‖ < κ → ∀ D : Right, ‖D‖ < κ → ∀ v : ℝ, |v| < κ →
      ∀ u : coord d i j a, ∀ x : Left × Right, ‖x‖ ≤ 8 →
        let B := offsets m.r (n+1) t v A D
        let C := rates m.r (n+1)
        let w : Arguments := (incoming i j u.val (s^4),x)
        ContDiffAt ℝ 2 (cell f B C) w ∧
        JetNear ε (cell f B C) (ideal f C.1) w ∧
        m.CellEquation n t (right B) (left B) w (cell f B C w) := by
  obtain ⟨η,hη,f,hf⟩ := single_solve d i j a hs hr hε
  have hi (z : Index d i j a) : inputs d i j a z (s^4) =
      (1,z.1.val,1-incoming i j z.2.val (s^4),0) := by
    have hh : 1-(onArc d i j a z (s^4)).1 = incoming i j z.2.val (s^4) :=
      (arc_readings d i j a z hr).1
    rw [← hh,sub_sub_cancel]
    rfl
  have hj (z : Index d i j a) : ContDiffAt ℝ 2 f
      (1,z.1.val,1-incoming i j z.2.val (s^4),0) := by
    rw [← hi z]
    exact ((hf z).2 _ (by simp [hη.le])).1
  obtain ⟨κ,hκ,hjets⟩ := uniform_jets d i j a (ρ := s^4) hη hε hj
  refine ⟨min κ 1,lt_min hκ (by norm_num),f,?_,?_⟩
  · intro z u
    have he := (hf (z,u)).1
    rw [hi] at he
    dsimp only at he
    rw [he]
    exact (arc_readings d i j a (z,u) hr).2
  intro b R σ l δ t K m hl ht hσ hlam n A hA D hD v hv u x hx
  let z : Index d i j a := (atDepth (n+1),u)
  let B := offsets m.r (n+1) t v A D
  let C := rates m.r (n+1)
  let w : Arguments := (incoming i j u.val (s^4),x)
  have hoff : ‖B‖ < κ := by
    have hA' := (lt_min_iff.mp hA).1
    have hD' := (lt_min_iff.mp hD).1
    simp only [B,offsets,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hA' hD' ⊢
    exact ⟨hA',hD',(lt_min_iff.mp hv).1,
      small_power (div_pos m.r.hσ ht) hσ n,small_power (div_pos m.r.hl ht) hlam n⟩
  obtain ⟨hjet,hd⟩ := hjets B hoff z C.2 (rates_bound m.r (n+1) (by linarith [m.small.b]) hl) x hx
  have hdist : dist (args B C w) (inputs d i j a z (s^4)) ≤ η := by
    rw [hi]
    exact hd.le
  obtain ⟨hder,_,hzero⟩ := (hf z).2 _ hdist
  refine ⟨?_,hjet,?_⟩
  · exact (smooth_cell f ((B,C),w) hder).comp w
      (show ContDiffAt ℝ 2 (fun y : Arguments => ((B,C),y)) w by fun_prop)
  · change m.CellEquation n t (right B) (left B) w (output B C w (f (args B C w)))
    rw [show output B C w _ = _ from output_rates m.r (n+1) t v A D w (f (args B C w))]
    apply cell_equation m ht
    rw [args_rates] at hzero
    rw [args_rates]
    exact hzero

end Cell

end Nominal
#print axioms Nominal.Cell.regular_cell
#print axioms Nominal.Cell.uniform_jets
#print axioms Nominal.normalized_solve
#print axioms Nominal.arc_exists
#print axioms Nominal.arc_readings
#print axioms Nominal.single_solve
#print axioms Nominal.solve_all_depths
#print axioms Nominal.uniform_solve
#print axioms Nominal.contact_solve
#print axioms Nominal.cell_equation
#print axioms Nominal.tail_bound
#print axioms Nominal.fixed_rank

#print axioms Nominal.exact_cell
#print axioms switch_bound
#print axioms Family.joint_passage
#print axioms Family.CellSystem.glue
#print axioms Family.CellSystem.matchesOfCells
#print axioms Family.CellSystem.recurrence
end Closing.Fold

