module

public import ClosingVerification.StripStep
public import ClosingVerification.GateReading

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Recover the circuit at any depth directly from the original list of
marks. The links used between retained visits may contain an arbitrary
number of omitted visits, including a gap passing through the original
cut of the cycle. The first and second components of the readings are
the actual weak observation and its normalized interval coordinate. -/
noncomputable section
namespace Closing.StripOrbit
open Carry Filtration CarryTrace DigitsReal Function
set_option maxHeartbeats 800000

section Combinatorics
variable {X : Type} {g : X → X} {r : Regions X}
  {x y z : X} {a : Visit} {vs : List Visit} {i : ℕ}

def Retained (g : X → X) (r : Regions X) (i : ℕ) (root x : X) (a : Visit) : Prop :=
  FullPiece g r x a ∧ high i a = true ∧ ∃ n : ℕ, g^[n] root = x

def Omitted (g : X → X) (r : Regions X) (i : ℕ) (x : X) (a : Visit) : Prop :=
  FullPiece g r x a ∧ Positive a ∧ high i a = false

/-- A gap goes from a Q-exit mark to the next Q-exit mark whose
following visit is retained. It can be empty, even on a repeated cycle. -/
def Gap (g : X → X) (r : Regions X) (i : ℕ) (x y : X) : Prop :=
  ∃ us, Along g (Omitted g r i) x us ∧ g^[elapsed us] x = y

theorem Gap.refl (g : X → X) (r : Regions X) (i : ℕ) (x : X) :
    Gap g r i x x := ⟨[],trivial,rfl⟩

theorem Gap.cons (ha : Omitted g r i x a) (h : Gap g r i (g^[duration a] x) y) :
    Gap g r i x y := by
  obtain ⟨us,hu,he⟩ := h
  exact ⟨a :: us,⟨ha,hu⟩,by rw [elapsed, Nat.add_comm,iterate_add_apply,he]⟩

theorem Gap.trans (h : Gap g r i x y) (h' : Gap g r i y z) : Gap g r i x z := by
  obtain ⟨us,hu,he⟩ := h
  induction us generalizing x with
  | nil => exact (show x = y from he).symm ▸ h'
  | cons a us ih =>
    rw [elapsed,Nat.add_comm,iterate_add_apply] at he
    exact Gap.cons hu.1 (ih hu.2 he)

theorem filter_layer (hp : ∀ v ∈ vs, Positive v) (i : ℕ) :
    layer vs i = vs.filter (high i) := by
  induction i with
  | zero =>
    rw [layer,List.filter_eq_self.mpr]
    exact fun a ha => by simpa [high,Positive] using hp a ha
  | succ i ih =>
    rw [layer,ih,List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,high,decide_eq_true_eq]
    omega

/-- Either the segment contains no retained visits or its first
retained mark starts a strip ending at any subsequent retained mark
accessible through an omitted gap. This formulation handles the
terminal and initial gaps without choosing a new cut. -/
theorem open_segment {root : X} (P Q : X → Pair)
    (pass : ∀ x a, Retained g r i root x a → Passage (i+1) a (P x) (Q (g^[duration a] x)))
    (join : ∀ x a, Retained g r i root x a → ∀ y c,
      Gap g r i (g^[duration a] x) y → Retained g r i root y c →
      Link (Q (g^[duration a] x)) (P y))
    (hx : ∃ n : ℕ, g^[n] root = x) (ha : Along g (FullPiece g r) x vs) (hp : ∀ v ∈ vs, Positive v) :
    (vs.filter (high i) = [] ∧ Gap g r i x (g^[elapsed vs] x)) ∨
      ∃ y a, Gap g r i x y ∧ Retained g r i root y a ∧
        ∀ z c, Gap g r i (g^[elapsed vs] x) z → Retained g r i root z c →
          Strip (i+1) (P y) (vs.filter (high i)) (P z) := by
  induction vs generalizing x with
  | nil => exact .inl ⟨rfl,Gap.refl g r i x⟩
  | cons a vs ih =>
    have hnext : ∃ n : ℕ, g^[n] root = g^[duration a] x := by
      obtain ⟨n,hn⟩ := hx
      exact ⟨duration a + n,by rw [iterate_add_apply,hn]⟩
    have hh := ih hnext ha.2 (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    rw [elapsed,Nat.add_comm,iterate_add_apply,List.filter_cons]
    cases h : high i a with
    | false =>
      have hok : Omitted g r i x a := ⟨ha.1,hp a (by simp),h⟩
      simp only [Bool.false_eq_true,ite_false]
      rcases hh with ⟨ho,hg⟩|⟨y,c,hg,hy,hstrip⟩
      · exact .inl ⟨ho,Gap.cons hok hg⟩
      · exact .inr ⟨y,c,Gap.cons hok hg,hy,hstrip⟩
    | true =>
      have hok : Retained g r i root x a := ⟨ha.1,h,hx⟩
      simp only [ite_true]
      refine .inr ⟨x,a,Gap.refl _ _ _ _,hok,?_⟩
      intro z w hg hz
      rcases hh with ⟨ho,ht⟩|⟨y,c,ht,hy,hstrip⟩
      · rw [ho]
        exact .cons (pass _ _ hok) (join _ _ hok z w (ht.trans hg) hz) (.nil _)
      · exact .cons (pass _ _ hok) (join _ _ hok y c ht hy) (hstrip z w hg hz)

theorem orbit_circuit (h : OrbitList g r x vs) (i : ℕ) (P Q : X → Pair)
    (pass : ∀ u a, Retained g r i x u a → Passage (i+1) a (P u) (Q (g^[duration a] u)))
    (join : ∀ u a, Retained g r i x u a → ∀ y c,
      Gap g r i (g^[duration a] u) y → Retained g r i x y c →
      Link (Q (g^[duration a] u)) (P y)) :
    Circuit (i+1) (layer vs i) := by
  rw [filter_layer h.positive]
  rcases open_segment (x := x) P Q pass join ⟨0,rfl⟩ h.along h.positive with ⟨he,_⟩|⟨y,c,ht,hy,hs⟩
  · rw [he]
    exact ⟨0,.nil _⟩
  · exact ⟨P y,hs y c (by rw [h.closed]; exact ht) hy⟩

end Combinatorics


section Intervals
variable {r p q x y Δ : ℝ} {j : Fin 4}

def cell (r : ℝ) (j : Fin 4) (z : ℝ) := (1-r)*digit j+r*width j*z

theorem wid (j : Fin 4) : 1 ≤ width j ∧ width j ≤ 2 := by
  exact ⟨DigitsReal.width_ge j,by linarith [DigitsReal.width_le j]⟩

theorem dig (j : Fin 4) : |digit j| ≤ 1 := by
  exact DigitsReal.digit_abs j

theorem separation {i j : Fin 4} (h : |digit i - digit j| ≤ 1/16) : i = j := by
  by_contra hne
  linarith [DigitsReal.digit_sep i j hne]

theorem cell_near (hr : 0 < r) (hs : r ≤ 1/1024) (hx : |x| ≤ 3) (i : Fin 4) :
    |cell r i x - digit i| ≤ 1/128 := by
  have hu : |width i*x| ≤ 6 := by
    rw [abs_mul,abs_of_pos ((by norm_num : (0:ℝ)<1).trans_le (wid i).1)]
    exact (mul_le_mul (wid i).2 hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hv : |width i*x-digit i| ≤ 7 := (abs_sub _ _).trans (by linarith [dig i])
  rw [show cell r i x - digit i = r*(width i*x-digit i) by unfold cell; ring,
    abs_mul,abs_of_pos hr]
  exact (mul_le_mul hs hv (abs_nonneg _) (by norm_num)).trans (by norm_num)

open Classical in
def index (x : ℝ) : Fin 4 :=
  if h : ∃ i : Fin 4, |x-digit i| ≤ 1/32 then Classical.choose h else 0

def observe (r x : ℝ) : Pair :=
  (x,(x - (1-r)*digit (index x))/(r*width (index x)))

theorem observe_cell (hr : 0 < r) (hs : r ≤ 1/1024) (hx : |x| ≤ 3) (i : Fin 4) :
    observe r (cell r i x) = (cell r i x,x) := by
  have hy := cell_near hr hs hx i
  have h : ∃ j, |cell r i x-digit j| ≤ 1/32 := ⟨i,by linarith⟩
  have he : index (cell r i x) = i := by
    rw [index,dite_eq_left h]
    apply separation
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (Classical.choose_spec h),abs_le.mp hy]
  rw [observe,he]
  have hw : 0 < width i := zero_lt_one.trans_le (wid i).1
  congr 1
  unfold cell
  field_simp
  ring

def Located (r x : ℝ) : Prop :=
  ∃ (i : Fin 4) (z : ℝ), |z| ≤ 21/10 ∧ x = cell r i z

theorem locate (hr : 0 < r) (hs : r ≤ 1/1024) {m : ℝ} (hm : |m| ≤ 2)
    (h : |x - cell r j m| ≤ r/1024) :
    ∃ z, |z-m| ≤ 1/1024 ∧ |z| ≤ 21/10 ∧ x = cell r j z ∧ observe r x = (x,z) := by
  have hw : 0 < width j := zero_lt_one.trans_le (wid j).1
  let e := (x - cell r j m)/(r*width j)
  have he : |e| ≤ 1/1024 := by
    unfold e
    rw [abs_div,abs_of_pos (mul_pos hr hw),div_le_iff₀ (mul_pos hr hw)]
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left (wid j).1 hr.le])
  have hz : |m+e| ≤ 21/10 := (abs_add_le m e).trans (by linarith)
  have ho : x = cell r j (m+e) := by
    unfold e cell
    field_simp
    ring
  have hv := observe_cell hr hs (show |m+e| ≤ 3 by linarith) j
  rw [← ho] at hv
  exact ⟨m+e,by simpa only [add_sub_cancel_left] using he,hz,ho,hv⟩

def ComesFromLink (r x y : ℝ) (w : Window.LinkScalars) : Prop :=
  ∀ j t, |t| ≤ 21/10 → x = cell r j t → |y - cell r j (t + w j t)| ≤ r/1024

theorem link (hr : 0 < r) (hs : r ≤ 1/1024) {w : Window.LinkScalars}
    (hw : Window.SmallLinks (1/10000) w) (hx : Located r x)
    (hy : ComesFromLink r x y w) : Link (observe r x) (observe r y) := by
  obtain ⟨i,t,ht,rfl⟩ := hx
  have ha := hy i t ht rfl
  have hb := hw i t ht
  have hwi : 0 < width i := zero_lt_one.trans_le (wid i).1
  let e := (y - cell r i (t + w i t))/(r*width i)
  have he : |e| ≤ 1/1024 := by
    unfold e
    rw [abs_div,abs_of_pos (mul_pos hr hwi),div_le_iff₀ (mul_pos hr hwi)]
    exact ha.trans (by linarith [mul_le_mul_of_nonneg_left (wid i).1 hr.le])
  have hz : |t+w i t+e| ≤ 3 := (abs_add_le _ e).trans (by linarith [abs_add_le t (w i t)])
  have ho : y = cell r i (t+w i t+e) := by
    unfold e cell
    field_simp
    ring
  have hv := observe_cell hr hs hz i
  rw [← ho] at hv
  rw [observe_cell hr hs (show |t| ≤ 3 by linarith) i,hv]
  have hu := cell_near hr hs (show |t| ≤ 3 by linarith) i
  have hz' := cell_near hr hs hz i
  rw [← ho] at hz'
  constructor
  · change |cell r i t - y| ≤ 1/32
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu,abs_le.mp hz']
  · change |t-(t+w i t+e)| ≤ 1/32
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp he]
end Intervals


section Classification
variable {r p q x y : ℝ} {Δ : ℝ} {d : Switch.Data Δ}

/-- Before the second digit is identified, we allow an error of order
r in the two physical readings. This includes the observed shifts. -/
def Matched (d : Switch.Data Δ) (r x y : ℝ) : Prop :=
  ∃ i e, ∃ u ∈ Oval.component d.τ (i,e),
    ‖(x,y) - Closing.Gate.model r i e u‖ ≤ r/1024

def Adjacent (x y : ℝ) : Prop :=
  ∃ i : Fin 3, |x-digit i.castSucc| ≤ 1/128 ∧ |y-digit i.succ| ≤ 1/128

theorem low_of_adjacent (h : Adjacent x y) : Low x y := by
  obtain ⟨i,hi,hj⟩ := h
  refine ⟨Oval.kind i,?_⟩
  have h' : |x-digit i.castSucc| ≤ 1/32 ∧ |y-digit i.succ| ≤ 1/32 :=
    ⟨by linarith,by linarith⟩
  exact h'

theorem piece_position (hr : 0 < r) (hs : r ≤ 1/1024) (j e : Fin 4)
    {v : ℝ} (hv : |v| ≤ 1/1024)
    (hx : |x-cell r j ((1-r)*(digit e+v))| ≤ r/1024) :
    |x-digit j| ≤ 1/128 ∧ Located r x ∧ |(observe r x).2-digit e| ≤ 1/32 := by
  let m := (1-r)*(digit e+v)
  have hn : |m-digit e| ≤ 2/1024 := by
    have h₁ : |1-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e₁ := mul_le_mul h₁ hv (abs_nonneg _) zero_le_one
    have e₂ := mul_le_mul (show |r| ≤ 1/1024 by rwa [abs_of_pos hr]) (dig e)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at e₁ e₂
    unfold m
    rw [abs_le]
    constructor <;> linarith [abs_le.mp e₁,abs_le.mp e₂]
  have hm : |m| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hn,abs_le.mp (dig e)]
  obtain ⟨z,hz,hz',he,ho⟩ := locate hr hs hm hx
  refine ⟨by rw [he]; exact cell_near hr hs (by linarith) j,⟨j,z,hz',he⟩,?_⟩
  rw [ho]
  change |z - digit e| ≤ 1/32
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hz,abs_le.mp hn]

theorem matched_positions (hr : 0 < r) (hs : r ≤ 1/1024)
    (hΔ : Δ ≤ 1/1024) (h : Matched d r x y) :
    Adjacent x y ∧ Located r y ∧
      ∃ e, |(observe r x).2 - digit e| ≤ 1/32 ∧ |(observe r y).2 - digit e| ≤ 1/32 := by
  obtain ⟨i,e,u,hu,he⟩ := h
  have hn := ((d.geom.ovals (i,e)).near _ hu).le.trans hΔ
  have hw : 0 < width i.succ := zero_lt_one.trans_le (wid i.succ).1
  have hm : |u.1 + u.2 / width i.succ| ≤ 1/1024 := by
    refine (abs_add_le _ _).trans (le_trans ?_ hn)
    rw [abs_div,abs_of_pos hw]
    exact add_le_add le_rfl ((div_le_iff₀ hw).mpr (le_mul_of_one_le_right
      (abs_nonneg _) (wid i.succ).1))
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at he
  have hh := max_le_iff.mp he
  have ex : (Closing.Gate.model r i e u).1 = cell r i.castSucc ((1-r)*(digit e + u.1)) := by
    unfold Closing.Gate.model cell; dsimp; ring
  have ey : (Closing.Gate.model r i e u).2 =
      cell r i.succ ((1-r)*(digit e+(u.1+u.2/width i.succ))) := by
    unfold Closing.Gate.model cell; dsimp; field_simp; ring
  rw [ex,ey] at hh
  have hl := piece_position hr hs i.castSucc e
    (by linarith [abs_nonneg u.2] : |u.1| ≤ 1/1024) hh.1
  have hv := piece_position hr hs i.succ e hm hh.2
  exact ⟨⟨i,hl.1,hv.1⟩,hv.2.1,e,hl.2.2,hv.2.2⟩

theorem reading_tolerance (d : Switch.Data Δ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1/1024 →
    ∀ (P : Concrete.V) (z : Angular.Direction) (η x y : ℝ),
      ‖P‖ ≤ R → |P.1-1| ≤ η →
      ‖P.2.1 - (WithLp.toLp 2 z.val : Concrete.Z)‖ ≤ η →
      ‖Angular.Sample.inCoordinates d.B d.e P‖ ≤ η → C * η ≤ r/2048 →
      ‖(x,y) - Closing.Gate.read r P‖ ≤ r/2048 → Matched d r x y := by
  obtain ⟨C,hC,hh⟩ := Closing.Gate.reading_bound d.geom hR
  refine ⟨C,hC,?_⟩
  intro r hr hs P z η x y hP hy hz hg he hxy
  obtain ⟨i,e,u,hm,hh'⟩ := hh r P z η hr.le (by linarith) hP hy hz hg (by linarith)
  refine ⟨i,e,u,hm,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Closing.Gate.read r P) _).trans
    ((add_le_add hxy (hh'.trans he)).trans (by linarith))

end Classification


section High
variable {r p q x y : ℝ}

def NearEnds (x y : ℝ) : Prop := |x-1| ≤ 1/128 ∧ |y| ≤ 1/128

theorem high_positions (hr : 0 < r) (hs : r ≤ 1/1024)
    (hp : |p/r-1| ≤ 1/1024) (hq : |q/r-1| ≤ 1/1024)
    (h : NearEnds x y ∨ Adjacent x y) :
    let u := 1 - p*(1-x)
    let v := q*y
    Ends u v ∧ Located r v ∧
      (NearEnds x y → Ends (observe r u).2 (observe r v).2) ∧
      (Adjacent x y → Low (observe r u).2 (observe r v).2) := by
  let m := 1 - (p/r)*(1-x)
  let n := (q/r)*y
  have hx : |x| ≤ 2 ∧ |y| ≤ 2 := by
    rcases h with he | ⟨i,hx,hy⟩
    · rw [abs_le]; exact ⟨⟨by linarith [abs_le.mp he.1],by linarith [abs_le.mp he.1]⟩,
        by linarith [he.2]⟩
    · rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith [abs_le.mp hx,abs_le.mp hy,
        abs_le.mp (dig i.castSucc),abs_le.mp (dig i.succ)]
  have hd : |m-x| ≤ 3/1024 := by
    rw [show m-x = -(p/r-1)*(1-x) by unfold m; ring,abs_mul,abs_neg]
    have hi : |1-x| ≤ 3 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hx.1])
    exact (mul_le_mul hp hi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd' : |n-y| ≤ 2/1024 := by
    rw [show n-y = (q/r-1)*y by unfold n; ring,abs_mul]
    exact (mul_le_mul hq hx.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : |m| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hd,abs_le.mp hx.1]
  have hn : |n| ≤ 21/10 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hd',abs_le.mp hx.2]
  have hn' : |n| ≤ 3 := by linarith
  have hu : 1-p*(1-x) = cell r 3 m := by
    norm_num [cell,digit,width,m]; field_simp; ring
  have hv : q*y = cell r 0 n := by
    norm_num [cell,digit,width,n]; field_simp
  dsimp only
  rw [hu,hv,observe_cell hr hs hm,observe_cell hr hs hn']
  refine ⟨⟨?_,?_⟩,⟨0,n,hn,rfl⟩,?_,?_⟩
  · have ht := cell_near hr hs hm 3
    norm_num [digit] at ht
    linarith
  · have ht := cell_near hr hs hn' 0
    norm_num [digit] at ht
    linarith
  · intro he
    change Ends m n
    rw [Ends,abs_le,abs_le]
    constructor <;> constructor <;> linarith [abs_le.mp he.1,abs_le.mp he.2,abs_le.mp hd,abs_le.mp hd']
  · rintro ⟨i,hi,hj⟩
    change Low m n
    have hh : |m-digit i.castSucc| ≤ 1/32 ∧ |n-digit i.succ| ≤ 1/32 := by
      rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith [abs_le.mp hi,abs_le.mp hj,abs_le.mp hd,abs_le.mp hd']
    refine ⟨Oval.kind i,?_⟩
    exact hh

end High

section Visits
variable {X : Type} {g : X → X} {D : Regions X} {root x : X} {a : Visit}
    {vs : List Visit} {c : Readings X} {i k : ℕ} {r p q Δ : ℝ} {d : Switch.Data Δ}

/-- x is the Q point immediately before the mark. The stable clock y and
the scalar t must be read after the mark. v is read before the mark. -/
def enter (g : X → X) (c : Readings X) (p : ℝ) (k : ℕ) (x : X) : ℝ :=
  1-c.t (g x)/p^k

def leave (c : Readings X) (q : ℝ) (k : ℕ) (x : X) : ℝ := c.v x/q^k

theorem enter_step (hp : 0 < p) : enter g c p k x = 1-p*(1-enter g c p (k+1) x) := by
  unfold enter
  rw [pow_succ]
  field_simp
  ring

theorem leave_step (hq : 0 < q) : leave c q k x = q*leave c q (k+1) x := by
  unfold leave
  rw [pow_succ]
  field_simp

def Classified (d : Switch.Data Δ) (g : X → X) (c : Readings X)
    (r p q : ℝ) (k : ℕ) (x : X) (a : Visit) : Prop :=
  let y := g^[duration a] x
  if high k a then
    if high (k+1) a then NearEnds (enter g c p (k+1) x) (leave c q (k+1) y)
    else Matched d r (enter g c p (k+1) x) (leave c q (k+1) y)
  else Matched d r (enter g c p k x) (leave c q k y)

theorem passage (hr : 0 < r) (hs : r ≤ 1/1024) (hΔ : Δ ≤ 1/1024)
    (hp : 0 < p) (hq : 0 < q)
    (hp' : |p/r-1| ≤ 1/1024) (hq' : |q/r-1| ≤ 1/1024)
    (hc : Classified d g c r p q k x a) :
    let y := g^[duration a] x
    Passage k a (observe r (enter g c p k x)) (observe r (leave c q k y)) ∧
    Located r (leave c q k y) := by
  unfold Classified at hc
  dsimp only at hc ⊢
  unfold Passage
  by_cases h : high k a
  · rw [ite_eq_left h] at hc ⊢
    rw [enter_step hp,leave_step hq]
    by_cases h' : high (k+1) a
    · rw [ite_eq_left h'] at hc ⊢
      obtain ⟨he,hl,ht,_⟩ := high_positions hr hs hp' hq' (.inl hc)
      exact ⟨⟨he,ht hc⟩,hl⟩
    · rw [ite_eq_right h'] at hc ⊢
      have ha := (matched_positions hr hs hΔ hc).1
      obtain ⟨he,hl,_,ht⟩ := high_positions hr hs hp' hq' (.inr ha)
      exact ⟨⟨he,ht ha⟩,hl⟩
  · rw [ite_eq_right h] at hc ⊢
    obtain ⟨ha,hl,ht⟩ := matched_positions hr hs hΔ hc
    exact ⟨⟨low_of_adjacent ha,ht⟩,hl⟩

/-- One scalar estimate for each intervening gap. All mark positions are
actual iterates. The displacement function is common to every occurrence
using that digit, including the gap across the cut. -/
def GapBounds (g : X → X) (D : Regions X) (root : X) (c : Readings X)
    (r p q : ℝ) (w : Window.LinkScalars) (i : ℕ) : Prop :=
  ∀ u a, Retained g D i root u a → ∀ y b,
    Gap g D i (g^[duration a] u) y → Retained g D i root y b →
    ComesFromLink r (leave c q (i+1) (g^[duration a] u)) (enter g c p (i+1) y) w

theorem circuit_of_classification (h : OrbitList g D root vs)
    (hr : 0 < r) (hs : r ≤ 1/1024) (hΔ : Δ ≤ 1/1024)
    (hp : 0 < p) (hq : 0 < q)
    (hp' : |p/r-1| ≤ 1/1024) (hq' : |q/r-1| ≤ 1/1024)
    (hc : ∀ u a, Retained g D i root u a → Classified d g c r p q (i+1) u a)
    {w : Window.LinkScalars} (hw : Window.SmallLinks (1/10000) w)
    (hl : GapBounds g D root c r p q w i) :
    Circuit (i+1) (layer vs i) := by
  refine orbit_circuit h i (observe r ∘ enter g c p (i+1)) (observe r ∘ leave c q (i+1)) ?_ ?_
  · exact fun u a ha => (passage hr hs hΔ hp hq hp' hq' (hc u a ha)).1
  · intro u a ha y b hg hy
    exact link hr hs hw (passage hr hs hΔ hp hq hp' hq' (hc u a ha)).2 (hl u a ha y b hg hy)
end Visits


section Gates
variable {X : Type} {g : X → X} {D : Regions X} {root x : X} {a : Visit}
    {vs : List Visit} {c : Readings X} {i k : ℕ} {r p q Δ t : ℝ} {d : Switch.Data Δ}

/-- The two clock inequalities use the excess dwell times. Only when
both times equal k do we require a specified phase and comparison
of the weak scalars with the readings of the switch. -/
def GateData (d : Switch.Data Δ) (t r : ℝ) (a : Visit) (k : ℕ) (x y : ℝ) : Prop :=
  ∃ P : Concrete.V,
    Filtration.Gate (t*r) (a.1-k) P.1 ∧ Filtration.Gate (t*r) (a.2-k) ‖P.2.1‖ ∧
    ‖Global.equations d P‖ ≤ t*r*(1+‖P‖+‖P‖^2) ∧
    (a.1 = k → a.2 = k →
      (∃ z : Angular.Direction, ‖P.2.1 - (WithLp.toLp 2 z.val : Concrete.Z)‖ ≤ t*r) ∧
      ‖(x,y) - Closing.Gate.read r P‖ ≤ r/2048)

theorem gate_relax {s t : ℝ} {n : ℕ} {x : ℝ} (ht : s ≤ t)
    (h : Filtration.Gate s n x) : Filtration.Gate t n x :=
  ⟨fun he => (h.1 he).trans ht,h.2⟩

theorem gate_norm {t : ℝ} {n : ℕ} {x : ℝ} (ht : t ≤ 1)
    (h : Filtration.Gate t n x) : |x| ≤ 2 := by
  by_cases hn : n = 0
  · rw [abs_le]; constructor <;> linarith [abs_le.mp (h.1 hn)]
  · linarith [h.2 (Nat.pos_of_ne_zero hn)]

/-- A single constant controls the clock errors and the coefficients
of the unabsorbed Taylor bound. Choose it before the scalar scale r.
The normalized hidden variables need no assumed compact bound. -/
theorem tolerance (d : Switch.Data Δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r ≤ 1/1024 →
    ∀ a : Visit, ∀ k : ℕ, k ≤ a.1 → k ≤ a.2 → high k a = false →
    ∀ x y : ℝ, GateData d t r a k x y → a.1 = k ∧ a.2 = k ∧ Matched d r x y := by
  have hcont := (Angular.Sample.smooth_quad d.B d.e).continuous
  obtain ⟨η,R,hη,hR,habs⟩ := Closing.Gate.absorb d.geom hcont zero_le_one
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom hcont (isCompact_closedBall (0:Concrete.V) R)
  obtain ⟨C,hC,hrd⟩ := reading_tolerance d hR
  let M := 1+R+R^2
  have hR0 := zero_lt_one.trans_le hR
  have hC0 := zero_lt_one.trans_le hC
  have hm : 1 ≤ M := by unfold M; linarith [sq_nonneg R]
  have hm' := zero_lt_one.trans_le hm
  let t := min η (min 1 (min (δ/M) (1/(2048*C*M))))
  have hd := hδ.1
  have hp : 0 < t := by unfold t; positivity
  have ht : t ≤ η ∧ t ≤ 1 ∧ t ≤ δ/M ∧ t ≤ 1/(2048*C*M) := by
    have he : t ≤ min η (min 1 (min (δ/M) (1/(2048*C*M)))) := le_rfl
    simpa only [le_min_iff] using he
  refine ⟨t,hp,?_⟩
  intro r hr hs a k hn hm₂ hshort x y h
  obtain ⟨P,hy,hz,hg,hread⟩ := h
  have htr : t*r ≤ t := mul_le_of_le_one_right hp.le (by linarith)
  have h1 := htr.trans ht.2.1
  have h2 := htr.trans ht.1
  have hnP := norm_nonneg P
  have hP : ‖P‖ ≤ R := by
    have hz' := gate_norm h1 hz
    rw [abs_of_nonneg (norm_nonneg _)] at hz'
    apply habs P (gate_norm h1 hy) hz'
    refine hg.trans ?_
    rw [mul_add (t*r) (1+‖P‖) _]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  have he : ‖Global.equations d P‖ ≤ t*r*M := by
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add (add_le_add le_rfl hP) (pow_le_pow_left₀ hnP hP _)
  have hm₁ : t*r ≤ t*r*M := le_mul_of_one_le_right (by positivity) hm
  have hle : t*r*M ≤ δ :=
    (le_div_iff₀ hm').mp (htr.trans ht.2.2.1)
  have heq := Closing.Gate.equal_lengths (p := P) hδ
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hP)
    (he.trans hle) (gate_relax (hm₁.trans hle) hy) (gate_relax (hm₁.trans hle) hz)
    (by simp only [high,decide_eq_false_iff_not] at hshort; omega)
  have hna : a.1 = k := by omega
  have hma : a.2 = k := by omega
  obtain ⟨⟨z,hz'⟩,hs'⟩ := hread hna hma
  have hcb : C * (t*r*M) ≤ r/2048 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 2048*C*M)).mp ht.2.2.2
    linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  exact ⟨hna,hma,hrd r hr hs P z (t*r*M) x y hP ((hy.1 heq.1).trans hm₁)
    (hz'.trans hm₁) he hcb hs'⟩

/-- At depth k use the gate test at k or k+1 if the shorter stay
ends at one of those levels. For longer stays only entrance scalar
bounds are needed, at scale k+1. -/
def Estimates (d : Switch.Data Δ) (g : X → X) (c : Readings X)
    (t r p q : ℝ) (k : ℕ) (x : X) (a : Visit) : Prop :=
  let y := g^[duration a] x
  (∀ j : ℕ, k ≤ j → j ≤ k+1 → j ≤ a.1 → j ≤ a.2 → high j a = false →
    GateData d t r a j (enter g c p j x) (leave c q j y)) ∧
  (high (k+1) a = true → |c.t (g x)| ≤ p^(k+1)/128 ∧ |c.v y| ≤ q^(k+1)/128)

theorem from_estimates (d : Switch.Data Δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r ≤ 1/1024 →
    ∀ (p q : ℝ), 0 < p → 0 < q →
    ∀ (g : X → X) c k x a, k ≤ a.1 → k ≤ a.2 →
      Estimates d g c t r p q k x a → Classified d g c r p q k x a := by
  obtain ⟨t,ht,hg⟩ := tolerance d
  refine ⟨t,ht,?_⟩
  intro r hr hs p q hp hq g c k x a hn hm h
  unfold Classified
  dsimp only
  cases ha : high k a with
  | false =>
    exact (hg r hr hs a k hn hm ha _ _ (h.1 k le_rfl (by omega) hn hm ha)).2.2
  | true =>
    cases hb : high (k+1) a with
    | false =>
      simp only [high,decide_eq_true_eq] at ha
      have h₁ : k+1 ≤ a.1 := by omega
      have h₂ : k+1 ≤ a.2 := by omega
      exact (hg r hr hs a (k+1) h₁ h₂ hb _ _ (h.1 (k+1) (by omega) le_rfl h₁ h₂ hb)).2.2
    | true =>
      obtain ⟨ht,hv⟩ := h.2 hb
      change NearEnds (enter g c p (k+1) x) (leave c q (k+1) (g^[duration a] x))
      unfold NearEnds enter leave
      rw [sub_right_comm (1:ℝ),sub_self,zero_sub,abs_neg,abs_div,abs_div,abs_of_pos (pow_pos hp _),
        abs_of_pos (pow_pos hq _),div_le_iff₀ (pow_pos hp _),div_le_iff₀ (pow_pos hq _)]
      constructor <;> linarith

/-- Build the two-digit circuit directly on the original orbit,
including arbitrary higher layers and cuts inside omitted gaps. -/
theorem all_layers (d : Switch.Data Δ) (hΔ : Δ ≤ 1/1024) :
    ∃ t : ℝ, 0 < t ∧ ∀ (r p q : ℝ), 0 < r → r ≤ 1/1024 → 0 < p → 0 < q →
    |p/r-1| ≤ 1/1024 → |q/r-1| ≤ 1/1024 →
    ∀ (g : X → X) (D : Regions X) (root : X) (vs : List Visit),
    OrbitList g D root vs → ∀ c : Readings X, ∀ i : ℕ, ∀ w : Window.LinkScalars,
    Window.SmallLinks (1/10000) w → GapBounds g D root c r p q w i →
    (∀ u a, Retained g D i root u a → Estimates d g c t r p q (i+1) u a) →
    Circuit (i+1) (layer vs i) := by
  obtain ⟨t,ht,he⟩ := from_estimates (X := X) d
  refine ⟨t,ht,?_⟩
  intro r p q hr hs hp hq hp' hq' g D root vs ho c i w hw hl ha
  refine circuit_of_classification (d := d) ho hr hs hΔ hp hq hp' hq' ?_ hw hl
  intro u a hu
  have hh := hu.2.1
  simp only [high,decide_eq_true_eq] at hh
  exact he r hr hs p q hp hq g c (i+1) u a (by omega) (by omega) (ha _ _ hu)

end Gates

#print axioms orbit_circuit
#print axioms reading_tolerance
#print axioms passage
#print axioms circuit_of_classification
#print axioms tolerance
#print axioms from_estimates
#print axioms all_layers


section Assembly
open Filter Topology
variable {X : Type} {Δ b : ℝ}

/-- The pointwise data at retained visits and gaps. Values at a
bad level are never supplied. The cut, the labels, the circuit and
the normalized remainder records are all conclusions. -/
def OrbitEstimates (d : Switch.Data Δ) (t A s : ℝ) (a : Switch.Seed)
    (g : X → X) (D : Regions X) (root : X) (vs : List Visit)
    (c : Readings X) (p q : ℝ) (w : ℕ → Window.LinkScalars) : Prop :=
  Window.SmallLinks (1/10000) (w 0) ∧
  ∀ i, StripStep.Ready s (1/10000) a vs w i →
    let x := Switch.atLevel s a i 0
    GapBounds g D root c (s^4) p q (w i) i ∧
    (∀ u v, Retained g D i root u v → Estimates d g c t (s^4) p q (i+1) u v) ∧
    Nonempty (StripStep.Readings d.τ A s x (Window.centerD (w i))) ∧
    Nonempty (StripStep.Comparison d.response A s x (Window.centerD (w i))
      (Window.weightedD (Window.centerD (w (i+1))))) ∧
    StripStep.EndData Δ (w (i+1))

/-- The form used by the bounds field of Fold.OrbitReadings. -/
theorem rawLocal (d : Switch.Data Δ) (hΔ' : Δ ≤ 1/1024) :
    ∃ t : ℝ, 0 < t ∧ ∀ (A s : ℝ), 0 < s → s^4 ≤ 1/1024 → ∀ (a : Switch.Seed),
    ∀ (p q : ℝ), 0 < p → 0 < q → |p/s^4-1| ≤ 1/1024 → |q/s^4-1| ≤ 1/1024 →
    ∀ (g : X → X) (D : Regions X) (root : X) (vs : List Visit), OrbitList g D root vs →
    ∀ c w, OrbitEstimates d t A s a g D root vs c p q w →
      StripStep.RawLocal d A s (1/10000) a vs w := by
  obtain ⟨t,ht,ha⟩ := all_layers (X := X) d hΔ'
  refine ⟨t,ht,?_⟩
  intro A s hs hs' a p q hp hq hp' hq' g D root vs ho c w hw
  refine ⟨hw.1,?_⟩
  intro i hi
  obtain ⟨hl,hv,he⟩ := hw.2 i hi
  exact ⟨ha (s^4) p q (by positivity) hs' hp hq hp' hq' g D root vs ho c i (w i)
    (hi.2.2 i le_rfl) hl hv,he⟩

theorem sampled (d : Switch.Data Δ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1/1024)
    (hb : 0 < b) (θ : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ A : ℝ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ᶠ a in 𝓝 (Switch.base b θ),
    ∀ (p q : ℝ), 0 < p → 0 < q → |p/s^4-1| ≤ 1/1024 → |q/s^4-1| ≤ 1/1024 →
    ∀ (g : X → X) (D : Regions X) (root : X) (vs : List Visit), OrbitList g D root vs →
    ∀ c w, OrbitEstimates d t A s a g D root vs c p q w →
      Global.Sampled d s A B (1/10000) a vs := by
  obtain ⟨t,ht,ha⟩ := rawLocal (X := X) d hΔ'
  refine ⟨t,ht,?_⟩
  filter_upwards [StripStep.uniform_raw d hΔ hb (1/10000) θ] with A hA
  obtain ⟨B,hB⟩ := hA
  refine ⟨B,?_⟩
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/1024 :=
    (((continuous_id.pow 4 : Continuous (fun s : ℝ => s^4)).tendsto 0).eventually
      (eventually_le_nhds (show (0:ℝ)^4 < 1/1024 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hsmall,hB] with s hs hs' hn
  filter_upwards [hn] with a h p q hp hq hp' hq' g D root vs ho c w hw
  apply h vs w
  exact ha A s hs hs' a p q hp hq hp' hq' g D root vs ho c w hw

end Assembly

#print axioms rawLocal
#print axioms sampled

section Links
variable {X : Type} {g : X → X} {D : Regions X} {root x y : X}
  {c : Readings X} {r p q s : ℝ} {i : ℕ}

theorem Gap.first (h : Gap g D 0 x y) : x = y := by
  obtain ⟨us,hu,he⟩ := h
  cases us with
  | nil => exact he
  | cons a us =>
    have hpos : high 0 a = true := by simpa [high,Positive] using hu.1.2.1
    exact False.elim (Bool.noConfusion (hpos.symm.trans hu.1.2.2))

/-- In the notation of the manuscript F is the scalar link evaluated
at the two zero free ends. Here t is the interval coordinate. -/
def displacement (r : ℝ) (F : ℝ → ℝ) : Window.LinkScalars :=
  fun j t => (F (cell r j t) - cell r j t)/(r*width j)

theorem cell_displacement (hr : 0 < r) (F : ℝ → ℝ) (j : Fin 4) (t : ℝ) :
    cell r j (t + displacement r F j t) = F (cell r j t) := by
  have hw : 0 < width j := zero_lt_one.trans_le (wid j).1
  unfold displacement cell
  field_simp
  ring

theorem gaps_of_link (hr : 0 < r) (F : ℝ → ℝ)
    (hl : ∀ u a, Retained g D i root u a → ∀ y b,
      Gap g D i (g^[duration a] u) y → Retained g D i root y b →
      let z := leave c q (i+1) (g^[duration a] u)
      z ∈ Tuning.intervals r → |enter g c p (i+1) y - F z| ≤ r/1024) :
    GapBounds g D root c r p q (displacement r F) i := by
  intro u a ha y b hg hb j t ht he
  rw [cell_displacement hr,← he]
  exact hl u a ha y b hg hb ⟨j,t,ht,he⟩

/-- At level one there are no intervening visits. The first scalar
error costs a factor p in the actual entrance coordinate. -/
theorem first_gap (hr : 0 < r) (hp : 0 < p) (F : ℝ → ℝ)
    (hl : ∀ y b, Retained g D 0 root y b →
      c.v y / q ∈ Tuning.intervals r →
      |c.t (g y) - p*(1-F (c.v y/q))| ≤ p*r/1024) :
    GapBounds g D root c r p q (displacement r F) 0 := by
  apply gaps_of_link hr F
  intro u a ha y b hg hb z hz
  have he : z = c.v y/q := by simp [z,leave,hg.first]
  rw [he] at hz ⊢
  have ht := hl y b hb hz
  unfold enter
  rw [pow_one]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    show p*(1-c.t (g y)/p-F (c.v y/q)) = -(c.t (g y)-p*(1-F (c.v y/q))) by field_simp; ring,
    abs_neg]
  linarith

/-- Uniform over the original tuning rectangle. -/
theorem initial (hs : 0 < s) (hs' : s ≤ 1/32) (u : Tuning.Point)
    (hu : u ∈ Tuning.parameterBox (s^10)) (F : ℝ → ℝ)
    (hf : ∀ z ∈ Tuning.intervals (s^4),
      |F z - (z + u.1 + u.2*z)| ≤ s^4/20000) :
    Window.SmallLinks (1/10000) (displacement (s^4) F) := by
  have hs4 := pow_le_pow_left₀ hs.le hs' 4
  have h4 : 0 < s^4 := by positivity
  have h6 := pow_le_pow_left₀ hs.le hs' 6
  have h10 : 1200*s^10 ≤ s^4/20000 := by
    rw [show s^10 = s^4*s^6 by ring]
    linarith [mul_le_mul_of_nonneg_left h6 h4.le]
  obtain ⟨⟨hl,hk⟩,ha,hb⟩ := Tuning.mem_box.mp hu
  have hx : |u.1| ≤ 1000*s^10 := abs_le.mpr ⟨hl,ha⟩
  have hy : |u.2| ≤ 100*s^10 := abs_le.mpr ⟨hk,hb⟩
  intro j t ht
  let z := cell (s^4) j t
  have hz : z ∈ Tuning.intervals (s^4) := ⟨j,t,ht,rfl⟩
  have hz' : |z| ≤ 2 := Tuning.intervals_abs h4 (by norm_num at hs4; linarith) hz
  have hprod : |u.2*z| ≤ 100*s^10*2 := by
    rw [abs_mul]; exact mul_le_mul hy hz' (abs_nonneg _) (by positivity)
  have he : |F z - z| ≤ s^4/10000 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hf z hz),abs_le.mp hx,abs_le.mp hprod]
  have hw : 0 < width j := zero_lt_one.trans_le (wid j).1
  unfold displacement
  rw [abs_div,abs_of_pos (mul_pos h4 hw),div_le_iff₀ (mul_pos h4 hw)]
  exact he.trans (by linarith [mul_le_mul_of_nonneg_left (wid j).1 h4.le])

end Links

#print axioms gaps_of_link
#print axioms first_gap
#print axioms initial

end Closing.StripOrbit
