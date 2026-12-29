module

public import ClosingVerification.StripOrbit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The four old gaps and the three intervening low visits of a round.
All positions are actual marks of the same orbit. The finite cycle
is constructed before making any higher-level scalar comparison. -/
noncomputable section
namespace Closing.StripObserved
open Function Carry Filtration CarryTrace DigitsReal StripOrbit
set_option maxHeartbeats 1400000

variable {X : Type}

abbrev Node (X : Type) := X × Visit

def exit (g : X → X) (x : Node X) := g^[duration x.2] x.1

def Kept (g : X → X) (D : Regions X) (i : ℕ) (root : X) (x : Node X) :=
  Retained g D i root x.1 x.2

def Edge (g : X → X) (D : Regions X) (i : ℕ) (x y : Node X) :=
  Gap g D i (exit g x) y.1

variable {g : X → X} {D : Regions X} {root : X} {i : ℕ}
    {x y z : Node X} {vs : List Visit}

theorem Kept.prev (h : Kept g D (i+1) root x) : Kept g D i root x := by
  refine ⟨h.1,?_,h.2.2⟩
  have he := h.2.1
  simp only [high,decide_eq_true_eq] at he ⊢
  omega

theorem Kept.exit_on (h : Kept g D i root x) : ∃ n : ℕ, g^[n] root = exit g x := by
  obtain ⟨n,hn⟩ := h.2.2
  exact ⟨duration x.2+n,by rw [iterate_add_apply,hn]; rfl⟩

/-- A nonempty string of retained visits and actual intervening gaps.
The target is the mark at which the next visit starts. -/
inductive Chain (g : X → X) (D : Regions X) (i : ℕ) (root : X) : Node X → Node X → Prop
  | one {x y : Node X} : Kept g D i root x → Edge g D i x y → Chain g D i root x y
  | cons {x y z : Node X} : Kept g D i root x → Edge g D i x y → Chain g D i root y z →
      Chain g D i root x z

theorem Chain.head (h : Chain g D i root x y) : Kept g D i root x := by
  cases h with
  | one h _ | cons h _ _ => exact h

theorem Chain.cat (h : Chain g D i root x y) (h' : Chain g D i root y z) :
    Chain g D i root x z := by
  induction h with
  | one hx he => exact .cons hx he h'
  | cons hx he _ ih => exact .cons hx he (ih h')

theorem Chain.rotate (h : Chain g D i root x x) :
    ∃ y, Edge g D i x y ∧ Chain g D i root y y := by
  cases h with
  | one hx he => exact ⟨x,he,.one hx he⟩
  | cons hx he h => exact ⟨_,he,h.cat (.one hx he)⟩

theorem segment {a : X} (ha : ∃ n : ℕ, g^[n] root = a)
    (hs : Along g (FullPiece g D) a vs) (hp : ∀ v ∈ vs, Positive v) :
    ((vs.filter (high i)) = [] ∧ Gap g D i a (g^[elapsed vs] a)) ∨
    ∃ x : Node X, Gap g D i a x.1 ∧
      ∀ y : Node X, Gap g D i (g^[elapsed vs] a) y.1 → Chain g D i root x y := by
  induction vs generalizing a with
  | nil => exact .inl ⟨rfl,Gap.refl _ _ _ _⟩
  | cons v vs ih =>
    have hnext : ∃ n : ℕ, g^[n] root = g^[duration v] a := by
      obtain ⟨n,hn⟩ := ha
      exact ⟨duration v+n,by rw [iterate_add_apply,hn]⟩
    have hh := ih hnext hs.2 (fun w hw => hp w (List.mem_cons_of_mem _ hw))
    rw [elapsed,Nat.add_comm,iterate_add_apply,List.filter_cons]
    cases hv : high i v with
    | false =>
      have hok : Omitted g D i a v := ⟨hs.1,hp v (by simp),hv⟩
      simp only [Bool.false_eq_true,ite_false]
      rcases hh with ⟨he,hg⟩|⟨x,hg,ht⟩
      · exact .inl ⟨he,Gap.cons hok hg⟩
      · exact .inr ⟨x,Gap.cons hok hg,ht⟩
    | true =>
      have hok : Kept g D i root (a,v) := ⟨hs.1,hv,ha⟩
      refine .inr ⟨(a,v),Gap.refl _ _ _ _,?_⟩
      intro y hy
      rcases hh with ⟨_,hg⟩|⟨x,hg,ht⟩
      · exact .one hok (hg.trans hy)
      · exact .cons hok hg (ht y hy)

theorem cycle (ho : OrbitList g D root vs) (hp : 0 < (layer vs i).length) :
    ∃ x, Chain g D i root x x := by
  rw [filter_layer ho.positive] at hp
  rcases segment (a := root) (i := i) ⟨0,rfl⟩ ho.along ho.positive with ⟨h,_⟩|⟨x,hx,hh⟩
  · simp [h] at hp
  · exact ⟨x,hh x (by rw [ho.closed]; exact hx)⟩

/-- Split the next-level gap at its first old-level retained visit.
The remainder is again a next-level gap. -/
theorem split_gap {a b : X} (ha : ∃ n : ℕ, g^[n] root = a) (h : Gap g D (i+1) a b) :
    Gap g D i a b ∨ ∃ z : Node X, Gap g D i a z.1 ∧ Kept g D i root z ∧
      high (i+1) z.2 = false ∧ Gap g D (i+1) (exit g z) b := by
  obtain ⟨us,hu,he⟩ := h
  induction us generalizing a with
  | nil =>
    have h : a = b := he
    exact .inl (h ▸ Gap.refl _ _ _ _)
  | cons v us ih =>
    rw [elapsed,Nat.add_comm,iterate_add_apply] at he
    cases hv : high i v with
    | true =>
      exact .inr ⟨(a,v),Gap.refl _ _ _ _,⟨hu.1.1,hv,ha⟩,hu.1.2.2,us,hu.2,he⟩
    | false =>
      have hok : Omitted g D i a v := ⟨hu.1.1,hu.1.2.1,hv⟩
      obtain ⟨n,hn⟩ := ha
      rcases ih ⟨duration v+n,by rw [iterate_add_apply,hn]⟩ hu.2 he with h|⟨z,hz,ht⟩
      · exact .inl (Gap.cons hok h)
      · exact .inr ⟨z,Gap.cons hok hz,ht⟩

#print axioms cycle
#print axioms split_gap


section Labels
variable {I O : Node X → Pair} {e t : Fin 4}

structure Facts (g : X → X) (D : Regions X) (i : ℕ) (root : X)
    (I O : Node X → Pair) : Prop where
  pass : ∀ x, Kept g D i root x → Passage (i+1) x.2 (I x) (O x)
  join : ∀ x y, Kept g D i root x → Kept g D i root y → Edge g D i x y → Link (O x) (I y)

namespace Facts
variable (f : Facts g D i root I O)
include f

theorem carry (h : Kept g D (i+1) root x) :
    ∃ a b, Near (I x) (3,a) ∧ Near (O x) (0,b) ∧ Step (i+1+1) a x.2 b := by
  obtain ⟨⟨l,a⟩,⟨r,b⟩,hl,hr,h₁,h₂⟩ := passage_labels (f.pass x h.prev)
  simp only [Step,h.2.1,ite_true] at h₁
  have h₃ : l = 3 := by omega
  have h₄ : r = 0 := by omega
  subst l r
  exact ⟨a,b,hl,hr,by simpa only [h.2.1,ite_true] using h₂⟩

theorem transfer (hx : Kept g D i root x) (hy : Kept g D i root y)
    (hg : Edge g D i x y) {a : Label} (ha : Near (O x) a) : Near (I y) a := by
  obtain ⟨b,_,hb,_⟩ := passage_labels (f.pass y hy)
  rwa [same_label ha hb (f.join x y hx hy hg)]

theorem split (hx : Kept g D i root x) (hy : Kept g D (i+1) root y)
    (hg : Edge g D (i+1) x y) (ht : Near (O x) (t,e)) :
    (Edge g D i x y ∧ t = 3 ∧ Near (I y) (3,e)) ∨
    ∃ z : Node X, Edge g D i x z ∧ Kept g D i root z ∧ high (i+1) z.2 = false ∧
      Edge g D (i+1) z y ∧ Near (I z) (t,e) ∧
      ∃ u : Fin 4, u.val = t.val + 1 ∧ Near (O z) (u,e) := by
  rcases split_gap hx.exit_on hg with h|⟨z,hz,hk,hl,hg'⟩
  · obtain ⟨a,b,ha,_⟩ := f.carry hy
    have he := same_label ht ha (f.join x y hx hy.prev h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact .inl ⟨h,rfl,ha⟩
  · obtain ⟨a,⟨u,v⟩,ha,hb,h₁,h₂⟩ := passage_labels (f.pass z hk)
    have he := same_label ht ha (f.join x z hx hk hz)
    subst a
    simp only [Step,hl,Bool.false_eq_true,ite_false] at h₁ h₂
    change e = v at h₂
    subst v
    exact .inr ⟨z,hz,hk,hl,hg',ha,u,h₁,hb⟩

theorem advance (hx : Kept g D i root x) (hy : Kept g D (i+1) root y)
    (hg : Edge g D (i+1) x y) {j : Fin 3} (ht : Near (O x) (j.castSucc,e)) :
    ∃ z : Node X, Edge g D i x z ∧ Kept g D i root z ∧ high (i+1) z.2 = false ∧
      Edge g D (i+1) z y ∧ Near (I z) (j.castSucc,e) ∧ Near (O z) (j.succ,e) := by
  rcases f.split hx hy hg ht with ⟨_,h,_⟩|⟨z,hz,hk,hl,hg',ha,u,hu,hb⟩
  · have : j.val = 3 := congrArg Fin.val h
    omega
  · have he : u = j.succ := Fin.ext hu
    exact ⟨z,hz,hk,hl,hg',ha,he ▸ hb⟩

theorem finish (hx : Kept g D i root x) (hy : Kept g D (i+1) root y)
    (hg : Edge g D (i+1) x y) (ht : Near (O x) (3,e)) :
    Edge g D i x y ∧ Near (I y) (3,e) := by
  rcases f.split hx hy hg ht with ⟨h,_,h'⟩|⟨_,_,_,_,_,_,u,hu,_⟩
  · exact ⟨h,h'⟩
  · omega

end Facts

structure Observed (g : X → X) (D : Regions X) (i : ℕ) (root : X)
    (I O : Node X → Pair) (e : Fin 4) (x y : Node X) where
  low : Fin 3 → Node X
  left : Kept g D (i+1) root x
  right : Kept g D (i+1) root y
  gap : Edge g D (i+1) x y
  kept : ∀ j, Kept g D i root (low j)
  short : ∀ j, high (i+1) (low j).2 = false
  gap₀ : Edge g D i x (low 0)
  gap₁ : Edge g D i (low 0) (low 1)
  gap₂ : Edge g D i (low 1) (low 2)
  gap₃ : Edge g D i (low 2) y
  start : Near (O x) (0,e)
  inside : ∀ j, Near (I (low j)) (j.castSucc,e) ∧ Near (O (low j)) (j.succ,e)
  finish : Near (I y) (3,e)


theorem Facts.decompose (f : Facts g D i root I O)
    (hx : Kept g D (i+1) root x) (hy : Kept g D (i+1) root y)
    (hg : Edge g D (i+1) x y) (h₀ : Near (O x) (0,e)) :
    Nonempty (Observed g D i root I O e x y) := by
  obtain ⟨a,ha,ka,la,ta,ia,oa⟩ := f.advance (j := 0) hx.prev hy hg h₀
  obtain ⟨b,hb,kb,lb,tb,ib,ob⟩ := f.advance (j := 1) ka hy ta oa
  obtain ⟨c,hc,kc,lc,tc,ic,oc⟩ := f.advance (j := 2) kb hy tb ob
  obtain ⟨hd,hy'⟩ := f.finish kc hy tc oc
  refine ⟨⟨![a,b,c],hx,hy,hg,?_,?_,ha,hb,hc,hd,h₀,?_,hy'⟩⟩
  · intro j
    fin_cases j
    · exact ka
    · exact kb
    · exact kc
  · intro j
    fin_cases j
    · exact la
    · exact lb
    · exact lc
  · intro j
    fin_cases j
    · exact ⟨ia,oa⟩
    · exact ⟨ib,ob⟩
    · exact ⟨ic,oc⟩

theorem Facts.every_gap (f : Facts g D i root I O)
    (hx : Kept g D (i+1) root x) (hy : Kept g D (i+1) root y)
    (hg : Edge g D (i+1) x y) :
    ∃ e, Nonempty (Observed g D i root I O e x y) := by
  obtain ⟨_,e,_,he,_⟩ := f.carry hx
  exact ⟨e,f.decompose hx hy hg he⟩

private theorem hit_all (P : Fin 4 → Prop) (h : ∃ e, P e)
    (hn : ∀ e, P e → ∃ a, P a ∧ a.val = (e.val+1)%4) : ∀ e, P e := by
  obtain ⟨e,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := hn e he
  obtain ⟨b,hb,hb'⟩ := hn a ha
  obtain ⟨c,hc,hc'⟩ := hn b hb
  intro z
  rcases (show z=e ∨ z=a ∨ z=b ∨ z=c by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem Facts.each_type (f : Facts g D i root I O)
    (h : ∃ x, Chain g D (i+1) root x x) (e : Fin 4) :
    ∃ x y, Nonempty (Observed g D i root I O e x y) := by
  let P := fun e : Fin 4 => ∃ x, Chain g D (i+1) root x x ∧ Near (O x) (0,e)
  have hi : ∃ e, P e := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨_,e,_,he,_⟩ := f.carry hx.head
    exact ⟨e,x,hx,he⟩
  have hn : ∀ e, P e → ∃ a, P a ∧ a.val = (e.val+1)%4 := by
    rintro e ⟨x,hx,he⟩
    obtain ⟨y,hg,hy⟩ := hx.rotate
    obtain ⟨u⟩ := f.decompose hx.head hy.head hg he
    obtain ⟨a,b,ha,hb,hs⟩ := f.carry hy.head
    have he' := same_label u.finish ha (by simp [Link])
    have ea : e = a := (Prod.mk.inj he').2
    refine ⟨b,⟨y,hy,hb⟩,?_⟩
    unfold Step at hs
    split at hs <;> omega
  obtain ⟨x,hx,he⟩ := hit_all P hi hn e
  obtain ⟨y,hg,hy⟩ := hx.rotate
  exact ⟨x,y,f.decompose hx.head hy.head hg he⟩

#print axioms Facts.every_gap
#print axioms Facts.each_type
end Labels


section Readings
variable {c : Filtration.Readings X} {r p q Δ : ℝ} {d : Switch.Data Δ}
    {e : Fin 4} {w : Window.LinkScalars}

def input (g : X → X) (c : Filtration.Readings X) (r p : ℝ) (i : ℕ) (x : Node X) :=
  observe r (enter g c p (i+1) x.1)

def output (g : X → X) (c : Filtration.Readings X) (r q : ℝ) (i : ℕ) (x : Node X) :=
  observe r (leave c q (i+1) (exit g x))

abbrev Round (g : X → X) (D : Regions X) (root : X)
    (c : Filtration.Readings X) (r p q : ℝ) (i : ℕ) :=
  Observed g D i root (input g c r p i) (output g c r q i)

structure Data (d : Switch.Data Δ) (g : X → X) (D : Regions X) (root : X)
    (c : Filtration.Readings X) (r p q : ℝ) (w : Window.LinkScalars) (i : ℕ) : Prop where
  pos : 0 < r
  small : r ≤ 1/1024
  angle : Δ ≤ 1/1024
  ppos : 0 < p
  qpos : 0 < q
  prate : |p/r-1| ≤ 1/1024
  qrate : |q/r-1| ≤ 1/1024
  classified : ∀ x v, Retained g D i root x v → Classified d g c r p q (i+1) x v
  tiny : Window.SmallLinks (1/10000) w
  gaps : GapBounds g D root c r p q w i

namespace Data
variable (h : Data d g D root c r p q w i)
include h

theorem facts : Facts g D i root (input g c r p i) (output g c r q i) := by
  have hv (z : Node X) (hz : Kept g D i root z) :=
    passage h.pos h.small h.angle h.ppos h.qpos h.prate h.qrate (h.classified _ _ hz)
  exact ⟨fun z hz => (hv z hz).1, fun a b ha hb he =>
    link h.pos h.small h.tiny (hv a ha).2 (h.gaps _ _ ha _ _ he hb)⟩

theorem every_gap (hx : Retained g D (i+1) root x.1 x.2)
    (hy : Retained g D (i+1) root y.1 y.2)
    (hg : Gap g D (i+1) (exit g x) y.1) :
    ∃ e, Nonempty (Round g D root c r p q i e x y) :=
  h.facts.every_gap hx hy hg

theorem all_rounds (ho : OrbitList g D root vs) (hlen : 0 < (layer vs i).length)
    (e : Fin 4) : ∃ x y, Nonempty (Round g D root c r p q i e x y) := by
  have hc := circuit_of_classification ho h.pos h.small h.angle h.ppos h.qpos h.prate h.qrate
    h.classified h.tiny h.gaps
  have hn : 0 < (layer vs (i+1)).length := by
    rw [layer]
    have hu := count (cyclic hc)
    omega
  exact h.facts.each_type (cycle ho hn) e

end Data

#print axioms Data.every_gap
#print axioms Data.all_rounds


namespace Observed
variable {I O : Node X → Pair} (u : Observed g D i root I O e x y)

def prev (j : Fin 4) : Node X := ![x,u.low 0,u.low 1,u.low 2] j
def next (j : Fin 4) : Node X := ![u.low 0,u.low 1,u.low 2,y] j

theorem vertices (j : Fin 4) :
    Kept g D i root (u.prev j) ∧ Kept g D i root (u.next j) ∧ Edge g D i (u.prev j) (u.next j) ∧
    Near (O (u.prev j)) (j,e) ∧ Near (I (u.next j)) (j,e) := by
  fin_cases j
  · exact ⟨u.left.prev,u.kept 0,u.gap₀,u.start,(u.inside 0).1⟩
  · exact ⟨u.kept 0,u.kept 1,u.gap₁,(u.inside 0).2,(u.inside 1).1⟩
  · exact ⟨u.kept 1,u.kept 2,u.gap₂,(u.inside 1).2,(u.inside 2).1⟩
  · exact ⟨u.kept 2,u.right.prev,u.gap₃,(u.inside 2).2,u.finish⟩

theorem prev_succ (j : Fin 3) : u.prev j.succ = u.low j := by fin_cases j <;> rfl
theorem next_cast (j : Fin 3) : u.next j.castSucc = u.low j := by fin_cases j <;> rfl

end Observed

theorem near_cell {j e : Fin 4} {t : ℝ} (hr : 0 < r) (h : Near (observe r t) (j,e)) :
    let z := (observe r t).2
    t = cell r j z ∧ |z-digit e| ≤ 1/32 ∧ |z| ≤ 21/10 := by
  have h₁ : |t-digit j| ≤ 1/32 := h.1
  have h₂ : |(observe r t).2-digit e| ≤ 1/32 := h.2
  have he : index t = j := by
    have h' : ∃ k : Fin 4, |t-digit k| ≤ 1/32 := ⟨j,h₁⟩
    rw [index,dite_eq_left h']
    apply StripOrbit.separation
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (Classical.choose_spec h'),abs_le.mp h₁]
  refine ⟨?_,h₂,?_⟩
  · simp only [observe,he,cell]
    rw [mul_div_cancel₀ _ (mul_pos hr (zero_lt_one.trans_le (wid j).1)).ne',add_sub_cancel]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h₂,abs_le.mp (dig e)]

def inCoord (g : X → X) (c : Filtration.Readings X) (r p : ℝ) (i : ℕ) (x : Node X) :=
  (input g c r p i x).2
def outCoord (g : X → X) (c : Filtration.Readings X) (r q : ℝ) (i : ℕ) (x : Node X) :=
  (output g c r q i x).2

theorem Data.observed_link (h : Data d g D root c r p q w i)
    (u : Round g D root c r p q i e x y) (j : Fin 4) :
    let X := outCoord g c r q i (u.prev j)
    let Y := inCoord g c r p i (u.next j)
    leave c q (i+1) (exit g (u.prev j)) = cell r j X ∧
    enter g c p (i+1) (u.next j).1 = cell r j Y ∧
    |X-digit e| ≤ 1/32 ∧ |Y-digit e| ≤ 1/32 ∧
    |X| ≤ 21/10 ∧ |Y| ≤ 21/10 ∧ |Y-(X+w j X)| ≤ 1/1024 := by
  obtain ⟨ha,hb,hg,ho,hi⟩ := u.vertices j
  obtain ⟨h₁,h₂,h₃⟩ := near_cell h.pos ho
  obtain ⟨h₄,h₅,h₆⟩ := near_cell h.pos hi
  refine ⟨h₁,h₄,h₂,h₅,h₃,h₆,?_⟩
  have hh := h.gaps _ _ ha _ _ hg hb j _ h₃ h₁
  rw [h₄] at hh
  let X := outCoord g c r q i (u.prev j)
  let Y := inCoord g c r p i (u.next j)
  change |cell r j Y-cell r j (X+w j X)| ≤ _ at hh
  have hw := zero_lt_one.trans_le (wid j).1
  rw [cell,cell,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (mul_pos h.pos hw)] at hh
  apply le_of_mul_le_mul_left _ (mul_pos h.pos hw)
  refine hh.trans ?_
  linarith [mul_le_mul_of_nonneg_left (wid j).1 h.pos.le]

#print axioms Data.observed_link
end Readings


section Ovals
variable {c : Filtration.Readings X} {r p q Δ : ℝ} {d : Switch.Data Δ}
    {e : Fin 4} {w : Window.LinkScalars}

/-- Identify the actual two oval indices from the observed label.
The component is forced by the incoming label. -/
theorem matched_oval {a b : ℝ} {j : Fin 3} (hr : 0 < r) (hs : r ≤ 1/1024)
    (hΔ : Δ ≤ 1/1024) (hc : Matched d r a b)
    (hn : Near (observe r a) (j.castSucc,e)) :
    ∃ u ∈ Oval.component d.τ (j,e), ‖(a,b)-Closing.Gate.model r j e u‖ ≤ r/1024 := by
  obtain ⟨k,l,u,hu,he⟩ := hc
  have hn' := ((d.geom.ovals (k,l)).near _ hu).le.trans hΔ
  have hx : |a-cell r k.castSucc ((1-r)*(digit l+u.1))| ≤ r/1024 := by
    have h := (norm_fst_le ((a,b)-Closing.Gate.model r k l u)).trans he
    rw [Prod.fst_sub,Real.norm_eq_abs] at h
    have he' : (Closing.Gate.model r k l u).1 = cell r k.castSucc ((1-r)*(digit l+u.1)) := by
      unfold Closing.Gate.model cell; dsimp; ring
    rwa [he'] at h
  obtain ⟨hi,_,ho⟩ := piece_position hr hs k.castSucc l
    (by linarith [abs_nonneg u.2] : |u.1| ≤ 1/1024) hx
  have ht : Near (observe r a) (k.castSucc,l) :=
    ⟨hi.trans (by norm_num),ho⟩
  have hid := same_label ht hn (by simp [Link])
  have hk : k = j := Fin.ext (congrArg (fun z : Fin 4 => z.val) (Prod.mk.inj hid).1)
  have hl : l = e := (Prod.mk.inj hid).2
  subst k l
  exact ⟨u,hu,he⟩

theorem Data.low_oval (h : Data d g D root c r p q w i)
    (u : Round g D root c r p q i e x y) (j : Fin 3) :
    let a := enter g c p (i+1) (u.low j).1
    let b := leave c q (i+1) (exit g (u.low j))
    ∃ z ∈ Oval.component d.τ (j,e), ‖(a,b)-Closing.Gate.model r j e z‖ ≤ r/1024 := by
  have hc := h.classified _ _ (u.kept j)
  simp only [Classified,u.short j,Bool.false_eq_true,ite_false] at hc
  exact matched_oval h.pos h.small h.angle hc (u.inside j).1

#print axioms Data.low_oval
end Ovals


section Joint
variable {Δ : ℝ}

/-- The single gate tolerance gives both the reading classification
and the exact lengths of each observed low piece. The latter cannot
be extracted from the predicate Classified alone. -/
theorem observed_tolerance (d : Switch.Data Δ) (hΔ : Δ ≤ 1/1024) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r ≤ 1/1024 →
    ∀ p q, 0 < p → 0 < q → |p/r-1| ≤ 1/1024 → |q/r-1| ≤ 1/1024 →
    ∀ (g : X → X) (D : Regions X) root (c : Filtration.Readings X) i w,
    (∀ x v, Retained g D i root x v → Estimates d g c t r p q (i+1) x v) →
    Window.SmallLinks (1/10000) w → GapBounds g D root c r p q w i →
    Data d g D root c r p q w i ∧
    ∀ e x y (u : Round g D root c r p q i e x y) (j : Fin 3),
      (u.low j).2 = (i+1,i+1) := by
  obtain ⟨t,ht,hg⟩ := tolerance d
  refine ⟨t,ht,?_⟩
  intro r hr hs p q hp hq hp' hq' g D root c i w hv hw hl
  refine ⟨⟨hr,hs,hΔ,hp,hq,hp',hq',?_,hw,hl⟩,?_⟩
  · intro x v hx
    have h := hv _ _ hx
    have hh := hx.2.1
    simp only [high,decide_eq_true_eq] at hh
    unfold Classified
    dsimp only
    cases ha : high (i+1) v with
    | false =>
      exact (hg r hr hs v (i+1) (by omega) (by omega) ha _ _
        (h.1 (i+1) le_rfl (by omega) (by omega) (by omega) ha)).2.2
    | true =>
      cases hb : high (i+1+1) v with
      | false =>
        simp only [high,decide_eq_true_eq] at ha
        exact (hg r hr hs v (i+1+1) (by omega) (by omega) hb _ _
          (h.1 (i+1+1) (by omega) le_rfl (by omega) (by omega) hb)).2.2
      | true =>
        obtain ⟨ht₀,hv₀⟩ := h.2 hb
        change NearEnds (enter g c p (i+1+1) x) (leave c q (i+1+1) (g^[duration v] x))
        unfold NearEnds enter leave
        rw [sub_right_comm (1:ℝ),sub_self,zero_sub,abs_neg,abs_div,abs_div,
          abs_of_pos (pow_pos hp _),abs_of_pos (pow_pos hq _),
          div_le_iff₀ (pow_pos hp _),div_le_iff₀ (pow_pos hq _)]
        constructor <;> linarith
  · intro e x y u j
    have hx := u.kept j
    have hh := hx.2.1
    simp only [high,decide_eq_true_eq] at hh
    have h := (hv _ _ hx).1 (i+1) le_rfl (by omega) (by omega) (by omega) (u.short j)
    have he := hg r hr hs _ _ (by omega) (by omega) (u.short j) _ _ h
    exact Prod.ext he.1 he.2.1

#print axioms observed_tolerance
end Joint


section Conversion
variable {c : Filtration.Readings X} {r p q Δ : ℝ} {d : Switch.Data Δ}
    {e : Fin 4} {w : Window.LinkScalars}

theorem Data.end_coordinates (h : Data d g D root c r p q w i)
    (u : Round g D root c r p q i e x y) :
    outCoord g c r q i x = (q/r)*leave c q (i+1+1) (exit g x) ∧
    inCoord g c r p i y = 1-(p/r)*(1-enter g c p (i+1+1) y.1) := by
  have h₁ : leave c q (i+1) (exit g x) = cell r 0 (outCoord g c r q i x) :=
    (near_cell h.pos u.start).1
  have h₂ : enter g c p (i+1) y.1 = cell r 3 (inCoord g c r p i y) :=
    (near_cell h.pos u.finish).1
  rw [leave_step h.qpos] at h₁
  rw [enter_step h.ppos] at h₂
  norm_num [cell,digit,width] at h₁ h₂
  have hr := h.pos
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- If a higher endpoint is known to be in a link interval, that
interval must have the observed second digit. No next-level link
estimate or derivative has been used. -/
theorem Data.end_digits (h : Data d g D root c r p q w i)
    (u : Round g D root c r p q i e x y) :
    (∀ j z, |z| ≤ 21/10 → leave c q (i+1+1) (exit g x) = cell r j z → j = e) ∧
    (∀ j z, |z| ≤ 21/10 → enter g c p (i+1+1) y.1 = cell r j z → j = e) := by
  obtain ⟨ho,hi⟩ := h.end_coordinates u
  have h₁ : |outCoord g c r q i x - digit e| ≤ 1/32 := u.start.2
  have h₂ : |inCoord g c r p i y - digit e| ≤ 1/32 := u.finish.2
  rw [ho] at h₁
  rw [hi] at h₂
  have hn (j : Fin 4) (z : ℝ) (hz : |z| ≤ 21/10) :
      |cell r j z-digit j| ≤ 1/128 ∧ |cell r j z| ≤ 2 := by
    have ht := cell_near h.pos h.small (by linarith : |z| ≤ 3) j
    exact ⟨ht,by rw [abs_le];constructor <;> linarith [abs_le.mp ht,abs_le.mp (dig j)]⟩
  constructor
  · intro j z hz hj
    rw [hj] at h₁
    obtain ⟨ht,ha⟩ := hn j z hz
    have hb := mul_le_mul h.qrate ha (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hb
    apply StripOrbit.separation
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp h₁,abs_le.mp hb]
  · intro j z hz hj
    rw [hj] at h₂
    obtain ⟨ht,ha⟩ := hn j z hz
    have hc : |1-cell r j z| ≤ 3 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
    have hb := mul_le_mul h.prate hc (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hb
    apply StripOrbit.separation
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp h₂,abs_le.mp hb]

#print axioms Data.end_coordinates
#print axioms Data.end_digits
end Conversion

end Closing.StripObserved
