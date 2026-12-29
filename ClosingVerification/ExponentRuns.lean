module

public import ClosingVerification.ExponentLink
public import ClosingVerification.ExponentChartsGap
public import ClosingVerification.ExponentInverse
public import ClosingVerification.ExponentLimits

@[expose] public section
/-! The derivative along every finite orbit segment. Time is elapsed time
for the diffeomorphism, including every step between successive marks. -/
noncomputable section
open Set Topology Filter
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular Nominal LinkRound Unfold
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

abbrev readAt := encode m.r (s^4) u.t
abbrev derivAt (p : Rect s) (n : ℕ) := fderiv ℝ (unfoldMap u p n)
abbrev reverseAt (p : Rect s) (n : ℕ) :=
  fderiv ℝ (coord m.r (s^4) u.t (reverseDiff (m.member p).stage.map) n)

def GapTest : Prop := ∀ (n : ℕ) (j : Fin 4) (i : Fin 3)
    (x : Domain (RoundBox.box (s^4)) i.castSucc) (y : Domain (RoundBox.box (s^4)) i.succ),
    ((u.system hp).level.row n j).joined i x y → ∀ v : Ends,
    Control (s^4) u.t n v (derivAt u p (gap n) (stop u hp n i.castSucc x) v)

variable (hg : GapTest u hp)


include hb in
theorem children_orbit (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j)
    (i : Fin 3) :
    let c := (u.system hp).level.child n j z
    (m.member p).stage.map^[gap n] (readAt u (stop u hp n i.castSucc (c i.castSucc))) =
      readAt u (point u hp n i.succ (c i.succ)) :=
  (m.member p).stage.follow (m.passage_path p
    ((u.system hp).glue hb n j i ((u.system hp).level.child n j z i.castSucc)
      ((u.system hp).level.child n j z i.succ)
      (((u.system hp).level.solves n j z).joined i)))

include hb hg in
theorem expand_tree (x : Ends) (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j)
    (a : ℕ) (ha : (m.member p).stage.map^[a] (readAt u x) = readAt u (point u hp n j z)) :
    (∀ i ∈ marks a n, ∃ y ∈ unitEnds, (m.member p).stage.map^[i] (readAt u x) = readAt u y) ∧
    ∀ v : Ends, TreeTest (s^4) u.t (fun i => derivAt u p i x v) a n := by
  have hr := (pow_pos m.scale.pos 4).ne'
  have ht := u.tpos.ne'
  induction n generalizing a j z with
  | zero =>
    refine ⟨?_,fun _ => trivial⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨_,((u.system hp).bottom_bounds 0 j z).1,ha⟩
  | succ n ih =>
    let c := (u.system hp).level.child n j z
    let b := fun i : Fin 4 => a+i.val*returnTime n

    have hc (i : Fin 4) :
        (m.member p).stage.map^[b i] (readAt u x) = readAt u (point u hp n i (c i)) := by
      induction i using Fin.induction with
      | zero => simp only [b,Fin.val_zero,zero_mul,add_zero]; exact ha
      | succ i hi =>
        have he : b i.succ = gap n + (span n + b i.castSucc) := by
          simp only [b, Fin.val_succ,Fin.val_castSucc,Nat.succ_mul,returnTime]
          omega
        rw [he, Function.iterate_add_apply,Function.iterate_add_apply,hi,
          link_orbit u hp hb n _ (c i.castSucc)]
        exact children_orbit u hp hb n j z i
    have hd (i : Fin 4) := ih i (c i) (b i) (hc i)
    constructor
    · intro i hi
      obtain ⟨k,hk,hki⟩ := mem_marks_succ.mp hi
      exact (hd ⟨k,hk⟩).1 i hki
    intro v
    rw [TreeTest]
    refine ⟨?_,fun k hk => (hd ⟨k,hk⟩).2 v,?_⟩
    · have he := link_orbit u hp hb (n+1) j z
      have hcomp := coord_fderiv_add (g := (m.member p).stage.map) hr ht ha he
      dsimp only [derivAt,unfoldMap]
      rw [hcomp]
      exact block_deriv u hp hb _ j z _
    · intro k hk
      let i : Fin 3 := ⟨k,hk⟩
      have hi : (m.member p).stage.map^[b i.castSucc + span n] (readAt u x) =
          readAt u (stop u hp n i.castSucc (c i.castSucc)) := by
        rw [Nat.add_comm (b i.castSucc) (span n),Function.iterate_add_apply,hc]
        exact link_orbit u hp hb n i.castSucc (c i.castSucc)
      have he := children_orbit u hp hb n j z i
      have hcomp := coord_fderiv_add (g := (m.member p).stage.map) hr ht hi he
      have ht' : a + (k+1)*returnTime n = b i.castSucc + span n + gap n := by
        simp only [i,b,Fin.val_castSucc,Nat.succ_mul,returnTime]; omega
      dsimp only [derivAt,unfoldMap]
      rw [ht',hcomp]
      exact hg n j i (c i.castSucc) (c i.succ)
        (((u.system hp).level.solves n j z).joined i) _


theorem deriv_zero (p : Rect s) (x v : Ends) : derivAt u p 0 x v = v := by
  have hid : unfoldMap u p 0 = id := funext fun y =>
    decode_encode (pow_pos m.scale.pos 4).ne' u.tpos.ne' y
  simp [derivAt,hid]

theorem compact_unit : IsCompact unitEnds := by
  have h : unitEnds = Metric.closedBall (0 : ℝ) 2 ×ˢ
      (Metric.closedBall (0 : Left) 1 ×ˢ Metric.closedBall (0 : Right) 1) := by
    ext x
    simp [unitEnds,Metric.mem_closedBall,Real.norm_eq_abs]
  rw [h]
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem coord_data (p : Rect s) : Coordinates (m.member p).stage.map.homeo unitEnds
    (readAt u) (decode m.r (s^4) u.t) (derivAt u p) (reverseAt u p) := by
  have hr := (pow_pos m.scale.pos 4).ne'
  have ht := u.tpos.ne'
  refine ⟨compact_unit, encode_cont _ _ _, fun _ _ => decode_encode hr ht _,
    fun _ _ => decode_cont _ _ _ (encode_north _ _ _ _), ?_, ?_, ?_, ?_⟩
  · intro n x y _ _ h
    apply coord_deriv_cont (g := (m.member p).stage.map)
    exact h.symm ▸ encode_north _ _ _ y
  · intro n x y _ _ h
    have h' := reverse_iterate (g := (m.member p).stage.map) h
    apply coord_deriv_cont (g := reverseDiff (m.member p).stage.map)
    exact h'.symm ▸ encode_north _ _ _ x
  · intro n x y _ _ h
    exact coord_inverse (g := (m.member p).stage.map) hr ht h
  · intro n x y _ _ h
    exact coord_inverse (g := reverseDiff (m.member p).stage.map) hr ht
      (reverse_iterate (g := (m.member p).stage.map) h)

def bound (α : ℝ) := if h : 1 < α then
  Classical.choose (subexponential (C := 8) (by norm_num) h) else 1

theorem bound_est {α : ℝ} (ha : 1 < α) {w : ℕ → ℝ} {a k i j : ℕ}
    (hw : ∀ n, 0 ≤ w n) (h : Full 8 w a k)
    (hi : i ∈ marks a k) (hj : j ∈ marks a k) (hij : i ≤ j) :
    Within (bound α * α^(j-i)) (w i) (w j) := by
  rw [bound,dite_eq_left ha]
  exact (Classical.choose_spec (subexponential (C := 8) (by norm_num) ha)).2 hw h hi hj hij

include hb in
theorem run_data (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :
    let x := point u hp n j z
    ∃ (X w : ℕ → Ends),
      (∀ i ∈ marks 0 n, i < span n + 1 ∧ X i ∈ unitEnds ∧
        (m.member p).stage.map^[i] (readAt u x) = readAt u (X i) ∧ w i ≠ 0) ∧
      (∀ i ∈ marks 0 n, ∀ k ∈ marks 0 n, i ≤ k →
        (∀ v, Growth (k-i) v (derivAt u p (k-i) (X i) v)) ∧
        derivAt u p (k-i) (X i) (w i) = w k ∧
        (∀ α : ℝ, 1 < α → Within (bound α * α^(k-i)) ‖w i‖ ‖w k‖)) := by
  intro x
  have ht := coord_data u p
  have hx := ((u.system hp).bottom_bounds n j z).1
  have hgap : GapTest u hp := gap_control u hp hb
  obtain ⟨hm,hw⟩ := expand_tree u hp hb hgap x n j z 0 rfl
  choose! X hX he using hm
  obtain ⟨v,hv,hl,hr⟩ := neutral_seed u hp hb n j z
  have hf := (hw v).full u.tpos u.tle (by rw [deriv_zero]; exact hl)
    (by rw [Nat.zero_add]; exact hr)
  refine ⟨X,fun i => derivAt u p i x v,?_,?_⟩

  · intro i hi
    refine ⟨by have := (marks_bounds hi).2; omega,hX i hi,he i hi,?_⟩
    exact fun h => hv ((ht.left hx (hX i hi) (he i hi)).injective (h.trans (map_zero _).symm))
  intro i hi k hk hik
  have hki : (m.member p).stage.map^[k-i] (readAt u (X i)) = readAt u (X k) := by
    rw [← he i hi,← Function.iterate_add_apply,Nat.sub_add_cancel hik,he k hk]
  have hcomp (a : Ends) :
      derivAt u p (k-i) (X i) (derivAt u p i x a) = derivAt u p k x a := by
    have hd := coord_fderiv_add (g := (m.member p).stage.map)
      (pow_pos m.scale.pos 4).ne' u.tpos.ne' (he i hi) hki
    rw [Nat.add_sub_of_le hik] at hd
    exact congrArg (fun A : Ends →L[ℝ] Ends => A a) hd.symm
  refine ⟨?_,hcomp v,fun α ha => bound_est ha (fun _ => norm_nonneg _) hf hi hk hik⟩
  intro y
  obtain ⟨a,rfl⟩ := (ht.right hx (hX i hi) (he i hi)).surjective y
  rw [hcomp]
  exact (hw a).growth hi hk hik

include hp hb in
theorem runs : Runs (m.member p).stage.map unitEnds (readAt u) (derivAt u p) bound (3/14) := by
  intro n
  let z : Domain (RoundBox.box (s^4)) 1 := ⟨_,RoundBox.box_base (pow_pos m.scale.pos 4) _⟩
  obtain ⟨X,w,h,h'⟩ := run_data u hp hb (n+1) 1 z
  refine ⟨span (n+1)+1,_,marks 0 (n+1),X,w,by rw [span,gap]; omega,h,h',?_⟩
  have ha : 3*(span (n+1)+1) ≤ 14 * 4^(n+1) := by
    have hh := returnTime_eq (n+1)
    unfold returnTime gap at hh
    omega
  rw [card_marks]
  have he : (3:ℝ)*↑(span (n+1)+1) ≤ 14*↑(4^(n+1):ℕ) := by exact_mod_cast ha
  linarith

#print axioms runs
end Closing.Fold.Exponent

