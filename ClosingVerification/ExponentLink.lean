module

public import ClosingVerification.Short.ShortMain
public import ClosingVerification.ExponentChartsMark
public import ClosingVerification.ExponentSlope
public import ClosingVerification.ExponentFull

@[expose] public section
/-! Differentiate the two-boundary parametrization of an entire link,
using equalities on the closed branch boxes. -/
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

theorem unique_box {r : ℝ} (hr : 0 < r) (j : Fin 4) :
    UniqueDiffOn ℝ (RoundBox.box r j) := by
  apply uniqueDiffOn_convex (RoundBox.box_convex r j)
  let T := {x : Ends | |x.1 - Tuning.center r j| < RoundBox.radius r j ∧ ‖x.2‖ < 1}
  have ho : IsOpen T := (isOpen_lt (show Continuous (fun x : Ends => |x.1 - Tuning.center r j|) by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous (fun x : Ends => ‖x.2‖) by fun_prop) continuous_const)
  have h : T ⊆ RoundBox.box r j := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  refine ⟨RoundBox.base r j,interior_maximal h ho ?_⟩
  have hw := RoundBox.width_pos j
  simp only [T,mem_ofPred_eq,RoundBox.base,sub_self,abs_zero,RoundBox.radius]
  exact ⟨by positivity,by simp⟩

private theorem derive_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Ends} {z : Ends} {f g : Ends → E} {A B : Ends →L[ℝ] E}
    (hu : UniqueDiffOn ℝ U) (hz : z ∈ U) (hf : HasFDerivAt f A z)
    (hg : HasFDerivAt g B z) (he : EqOn f g U) (v : Ends) : A v = B v := by
  rw [(hu z hz).eq hf.hasFDerivWithinAt (hg.hasFDerivWithinAt.congr he (he hz))]

abbrev point (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :=
  (u.system hp).tree.first n j z
abbrev stop (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :=
  (u.system hp).tree.last n j z

def entry (p : Rect s) (n : ℕ) (j : Fin 4) (z : Ends) :=
  unreadMark m.r (s^4) u.t (Family.Qend (s^4) u.t n z.1 z.2.1
    (u.DL (u.state p.val n) n j ((u.state p.val n).L z)))

abbrev unfoldMap (p : Rect s) (N : ℕ) := coord m.r (s^4) u.t (m.member p).stage.map N

theorem entry_eq (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :
    entry u p n j z = point u hp n j z := by
  have h := (u.system hp).first n j z
  unfold entry
  rw [← show readMark m.r (s^4) u.t (point u hp n j z) =
      Family.Qend (s^4) u.t n z.val.1 z.val.2.1
        (u.DL (u.state p.val n) n j ((u.state p.val n).L z)) from h,
      unread_read (pow_pos m.scale.pos 4).ne' u.tpos.ne']

include hb in
theorem link_orbit (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :
    (m.member p).stage.map^[span n] (encode m.r (s^4) u.t (point u hp n j z)) =
      encode m.r (s^4) u.t (stop u hp n j z) := by
  let c := u.system hp
  let rel := c.level.relation (value c.B)
  let read := encode m.r (s^4) u.t
  have ha : ∀ k a b, rel k a b → (m.member p).stage.map^[gap k] (read a) = read b := by
    rintro k a b ⟨e,i,x,y,h,rfl,rfl⟩
    exact (m.member p).stage.follow (m.passage_path p (c.glue hb k e i x y h))
  exact ((c.tree.whole (c.level.joins (value c.B)) n j z).finite_segments
    (K := Set.univ) ha (fun _ _ _ _ => Set.mem_univ _)).1

include hp hb in
theorem boundary (n : ℕ) (j : Fin 4) {z : Ends} (hz : z ∈ RoundBox.box (s^4) j) :
    let x := entry u p n j z
    let y := unfoldMap u p (span n) x
    x.1 = (s^4)^n*z.1 ∧ x.2.1 = u.t^n • z.2.1 ∧ y.2.2 = u.t^n • z.2.2 ∧
    (1+p.val.2)*y.1 = (s^4)^n*(u.state p.val n).F z + (1-p.val.1-(s^4)^n) := by
  have hr := (pow_pos m.scale.pos 4).ne'
  have ht := u.tpos.ne'
  let Z : Domain (RoundBox.box (s^4)) j := ⟨z,hz⟩
  have hy : unfoldMap u p (span n) (entry u p n j z) = stop u hp n j Z := by
    rw [show entry u p n j z = _ from entry_eq u hp n j Z]
    exact (congrArg (decode m.r (s^4) u.t) (link_orbit u hp hb n j Z)).trans
      (decode_encode hr ht _)
  dsimp only
  rw [hy]
  have h := (u.system hp).last n j Z
  let y := stop u hp n j Z
  change (m.f p).step 0 (readMark (m.f p).rates (m.f p).r u.t y) =
    Family.Pend (s^4) u.t n ((u.state p.val n).F z) z.2.2
      (u.DR (u.state p.val n) n j ((u.state p.val n).R z)) at h
  rw [readMark_step] at h
  refine ⟨?_,?_,?_,?_⟩
  · simp only [entry,unreadMark,Family.Qend,pow_succ' _ n, mul_assoc,inv_mul_cancel_left₀ hr]
  · simp only [entry,unreadMark,Family.Qend,pow_succ' _ n, mul_assoc,inv_mul_cancel_left₀ ht,
      ← smul_smul,inv_smul_smul₀ ht]
    rfl
  · have hv : u.t • y.2.2 = u.t^(n+1) • z.2.2 :=
      congrArg (fun v : Model => (v.1.2.1,v.1.2.2.2)) h
    rw [pow_succ',← smul_smul] at hv
    exact (smul_right_injective _ ht) hv
  · have hv : s^4*(1-p.val.1)-(1+p.val.2)*(s^4*y.1) =
        (s^4)^(n+1)*(1-(u.state p.val n).F z) :=
      congrArg (fun v : Model => v.1.2.2.1) h
    rw [pow_succ _ n] at hv
    apply mul_left_cancel₀ hr
    change s^4*((1+p.val.2)*y.1) = _
    linarith only [hv]


include hb in
theorem link_deriv (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) (v : Ends) :
    let x := fderiv ℝ (entry u p n j) z v
    let y := fderiv ℝ (unfoldMap u p (span n)) (point u hp n j z) x
    x.1 = (s^4)^n*v.1 ∧ x.2.1 = u.t^n • v.2.1 ∧ y.2.2 = u.t^n • v.2.2 ∧
    (1+p.val.2)*y.1 = (s^4)^n*fderiv ℝ (u.state p.val n).F z v := by
  have hu := unique_box (pow_pos m.scale.pos 4) j
  have hs := ((u.all_good hp n).2 j).row.smooth j z z.property
  have hl : DifferentiableAt ℝ (u.state p.val n).L z := hs.2.1.differentiableAt (by decide)
  have hf : DifferentiableAt ℝ (u.state p.val n).F z := hs.1.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (entry u p n j) z := by
    unfold entry
    apply DifferentiableAt.comp z.val ((unread_smooth m.r (s^4) u.t).differentiable (by decide) _)
    unfold Family.Qend Rows.Plan.DL
    fun_prop
  have he : (m.member p).stage.map^[span n] (encode m.r (s^4) u.t (entry u p n j z)) ∈ north := by
    rw [entry_eq u hp,link_orbit u hp hb]
    exact encode_north _ _ _ _
  have hc : DifferentiableAt ℝ (unfoldMap u p (span n)) (entry u p n j z) :=
    (coord_smooth (g := (m.member p).stage.map) he).differentiableAt (by decide)
  have hx := hd.hasFDerivAt
  have hy := hc.hasFDerivAt.comp z.val hx
  have hi := hasFDerivAt_id (𝕜 := ℝ) z.val
  rw [← entry_eq u hp]
  exact ⟨derive_eq hu z.property hx.fst (hi.fst.const_smul ((s^4)^n))
      (fun _ hz => (boundary u hp hb n j hz).1) v,
    derive_eq hu z.property hx.snd.fst (hi.snd.fst.const_smul (u.t^n))
      (fun _ hz => (boundary u hp hb n j hz).2.1) v,
    derive_eq hu z.property hy.snd.snd (hi.snd.snd.const_smul (u.t^n))
      (fun _ hz => (boundary u hp hb n j hz).2.2.1) v,
    derive_eq hu z.property (hy.fst.const_smul (1+p.val.2))
      ((hf.hasFDerivAt.const_smul ((s^4)^n)).add_const (1-p.val.1-(s^4)^n))
      (fun _ hz => (boundary u hp hb n j hz).2.2.2) v⟩


include hb hp in
theorem entry_onto (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :
    Function.Surjective (fderiv ℝ (entry u p n j) z) := by
  apply LinearMap.surjective_of_injective (f := (fderiv ℝ (entry u p n j) z).toLinearMap)
  intro v w he
  change fderiv ℝ (entry u p n j) z v = fderiv ℝ (entry u p n j) z w at he
  have hv := link_deriv u hp hb n j z v
  have hw := link_deriv u hp hb n j z w
  dsimp only at hv hw
  rw [he] at hv
  exact Prod.ext (mul_left_cancel₀ (pow_pos (pow_pos m.scale.pos 4) n).ne'
    (hv.1.symm.trans hw.1)) (Prod.ext
      (smul_right_injective _ (pow_pos u.tpos n).ne' (hv.2.1.symm.trans hw.2.1))
      (smul_right_injective _ (pow_pos u.tpos n).ne' (hv.2.2.1.symm.trans hw.2.2.1)))

private theorem scale_drop {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r t a : ℝ} {x y : V} {n : ℕ} (ht : 0 < t)
    (he : x = t^n • y) (h : r^n * ‖x‖ ≤ t^n * a) : r^n * ‖y‖ ≤ a := by
  rw [he,norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht n),mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos ht n)

include hb in
theorem block_deriv (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) (x : Ends) :
    Block (s^4) u.t n x (fderiv ℝ (unfoldMap u p (span n)) (point u hp n j z) x) := by
  obtain ⟨v,rfl⟩ := entry_onto u hp hb n j z x
  have h := link_deriv u hp hb n j z v
  intro hx hy hl hr
  exact link_bound u hp z.property hx hy h.1 h.2.2.2 (scale_drop u.tpos h.2.1 hl)
    (scale_drop u.tpos h.2.2.1 hr)

include hb in
theorem neutral_seed (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j) :
    ∃ v : Ends, v ≠ 0 ∧ v.2.1 = 0 ∧
      (fderiv ℝ (unfoldMap u p (span n)) (point u hp n j z) v).2.2 = 0 := by
  have h := link_deriv u hp hb n j z (1,0,0)
  refine ⟨_,?_,h.2.1.trans (smul_zero _),h.2.2.1.trans (smul_zero _)⟩
  intro he
  have hc := h.1
  rw [he] at hc
  exact (mul_ne_zero (pow_pos (pow_pos m.scale.pos 4) n).ne' one_ne_zero) hc.symm

#print axioms block_deriv
#print axioms neutral_seed
end Closing.Fold.Exponent

