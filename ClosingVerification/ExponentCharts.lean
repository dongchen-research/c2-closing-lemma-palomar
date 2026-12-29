module

public import ClosingVerification.GlobalPassage
public import ClosingVerification.FiberPerturb
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section
/-! Equality of the differential in the two affine charts with the differential
of an actual iterate of the compact diffeomorphism. Closed windows suffice,
even when the chosen segment touches a face of one of them. -/
noncomputable section
open scoped Manifold ContDiff
open Set Filter Topology
namespace Closing.Fold
open Local Local.Escape Local.Escape.FilterData Global Angular
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

namespace ExponentCharts

private def slab (s : Formulas) (R : ℝ) (i : Fin 4) : Set Model :=
  {x | basePos (source i) x ∈ Fold.box.strip (source i) ∧
       basePos (target i) (s.step i x) ∈ Fold.box.strip (target i) ∧
       ‖(x.1.2.2,x.2)‖ ≤ R}


private theorem strip_convex (q : Bool) : Convex ℝ (Fold.box.strip q) := by
  have hc : Convex ℝ (Speed.strip q) := by cases q <;> exact convex_Icc _ _
  have hi : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, abs_le.mpr ?_, abs_le.mpr ?_⟩
  · exact hi (abs_le.mp hx.2.1) (abs_le.mp hy.2.1) ha hb hab
  · exact hi (abs_le.mp hx.2.2) (abs_le.mp hy.2.2) ha hb hab

private theorem flip_zero (z : Clock) : flip z 0 = -z 0 := rfl
private theorem flip_one (z : Clock) : flip z 1 = z 1 := rfl
private theorem e_zero : e 0 = 1 := rfl
private theorem e_one : e 1 = 0 := rfl
private theorem base_zero (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 0 = if q then u+14 else 2-u := by cases q <;> rfl
private theorem base_one (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 1 = if q then (2:ℝ)⁻¹ * z 0 else (32:ℝ)⁻¹ * (-z 0) := by
  cases q <;> rfl
private theorem base_two (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 2 = if q then (2:ℝ)⁻¹ * z 1 else (32:ℝ)⁻¹ * z 1 := by
  cases q <;> rfl

private theorem base_mix (q : Bool) (u v : ℝ) (z w : Clock)
    (a b : ℝ) (hab : a+b=1) :
    Local.base q (a • u + b • v) (a • z + b • w) =
      a • Local.base q u z + b • Local.base q v w := by
  apply PiLp.ext
  intro i
  cases q <;> fin_cases i <;>
    simp [base_zero,base_one,base_two,smul_eq_mul] <;> ring_nf <;> linarith

private theorem step_mix (s : Formulas) (i : Fin 4) (x y : Model)
    (a b : ℝ) (hab : a+b=1) :
    ((s.step i (a • x + b • y)).1.1,(s.step i (a • x + b • y)).1.2.1) =
      (a • (s.step i x).1.1 + b • (s.step i y).1.1,
       a • (s.step i x).1.2.1 + b • (s.step i y).1.2.1) := by
  let f (i : Fin 4) (x : Model) : ℝ × Clock :=
    ![(1+s.rates.σ*x.1.1,s.rates.σ⁻¹ • (x.1.2.1-e)),
      (-s.rates.b*x.1.1, s.rates.σ⁻¹ • flip x.1.2.1),
      (-6-x.1.1, flip (x.1.2.1 - (16:ℝ) • e)),
      (s.rates.σ*x.1.1, s.rates.b⁻¹ • rot x.1.2.1)] i
  have hf (i : Fin 4) (z : Model) :
      ((s.step i z).1.1,(s.step i z).1.2.1) = f i z := by fin_cases i <;> rfl
  change _ = a • ((s.step i x).1.1,(s.step i x).1.2.1) +
    b • ((s.step i y).1.1,(s.step i y).1.2.1)
  rw [hf,hf,hf]
  apply Prod.ext
  · fin_cases i <;> simp [f,smul_eq_mul] <;> ring_nf <;> linarith
  · funext j
    fin_cases i <;> fin_cases j <;> simp [f,e_zero,e_one,rot,flip_zero,flip_one,smul_eq_mul] <;>
      ring_nf <;> linarith [congrArg (fun r : ℝ => r*s.rates.σ⁻¹) hab]

private theorem slab_convex (s : Formulas) (R : ℝ) (i : Fin 4) : Convex ℝ (slab s R i) := by
  intro x hx y hy a b ha hb hab
  have ht := step_mix s i x y a b hab
  rw [Prod.mk.injEq] at ht
  refine ⟨?_,?_,?_⟩
  · change Local.base (source i) (a • x.1.1 + b • y.1.1) (a • x.1.2.1 + b • y.1.2.1) ∈ _
    rw [base_mix _ _ _ _ _ a b hab]
    exact (strip_convex _) hx.1 hy.1 ha hb hab
  · unfold basePos
    rw [ht.1,ht.2,base_mix _ _ _ _ _ a b hab]
    exact (strip_convex _) hx.2.1 hy.2.1 ha hb hab
  · have hb' := convex_closedBall (0 : (ℝ × Y) × Y) R
    have h₁ : (x.1.2.2,x.2) ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hx.2.2
    have h₂ : (y.1.2.2,y.2) ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hy.2.2
    have h := hb' h₁ h₂ ha hb hab
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h

private def mid (i : Fin 4) : Model :=
  ((0, ![e,0,(16:ℝ) • e,0] i,0,0),0)

private theorem center_mem (s : Formulas) {R : ℝ} (hR : 0 < R) (i : Fin 4) :
    mid i ∈ inner s R i := by
  have hs := s.rates.hσ.ne'
  have hb := s.rates.hb.ne'
  refine ⟨tube_open ?_ ?_ ?_,tube_open ?_ ?_ ?_,?_⟩
  · fin_cases i <;> change _ ∈ interior (Icc _ _) <;>
      rw [interior_Icc] <;> norm_num [basePos,mid,source,base_zero]
  · fin_cases i <;> norm_num [basePos,mid,source,base_one,e_zero]
  · fin_cases i <;> norm_num [basePos,mid,source,base_two,e_one]
  · fin_cases i
    · change (2-(1+s.rates.σ*0)) ∈ interior (Icc (0:ℝ) 3)
      norm_num [interior_Icc]
    · change (2-(-s.rates.b*0)) ∈ interior (Icc (0:ℝ) 3)
      norm_num [interior_Icc]
    · change -6-(0:ℝ)+14 ∈ interior (Icc (4:ℝ) 16)
      norm_num [interior_Icc]
    · change s.rates.σ*0+14 ∈ interior (Icc (4:ℝ) 16)
      norm_num [interior_Icc]
  · fin_cases i
    · change |(32:ℝ)⁻¹ * (-(s.rates.σ⁻¹ * (e 0-e 0)))| < 1
      norm_num
    · change |(32:ℝ)⁻¹ * (-(s.rates.σ⁻¹ * (-0)))| < 1
      norm_num
    · change |(2:ℝ)⁻¹ * (-(16*e 0 - 16*e 0))| < 1
      norm_num
    · change |(2:ℝ)⁻¹ * (s.rates.b⁻¹ * rot 0 0)| < 1
      norm_num [rot]
  · fin_cases i
    · change |(32:ℝ)⁻¹ * (s.rates.σ⁻¹ * (e 1-e 1))| < 1
      norm_num
    · change |(32:ℝ)⁻¹ * (s.rates.σ⁻¹ * 0)| < 1
      norm_num
    · change |(2:ℝ)⁻¹ * (16*e 1 - 16*e 1)| < 1
      norm_num
    · change |(2:ℝ)⁻¹ * (s.rates.b⁻¹ * rot 0 1)| < 1
      norm_num [rot]
  · change ‖(0 : (ℝ × Y) × Y)‖ < R
    simpa using hR

private theorem slab_ud (s : Formulas) {R : ℝ} (hR : 0 < R) (i : Fin 4) :
    UniqueDiffOn ℝ (slab s R i) := by
  have h : inner s R i ⊆ slab s R i :=
    fun _ hx => ⟨interior_subset hx.1, interior_subset hx.2.1, hx.2.2.le⟩
  exact uniqueDiffOn_convex (slab_convex s R i)
    ⟨mid i, interior_maximal h (inner_open s R i) (center_mem s hR i)⟩

end ExponentCharts


namespace ExponentCharts

/-- Compatibility including the derivative for an elapsed time in arbitrary
source and target charts. -/
structure Lift (g : Global.Diff) (n : ℕ) (q j : Bool)
    (F : Model → Model) (x : Model) : Prop where
  lands : g^[n] (chart q x) = chart j (F x)
  diff : DifferentiableAt ℝ F x
  deriv : HasFDerivAt (recover j ∘ g^[n] ∘ chart q) (fderiv ℝ F x) x

namespace Lift
variable {g : Global.Diff} {n m : ℕ} {q j k : Bool} {F G : Model → Model}
    {x : Model}

theorem zero (g : Global.Diff) (q : Bool) (x : Model) : Lift g 0 q q id x := by
  refine ⟨rfl,differentiableAt_id,?_⟩
  have h : recover q ∘ g^[0] ∘ chart q = id := funext (recover_chart q)
  rw [h]
  exact differentiableAt_id.hasFDerivAt

theorem append (h : Lift g n q j F x) (h' : Lift g m j k G (F x)) :
    Lift g (n+m) q k (G ∘ F) x := by
  let T := recover j ∘ g^[n] ∘ chart q
  have he : T x = F x := by
    simp only [T,Function.comp_apply,h.lands,recover_chart]
  have hv : (recover k ∘ g^[n+m] ∘ chart q) =ᶠ[𝓝 x]
      (recover k ∘ g^[m] ∘ chart j) ∘ T := by
    have ha : Continuous (g^[n] ∘ chart q) :=
      (g.homeo.continuous.iterate n).comp (chart_cont q)
    have hn : (g^[n] ∘ chart q) x ∈ north := by
      rw [Function.comp_apply,h.lands]
      exact chart_north _ _
    filter_upwards [ha.continuousAt (open_north.mem_nhds hn)] with z hz
    change g^[n] (chart q z) ∈ north at hz
    simp only [T,Function.comp_apply,Nat.add_comm n m,Function.iterate_add_apply,chart_recover j hz]
  refine ⟨?_,h'.diff.comp x h.diff,?_⟩
  · rw [Nat.add_comm n m,Function.iterate_add_apply,h.lands]
    exact h'.lands
  · rw [fderiv_comp x h'.diff h.diff]
    apply hv.hasFDerivAt_iff.mpr
    have hg : HasFDerivAt (recover k ∘ g^[m] ∘ chart j) (fderiv ℝ G (F x)) (T x) := by
      rw [he]
      exact h'.deriv
    exact hg.comp x h.deriv
end Lift

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K) (p : Rect s)

theorem one (i : Fin 4) {x : Model} (hx : Stay R (source i) x)
    (hy : Stay R (target i) ((a.f p).step i x)) :
    Lift (a.member p).stage.map 1 (source i) (target i) ((a.f p).step i) x := by
  let g := (a.member p).stage.map
  let f := a.f p
  let A := slab f R i
  have hA : x ∈ A := ⟨hx.bounded.1,hy.bounded.1,hx.bounded.2⟩
  have he (z : Model) (hz : z ∈ A) :
      g (chart (source i) z) = chart (target i) (f.step i z) :=
    (a.member p).step i z ⟨hz.1,hz.2.2⟩ (on_collar a.base i z hz.1 hz.2.1)
  have hc : EqOn (localMap (source i) (target i) g) (f.step i) A := by
    intro z hz
    change recover _ (g (chart _ z)) = _
    rw [he z hz,recover_chart]
  have hn : g (chart (source i) x) ∈ north := by
    rw [he x hA]
    exact chart_north _ _
  have hj : Center.Joint (localMap (source i) (target i)) (g,x) := joint_chart _ _ _ _ hn
  have hg : DifferentiableAt ℝ (localMap (source i) (target i) g) x :=
    hj.smooth.self_of_nhds.differentiableAt (by decide)
  have hf : DifferentiableAt ℝ (f.step i) x :=
    (contMDiff_iff_contDiff.mp (f.step i).contMDiff).differentiable (by simp) x
  refine ⟨he x hA,hf,?_⟩
  have hu := slab_ud f (zero_lt_one.trans_le a.radius) i x hA
  have hd := hf.hasFDerivAt.hasFDerivWithinAt.congr hc (hc hA)
  have heq := (hg.fderivWithin hu).symm.trans (hd.fderivWithin hu)
  rw [← heq]
  exact hg.hasFDerivAt

theorem sequence (q : Bool) (n : ℕ) (x : Model)
    (hi : Entry R q x) (ho : Exit R q ((loop a.r q)^[n] x)) :
    Stay R q x ∧ Stay R q ((loop a.r q)^[n] x) ∧
    Lift (a.member p).stage.map n q q ((loop a.r q)^[n]) x := by
  induction n generalizing x with
  | zero => exact ⟨⟨hi,ho⟩,⟨hi,ho⟩,Lift.zero _ _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ho
    obtain ⟨hy,hz,hw⟩ := ih _ (hi.next a.small a.fast) ho
    have hx : Stay R q x := ⟨hi,hy.2.prev a.small a.fast⟩
    have ha : Lift (a.member p).stage.map 1 q q (loop a.r q) x := by
      cases q
      · exact one a p 1 hx hy
      · exact one a p 3 hx hy
    have har := ha.append hw
    rw [Nat.add_comm 1 n] at har
    exact ⟨hx,hz,har⟩

end ExponentCharts

namespace Family
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K) (p : Rect s)

def legReturn (n : ℕ) : Model → Model :=
  (loop a.r true)^[n+1] ∘ (a.f p).step 2 ∘ (loop a.r false)^[n+1] ∘ (a.f p).step 0

theorem passage_lift {n : ℕ} {x y : Model} (h : a.Passage p n x y) :
    ExponentCharts.Lift (a.member p).stage.map (Unfold.gap n) true true (a.legReturn p n) x := by
  obtain ⟨hx,hu,hv,hw,hy,he⟩ := h
  obtain ⟨u,v,hP⟩ := ExponentCharts.sequence a p false (n+1) _ hu hv
  rw [← he] at hy
  obtain ⟨w,_,hQ⟩ := ExponentCharts.sequence a p true (n+1) _ hw hy
  have hm := ExponentCharts.one a p 0 hx u
  have hs := ExponentCharts.one a p 2 v w
  have h' := ((hm.append hP).append hs).append hQ
  rw [show 1 + (n+1) + 1 + (n+1) = Unfold.gap n by unfold Unfold.gap; omega] at h'
  exact h'

theorem passage_fderiv {n : ℕ} {x y : Model} (h : a.Passage p n x y) :
    fderiv ℝ (a.legReturn p n) x =
    fderiv ℝ (recover true ∘ (a.member p).stage.map^[Unfold.gap n] ∘ chart true) x :=
  (a.passage_lift p h).deriv.fderiv.symm

#print axioms passage_fderiv
end Family
end Closing.Fold

