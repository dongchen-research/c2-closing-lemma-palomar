module

public import ClosingVerification.StripTerminal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The mark clocks on actual retained orbit segments. The tolerance
is fixed before the strong rate and applies to both ends, also when
the segment passes through the initial cut of the orbit list. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripPeriodic
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global
open Filtration Carry StripOrbit
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

section Mark
variable {m ε R : ℝ}

/-- A common estimate for the scalar clock at the image of a mark
and the Euclidean plane clock at its source. -/
theorem nominal_mark (f : Formulas) (hm : ReadBound Fold.box m)
    (h : f.rates.σ*m < ε) {x : Model} (hx : x ∈ inner f R 0) :
    |(f.step 0 x).1.1-1| < ε ∧ ‖zRead x.1.2.1 - zRead Local.e‖ < ε := by
  have hp := (hm _ _ (interior_subset hx.1)).1
  have hq := (hm _ _ (interior_subset hx.2.1)).2
  constructor
  · change |1+f.rates.σ*x.1.1-1| < ε
    rw [add_sub_cancel_left,abs_mul,abs_of_pos f.rates.hσ]
    exact (mul_le_mul_of_nonneg_left hp f.rates.hσ.le).trans_lt h
  · have he : zRead x.1.2.1 - zRead Local.e =
        f.rates.σ • zRead (f.step 0 x).1.2.1 := by
      change zRead (x.1.2.1-Local.e) =
        zRead (f.rates.σ • f.rates.σ⁻¹ • (x.1.2.1-Local.e))
      rw [smul_inv_smul₀ f.rates.hσ.ne']
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos f.rates.hσ]
    exact (mul_le_mul_of_nonneg_left hq f.rates.hσ.le).trans_lt h

private theorem move_open {f : Global.Diff} {T : Global.Diff → Model ≃ Model}
    (h : Saddle.RegularAt f (fun g => ⇑(T g))) (hi : T f = Equiv.refl _)
    {S L : Set Model} (hs : IsCompact S) (ho : IsOpen L) (hh : S ⊆ L) :
    ∀ᶠ g : Global.Diff in 𝓝 f, ∀ x ∈ S, T g x ∈ L := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  have h₀ : T f x ∈ L := by rw [hi]; exact hh hx
  exact (h x).value (ho.mem_nhds h₀)

def MarkClocks {f : Global.Diff} (C : Frame f) (g : Global.Diff) (D : Regions M)
    (root : M) (ε : ℝ) : Prop :=
  ∀ j : ℕ, let x := g^[j] root
  Marked (g : M → M) D.side x →
    |(C.P g (recover false (g x))).1.1-1| ≤ ε ∧
    ‖zRead (C.Q g (recover true x)).1.2.1 - zRead Local.e‖ ≤ ε

variable {Δ b s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem periodic_marks (hm : ReadBound Fold.box m) (hs : σ*m < ε)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    MarkClocks C g (a.member p).regions root ε := by
  obtain ⟨A,hA,_,hi,hw⟩ := (a.member p).periodic_windows a.base
    (zero_lt_one.trans_le a.radius)
  have hσ : (form a p).rates.σ*m < ε := by
    change a.r.σ*m < ε
    rwa [a.transverse]
  let L : Set Model := {x | |x.1.1-1| < ε}
  let U : Set Model := {x | ‖zRead x.1.2.1 - zRead Local.e‖ < ε}
  have hoL : IsOpen L := isOpen_lt (by fun_prop) continuous_const
  have hz : Continuous (fun x : Model => zRead x.1.2.1) := cont_z.comp (by fun_prop)
  have hoU : IsOpen U := isOpen_lt (hz.sub continuous_const).norm continuous_const
  have ht : (form a p).step 0 '' A 0 ⊆ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact (nominal_mark _ hm hσ (hi 0 hx)).1
  have hu : A 0 ⊆ U := fun _ hx => (nominal_mark _ hm hσ (hi 0 hx)).2
  have h₁ := move_open (T := C.P) hP C.P_id ((hA 0).image ((form a p).step 0).continuous) hoL ht
  have h₂ := move_open (T := C.Q) C.Q_reg C.Q_id (hA 0) hoU hu
  filter_upwards [hw,h₁,h₂] with g hg hp hq root hx vs ho j
  intro y hm'
  obtain ⟨⟨x,hx',he⟩,⟨z,hz',hf⟩⟩ :=
    hg root hx (elapsed vs) (elapsed_positive ho) ho.closed j 0 hm'.1 hm'.2
  change chart true x = y at he
  change chart false z = g y at hf
  constructor
  · rw [← hf,recover_chart]
    exact le_of_lt (hp z (image_mono interior_subset hz'))
  · rw [← he,recover_chart]
    exact le_of_lt (hq x (interior_subset hx'))

#print axioms nominal_mark
#print axioms periodic_marks
end Mark


section Ranges
variable {R H : ℝ}

def BoxRadius (R H : ℝ) : Prop :=
  ∀ q x, Bounded Fold.box R q x → x ∈ ball (0 : Model) H

theorem box_radius (R : ℝ) : ∃ H : ℝ, 1 ≤ H ∧ BoxRadius R H := by
  obtain ⟨m,hm⟩ := read_bound Fold.box
  refine ⟨1+max |m| |R|,by have := le_max_left |m| |R|; linarith [abs_nonneg m],?_⟩
  intro q x hx
  obtain ⟨hy,hz⟩ := hm q x hx.1
  obtain ⟨ht,hw,hl⟩ := hx.sizes
  have ha : m < 1 + max |m| |R| := by linarith [le_abs_self m,le_max_left |m| |R|]
  have hb : R < 1 + max |m| |R| := by linarith [le_abs_self R,le_max_right |m| |R|]
  rw [mem_ball,dist_zero_right]
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  exact ⟨⟨hy.trans_lt ha,((EuclideanClock.sup_le _).trans hz).trans_lt ha,
    ht.trans_lt hb,hw.trans_lt hb⟩,hl.trans_lt hb⟩

/-- Every point is bounded in its moving source chart, including
both switch endpoints, with no dependence on any rate. -/
def OrbitRanges {f : Global.Diff} (C : Frame f) (g : Global.Diff) (D : Regions M)
    (root : M) (H : ℝ) : Prop :=
  ∀ j : ℕ, let x := g^[j] root
  (D.side x = false → ‖C.P g (recover false x)‖ ≤ H) ∧
    (D.side x = true → ‖C.Q g (recover true x)‖ ≤ H)

variable {Δ b s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem periodic_ranges (hb : BoxRadius R H)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    OrbitRanges C g (a.member p).regions root H := by
  obtain ⟨A,hA,_,hi,hw⟩ := (a.member p).periodic_windows a.base
    (zero_lt_one.trans_le a.radius)
  have h₁ := move_open (T := C.P) hP C.P_id (bounded_compact Fold.box R false)
    isOpen_ball (hb false)
  have h₂ := move_open (T := C.Q) C.Q_reg C.Q_id (bounded_compact Fold.box R true)
    isOpen_ball (hb true)
  filter_upwards [hw,h₁,h₂] with g hg hp hq root hx vs ho j
  let y := g^[j] root
  have hy (i : Fin 4) (hs : (a.member p).regions.side y = source i)
      (ht : (a.member p).regions.side (g y) = target i) :
      Bounded Fold.box R (source i) (recover (source i) y) := by
    obtain ⟨x,hx',he⟩ :=
      (hg root hx (elapsed vs) (elapsed_positive ho) ho.closed j i hs ht).1
    change chart (source i) x = y at he
    rw [← he,recover_chart]
    have h := hi i (interior_subset hx')
    exact ⟨interior_subset h.1,h.2.2.le⟩
  constructor
  · intro hs
    have h : Bounded Fold.box R false (recover false y) := by
      cases ht : (a.member p).regions.side (g y)
      · exact hy 1 hs ht
      · exact hy 2 hs ht
    exact le_of_lt (by simpa only [mem_ball,dist_zero_right] using hp _ h :
      ‖C.P g (recover false y)‖ < H)
  · intro hs
    have h : Bounded Fold.box R true (recover true y) := by
      cases ht : (a.member p).regions.side (g y)
      · exact hy 0 hs ht
      · exact hy 3 hs ht
    exact le_of_lt (by simpa only [mem_ball,dist_zero_right] using hq _ h :
      ‖C.Q g (recover true y)‖ < H)

#print axioms box_radius
#print axioms periodic_ranges
end Ranges


section Visits
variable {H ε : ℝ} {f g : Global.Diff} {C : Frame f} {D : Regions M} {i : ℕ}
  {root x : M} {v : Visit}

structure VisitBounds (C : Frame f) (g : Global.Diff) (H ε : ℝ)
    (x : M) (v : Visit) : Prop where
  one : |(pPath C g x 0).1.1 - 1| ≤ ε
  unit : ‖zRead (qPath C g x v 0).1.2.1 - zRead Local.e‖ ≤ ε
  p : ∀ j ≤ v.1, ‖pPath C g x j‖ ≤ H
  q : ∀ j ≤ v.2, ‖qPath C g x v j‖ ≤ H

theorem VisitBounds.at_switch (h : VisitBounds C g H ε x v) :
    ‖pPath C g x v.1‖ ≤ H ∧ ‖qPath C g x v v.2‖ ≤ H :=
  ⟨h.p _ le_rfl,h.q _ le_rfl⟩

/-- Both marks are actual iterates of the same root. The index for
the second mark need not be less than the original period. -/
theorem visit_bounds (h : MarkClocks C g D root ε) (hr : OrbitRanges C g D root H)
    (hv : Retained (g : M → M) D i root x v) : VisitBounds C g H ε x v := by
  obtain ⟨⟨hs,_⟩,_,n,hn⟩ := hv
  have h₁ : MarkClocks C g D x ε := by
    intro j
    have hu := h (j+n)
    rw [iterate_add_apply,hn] at hu
    exact hu
  have h₂ : OrbitRanges C g D x H := by
    intro j
    have hu := hr (j+n)
    rw [iterate_add_apply,hn] at hu
    exact hu
  refine ⟨(h₁ 0 hs.start).1,(h₁ (duration v) hs.finish).2,?_,?_⟩
  · intro j hj
    exact (h₂ (j+1)).1 (hs.p j hj)
  · intro j hj
    have ht : D.side (g^[duration v-j] x) = true := by
      rw [show duration v-j = v.1+2+(v.2-j) by unfold duration; omega]
      exact hs.q _ (by omega)
    exact (h₂ (duration v-j)).2 ht

def Entrances {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
    (C : Frame (nominal a p)) (H ε : ℝ) : Prop :=
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i x v, Retained (g : M → M) (a.member p).regions i root x v →
      VisitBounds C g H ε x v

theorem entrances_of_rate {Δ b R s σ l δ m : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))
    (hb : BoxRadius R H) (hm : ReadBound Fold.box m) (hs : σ*m < ε)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) :
    Entrances a p C H ε := by
  filter_upwards [periodic_marks a p C hm hs hP,periodic_ranges a p C hb hP]
    with g hg hr y hy vs ho j z w hw
  exact visit_bounds (hg y hy vs ho) (hr y hy vs ho) hw

/-- H is chosen from the fixed box alone. The threshold for σ can
depend on the required accuracy, but is chosen before the frame. -/
theorem all_entrances (R : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∀ {Δ b s l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
      (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p)),
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) → Entrances a p C H ε := by
  obtain ⟨H,hH,hb⟩ := box_radius R
  obtain ⟨m,hm⟩ := read_bound Fold.box
  refine ⟨H,hH,?_⟩
  intro ε hε
  have ht : Tendsto (fun σ : ℝ => σ*m) (𝓝[>] 0) (𝓝 ((0:ℝ)*m)) :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
  filter_upwards [ht (Iio_mem_nhds (by simpa only [zero_mul] using hε : (0:ℝ)*m < ε))]
    with σ hs
  intro Δ b s l δ K d a p C hP
  exact entrances_of_rate a p C hb hm hs hP

#print axioms visit_bounds
#print axioms all_entrances
end Visits


section Clock
open Finset
variable {ε H β γ : ℝ} {f g : Global.Diff} {C : Frame f} {x : M} {v : Visit}

/-- Use half of the error budget at the two actual marks and half
on the accumulated step errors. -/
theorem VisitBounds.clock_steps (h : VisitBounds C g H (ε/2) x v)
    (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) (w u : Closing.Passage.Seq) {η ξ : ℝ}
    (he : 0 ≤ η) (hd : 0 ≤ ξ)
    (hp : η/β * (∑ j ∈ range v.1, w j) ≤ ε/2)
    (hq : ξ/γ * (∑ j ∈ range v.2, u j) ≤ ε/2)
    (hp' : ∀ j < v.1,
      |(pPath C g x (j+1)).1.1 - (-β)*(pPath C g x j).1.1| ≤ η*β^j*w j)
    (hq' : ∀ j < v.2, ‖zRead (qPath C g x v (j+1)).1.2.1 -
      (-γ) • O (zRead (qPath C g x v j).1.2.1)‖ ≤ ξ*γ^j*u j) :
    ClockSteps (pPath C g x) (qPath C g x v) β γ ε v.1 v.2 :=
  ⟨O,w,u,η,ξ,he,hd,(add_le_add h.one hp).trans_eq (add_halves ε),
    (add_le_add h.unit hq).trans_eq (add_halves ε),hp',hq'⟩

#print axioms VisitBounds.clock_steps
end Clock

end Closing.StripPeriodic
