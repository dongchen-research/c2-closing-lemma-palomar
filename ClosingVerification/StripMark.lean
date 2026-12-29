module

public import ClosingVerification.StripEntrances
public import ClosingVerification.GlobalMarks

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The first link. Invert the mark with the Q scalar, the free Q
coordinates and the free P coordinates prescribed. Work on the same
moving charts as the actual periodic orbit through the marked set. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripMark
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global
open Filtration Carry StripOrbit StripPeriodic
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

def ends (Q P : Model) : Fold.Ends :=
  (Q.1.2.2.1,(Q.1.1,Q.2),P.1.2.1,P.1.2.2.2)

def pre (r : Rates) (x : Fold.Ends) : Model :=
  ((x.2.1.1,r.σ • x.2.2.1 + Local.e,x.1,r.lam • x.2.2.2),x.2.1.2)

theorem smooth_pre (r : Rates) : ContDiff ℝ 2 (pre r) := by
  unfold pre
  fun_prop

theorem smooth_ends : ContDiff ℝ 2 (fun z : Model × Model => ends z.1 z.2) := by
  unfold ends
  fun_prop

theorem pre_ends (f : Formulas) (x : Model) :
    pre f.rates (ends x (f.step 0 x)) = x := by
  change pre f.rates (ends x (f.rates.mark f.r f.ξ f.ζ x)) = x
  simp [pre,ends,Rates.mark,smul_inv_smul₀ f.rates.hσ.ne',smul_inv_smul₀ f.rates.hl.ne']

theorem ends_pre (f : Formulas) (u : Fold.Ends) :
    ends (pre f.rates u) (f.step 0 (pre f.rates u)) = u := by
  change ends _ (f.rates.mark f.r f.ξ f.ζ _) = _
  simp [pre,ends,Rates.mark,inv_smul_smul₀ f.rates.hσ.ne',inv_smul_smul₀ f.rates.hl.ne']

theorem pre_inj (f : Formulas) : Injective (pre f.rates) :=
  (show LeftInverse (fun x => ends x (f.step 0 x)) (pre f.rates) from ends_pre f).injective

def physical {f : Global.Diff} (C : Frame f) (g : Global.Diff) (x : Model) :=
  C.P g (localMap true false g ((C.Q g).symm x))

section Solve
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem local_mark (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (hQ : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm))
    (x : Model) (hx : x ∈ inner (form a p) R 0) :
    Joint (physical C) (nominal a p,x) ∧ physical C (nominal a p) x = (form a p).step 0 x := by
  have h := ((a.member p).local_step a.base 0 x hx).self_of_nhds
  change nominal a p (chart true x) = chart false _ at h
  have ho : nominal a p (chart true x) ∈ north := h.symm ▸ chart_north _ _
  have hh : Joint (localMap true false) (nominal a p,(C.Q (nominal a p)).symm x) := by
    rw [C.Q_id]
    exact joint_chart true false x (nominal a p) ho
  refine ⟨((hQ x).comp hh).comp (hP _),?_⟩
  simp only [physical,C.P_id,C.Q_id,Equiv.refl_symm,Equiv.refl_apply,localMap,comp_apply,h,
    recover_chart]

abbrev Map := Global.Diff → Model → Model

def replace (r : Rates) (F : Map) (g : Global.Diff) (x : Model) := pre r (ends x (F g x))

structure Solution where
  F : Map
  u : Map
  U : Set Model
  opens : IsOpen U
  regular : Saddle.RegularAt (nominal a p) F
  inverse : Saddle.RegularAt (nominal a p) u
  agrees : ∀ g z, z ∈ U → F g z = physical C g z
  reference : F (nominal a p) = (form a p).step 0
  identity : u (nominal a p) = id
  solves : ∀ᶠ g in 𝓝 (nominal a p),
    LeftInverse (u g) (replace a.r F g) ∧ RightInverse (u g) (replace a.r F g)

/-- The cutoff can cover both all periodic mark sources and any
extra compact subdomain of the mark. The solve has no period or depth
parameter and agrees with the actual mark on this common window. -/
theorem extend (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (hQ : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm))
    {L : Set Model} (hc : IsCompact L) (hi : L ⊆ inner (form a p) R 0) :
    ∃ e : Solution a p C, L ⊆ e.U := by
  let V := inner (form a p) R 0
  have ho : IsOpen V := inner_open _ _ _
  have hv : Convex ℝ V := inner_convex _ _ _
  let z := centerMark 0
  have h₀ : z ∈ V :=
    (marker_domain (s := form a p) a.small.σ (zero_lt_one.trans_le a.radius)
      (center_mem (r := 0) (s := form a p) a.r.hσ
        (by linarith [a.radius]) le_rfl (by norm_num))).1
  obtain ⟨U,hU,hsub,hcl,hc'⟩ := exists_open_between_and_isCompact_closure
    (hc.insert z) ho (insert_subset h₀ hi)
  obtain ⟨W,hW,hs,hw,hw'⟩ := exists_open_between_and_isCompact_closure hc' ho hcl
  obtain ⟨χ,hχ,hr,hχs,hχk⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    hW hc'.isClosed hs
  let π := fun x => (1-χ x) • z + χ x • x
  have hp : ContDiff ℝ 2 π :=
    ((contDiff_const.sub hχ).smul contDiff_const).add (hχ.smul contDiff_id)
  have hzero (x : Model) (hx : x ∉ W) : χ x = 0 := notMem_support.mp (by rwa [hχs])
  have hm (x : Model) : π x ∈ V := by
    by_cases hx : x ∈ W
    · have ht := hr (mem_range_self x)
      exact hv h₀ (hw (subset_closure hx)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    · simpa only [π,hzero x hx,sub_zero,one_smul,zero_smul,add_zero] using h₀
  let S := (form a p).step 0
  have hS : ContDiff ℝ 2 S :=
    (contMDiff_iff_contDiff.mp S.contMDiff).of_le (by simp)
  let D : Map := fun g x => χ x • (physical C g (π x) - S (π x))
  let F : Map := fun g x => S x + D g x
  have hD : Saddle.RegularAt (nominal a p) D := by
    have hF : Saddle.RegularAt (nominal a p) (fun g x => physical C g (π x)) :=
      fun x => (Joint.const (P := Global.Diff) (b := (nominal a p,x)) hp.contDiffAt).comp
        (local_mark a p C hP hQ _ (hm x)).1
    exact ((Saddle.RegularAt.const hχ).pair (hF.sub (Saddle.RegularAt.const (hS.comp hp)))).post
      (g := fun q : ℝ × Model => q.1 • q.2) (contDiff_fst.smul contDiff_snd)
  have hF : Saddle.RegularAt (nominal a p) F := (Saddle.RegularAt.const hS).add hD
  have hnom : F (nominal a p) = S := by
    funext x
    have he := (local_mark a p C hP hQ _ (hm x)).2
    simp [F,D,S,he]
  have hR : Saddle.RegularAt (nominal a p) (replace a.r F) :=
    (((Saddle.RegularAt.const contDiff_id).pair hF).post smooth_ends).post (smooth_pre a.r)
  have hR₀ : replace a.r F (nominal a p) = id := by
    funext x
    rw [replace,hnom]
    exact pre_ends (form a p) _
  have hK (g : Global.Diff) (x : Model) (hx : x ∉ closure W) : replace a.r F g x = x := by
    simp only [replace,F,D,hzero _ (fun h => hx (subset_closure h)),zero_smul,add_zero]
    exact pre_ends (form a p) _
  obtain ⟨u,hu,hid,hsol⟩ := StripDomain.inverse_uniform hw' hR hR₀ hK
  have hag (g : Global.Diff) (x : Model) (hx : x ∈ U) : F g x = physical C g x := by
    have h1 := (hχk _).mp (subset_closure hx)
    simp [F,D,π,h1]
  exact ⟨⟨F,u,U,hU,hF,hu,hag,hnom,hid,hsol⟩,fun _ hx => hsub (mem_insert_of_mem _ hx)⟩

#print axioms extend
end Solve


namespace Solution
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (u : Solution a p C)

def src (g : Global.Diff) (x : Fold.Ends) := u.u g (pre a.r x)

def dst (g : Global.Diff) (x : Fold.Ends) := u.F g (u.src g x)

theorem src_regular : Saddle.RegularAt (nominal a p) u.src := u.inverse.pre (smooth_pre a.r)

theorem dst_regular : Saddle.RegularAt (nominal a p) u.dst := u.regular.comp u.src_regular

theorem src_zero (x : Fold.Ends) : u.src (nominal a p) x = pre a.r x := by rw [src,u.identity]; rfl

theorem dst_zero (x : Fold.Ends) :
    u.dst (nominal a p) x =
      ((1+a.r.σ*x.2.1.1,x.2.2.1,s^4*(1-p.val.1)-(1+p.val.2)*x.1,x.2.2.2),
        a.r.lam • x.2.1.2) := by
  rw [dst,u.reference,u.src_zero]
  change a.r.mark (s^4) p.val.1 p.val.2 _ = _
  simp [pre,Rates.mark,inv_smul_smul₀ a.r.hσ.ne',inv_smul_smul₀ a.r.hl.ne']

theorem prescribe :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ x : Fold.Ends,
      ends (u.src g x) (u.dst g x) = x ∧
      (u.src g x ∈ u.U → u.dst g x = physical C g (u.src g x)) := by
  filter_upwards [u.solves] with g hg x
  exact ⟨pre_inj (form a p) (hg.2 (pre a.r x)),u.agrees g _⟩

theorem recover_mark :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ u.U, ∀ y, physical C g z = y →
      u.src g (ends z y) = z ∧ u.dst g (ends z y) = y := by
  filter_upwards [u.solves] with g hg z hz y hy
  have he := (u.agrees g z hz).trans hy
  have h : u.src g (ends z y) = z := by rw [← he]; exact hg.1 z
  exact ⟨h,by rw [dst,h,he]⟩

theorem genuine {L : Set Fold.Ends} (hL : IsCompact L)
    (hi : pre a.r '' L ⊆ u.U) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ x ∈ L,
      ends (u.src g x) (u.dst g x) = x ∧
      u.dst g x = physical C g (u.src g x) := by
  have hs : ∀ᶠ g in 𝓝 (nominal a p), ∀ x ∈ L, u.src g x ∈ u.U := by
    apply hL.eventually_forall_of_forall_eventually
    intro x hx
    have h : u.src (nominal a p) x ∈ u.U := by rw [u.src_zero]; exact hi (mem_image_of_mem _ hx)
    exact (u.src_regular x).value (u.opens.mem_nhds h)
  filter_upwards [u.prescribe,hs] with g hg h x hx
  exact ⟨(hg x).1,(hg x).2 (h x hx)⟩

#print axioms dst_regular
#print axioms recover_mark
#print axioms genuine
end Solution


section Coverage
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

def FromOrbit (g : Global.Diff) (y : M) : Prop :=
  ∃ root ∈ (a.member p).regions.O, ∃ vs,
    OrbitList (g : M → M) (a.member p).regions root vs ∧
    (∃ j : ℕ, g^[j] root = y) ∧ Marked (g : M → M) (a.member p).regions.side y

theorem from_retained {g : Global.Diff} {y root : M} {vs : List Visit} {i : ℕ} {v : Visit}
    (hx : root ∈ (a.member p).regions.O)
    (ho : OrbitList (g : M → M) (a.member p).regions root vs)
    (hv : Retained (g : M → M) (a.member p).regions i root y v) : FromOrbit a p g y :=
  ⟨root,hx,vs,ho,hv.2.2,hv.1.1.start⟩

def Covers (u : Solution a p C) : Prop :=
  marker a.r.σ R ⊆ u.U ∧ ∃ L : Set Model, IsCompact L ∧
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ y, FromOrbit a p g y →
      let X := C.Q g (recover true y)
      let Y := C.P g (recover false (g y))
      X ∈ L ∧ u.F g X = Y ∧ u.src g (ends X Y) = X ∧ u.dst g (ends X Y) = Y

theorem solve (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (hQ : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm)) :
    ∃ u : Solution a p C, Covers a p C u := by
  obtain ⟨A,hA,_,hi,hw⟩ := (a.member p).periodic_windows a.base
    (zero_lt_one.trans_le a.radius)
  have hc := marker_compact (s := form a p) a.small.σ (zero_lt_one.trans_le a.radius)
  have hd := marker_domain (s := form a p) a.small.σ (zero_lt_one.trans_le a.radius)
  obtain ⟨u,hu⟩ := extend a p C hP hQ ((hA 0).union hc)
    (union_subset (hi 0) (fun _ hx => (hd hx).1))
  have h₀ : A 0 ⊆ u.U := subset_union_left.trans hu
  obtain ⟨V,hV,hsub,hcl,hc'⟩ :=
    exists_open_between_and_isCompact_closure (hA 0) u.opens h₀
  have hstay : ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ A 0, C.Q g z ∈ V := by
    apply (hA 0).eventually_forall_of_forall_eventually
    intro z hz
    have h : C.Q (nominal a p) z ∈ V := by rw [C.Q_id]; exact hsub hz
    exact (C.Q_reg z).value (hV.mem_nhds h)
  refine ⟨u,subset_union_right.trans hu,closure V,hc',?_⟩
  filter_upwards [hw,hstay,u.recover_mark] with g hg hs ht y hy
  obtain ⟨root,hx,vs,ho,⟨j,rfl⟩,hj⟩ := hy
  obtain ⟨z,hz,he⟩ :=
    (hg root hx (elapsed vs) (elapsed_positive ho) ho.closed j 0 hj.1 hj.2).1
  change chart true z = g^[j] root at he
  rw [← he,recover_chart]
  have h₁ := subset_closure (hs z (interior_subset hz))
  have h₂ : physical C g (C.Q g z) = C.P g (recover false (g (chart true z))) := by
    rw [physical,Equiv.symm_apply_apply]
    rfl
  exact ⟨h₁,(u.agrees _ _ (hcl h₁)).trans h₂,ht _ (hcl h₁) _ h₂⟩

#print axioms solve
end Coverage


section First
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (u : Solution a p C) (P Q : Global.Diff → ℝ)

def zeroEnds (z : ℝ) : Fold.Ends := (z,0,0)

def Solution.initial (g : Global.Diff) (z : ℝ) :=
  1 - (u.dst g (zeroEnds (Q g*z))).1.2.2.1 / P g

theorem Solution.initial_nominal
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4) (z : ℝ) :
    u.initial P Q (nominal a p) z = z + Global.firstDisplacement (s^4) p.val z := by
  rw [Solution.initial,hp,hq,u.dst_zero]
  simp only [zeroEnds,Global.firstDisplacement]; ring

theorem Solution.initial_continuous (hp : P (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p)) (z : ℝ) :
    ContinuousAt (fun v : Global.Diff × ℝ => u.initial P Q v.1 v.2) (nominal a p,z) := by
  have hy : ContinuousAt (fun v : Global.Diff × ℝ => zeroEnds (Q v.1*v.2))
      (nominal a p,z) :=
    ((hcQ.comp (x := (nominal a p,z)) (f := Prod.fst) continuousAt_fst).mul continuousAt_snd).prodMk (continuousAt_const (y := ((0,0) : Fold.Left × Fold.Right)))
  have he : ContinuousAt (fun v : Global.Diff × ℝ => u.dst v.1 (zeroEnds (Q v.1*v.2)))
      (nominal a p,z) :=
    (u.dst_regular (zeroEnds (Q (nominal a p)*z))).value.comp (x := (nominal a p,z))
      (f := fun v : Global.Diff × ℝ => (v.1,zeroEnds (Q v.1*v.2))) (continuousAt_fst.prodMk hy)
  have h : P (nominal a p) ≠ 0 := by rw [hp]; exact pow_ne_zero 4 a.scale.pos.ne'
  exact continuousAt_const.sub
    (he.fst.snd.snd.fst.div (hcP.comp (x := (nominal a p,z)) (f := Prod.fst) continuousAt_fst) h)

#print axioms Solution.initial_nominal
#print axioms Solution.initial_continuous
end First


section Link
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {u : Solution a p C}

/-- Precisely the first conjunct of Fold.LinkBounds for the chart
readings and the initial scalar function F. -/
def Initial (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
    (C : Frame (nominal a p)) (P Q : Global.Diff → ℝ) (F : Global.Diff → ℝ → ℝ) : Prop :=
  ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ y v, Retained (g : M → M) (a.member p).regions 0 root y v →
      (readings C g).v y / Q g ∈ Tuning.intervals (s^4) →
      |(readings C g).t (g y) - P g*(1-F g ((readings C g).v y / Q g))| ≤ P g*s^4/1024

/-- Joint compactness at the nominal parameter suffices. The extra
affine term cancels exactly when the observed input is v/Q. Thus the
estimate only needs continuity of F on the four prescribed intervals. -/
theorem initial_of_continuous (hu : Covers a p C u)
    (P Q : Global.Diff → ℝ) (F : Global.Diff → ℝ → ℝ)
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p))
    (hn : ∀ z ∈ Tuning.intervals (s^4),
      F (nominal a p) z = z + Global.firstDisplacement (s^4) p.val z)
    (hc : ∀ z ∈ Tuning.intervals (s^4),
      ContinuousAt (fun v : Global.Diff × ℝ => F v.1 v.2) (nominal a p,z)) :
    Initial a p C P Q F := by
  obtain ⟨_,L,hL,hw⟩ := hu
  let B := fun (g : Global.Diff) (X : Model) (z : ℝ) =>
    |(u.F g X).1.2.2.1 - P g*(1-F g z) + (1+p.val.2)*(X.1.2.2.1 - Q g*z)|
  have h₀ (X : Model) (z : ℝ) (hz : z ∈ Tuning.intervals (s^4)) :
      B (nominal a p) X z = 0 := by
    unfold B
    rw [u.reference,hp,hq,hn z hz,Global.first_formula a.scale.pos]
    change |s^4*(1-p.val.1)-(1+p.val.2)*X.1.2.2.1 - _ + _| = 0
    exact abs_eq_zero.mpr (by ring)
  have h₁ : ∀ᶠ g in 𝓝 (nominal a p), ∀ w ∈ L ×ˢ Tuning.intervals (s^4),
      B g w.1 w.2 ≤ P g*s^4/1024 := by
    apply (hL.prod (Fold.compact_intervals _)).eventually_forall_of_forall_eventually
    rintro ⟨X,z⟩ ⟨_,hz⟩
    let w := (nominal a p,X,z)
    have hU : ContinuousAt (fun v : Global.Diff × Model × ℝ => u.F v.1 v.2.1) w :=
      (u.regular X).value.comp (x := w) (f := fun v : Global.Diff × Model × ℝ => (v.1,v.2.1))
        (continuousAt_fst.prodMk continuousAt_snd.fst)
    have hF : ContinuousAt (fun v : Global.Diff × Model × ℝ => F v.1 v.2.2) w :=
      (hc z hz).comp (x := w) (f := fun v : Global.Diff × Model × ℝ => (v.1,v.2.2))
        (continuousAt_fst.prodMk continuousAt_snd.snd)
    have hv : ContinuousAt (fun v : Global.Diff × Model × ℝ => B v.1 v.2.1 v.2.2) w :=
      ((hU.fst.snd.snd.fst.sub
        ((hcP.comp (x := w) (f := Prod.fst) continuousAt_fst).mul (continuousAt_const.sub hF))).add
        (continuousAt_const.mul (continuousAt_snd.fst.fst.snd.snd.fst.sub
          ((hcQ.comp (x := w) (f := Prod.fst) continuousAt_fst).mul continuousAt_snd.snd)))).abs
    have ht : ContinuousAt (fun v : Global.Diff × Model × ℝ => P v.1*s^4/1024) w :=
      ((hcP.comp (x := w) (f := Prod.fst) continuousAt_fst).mul continuousAt_const).div_const _
    have hm : B (nominal a p) X z < P (nominal a p)*s^4/1024 := by
      rw [h₀ X z hz,hp]
      have := a.scale.pos
      positivity
    exact (hv.eventually_lt ht hm).mono fun _ h => h.le
  filter_upwards [hw,h₁,Fold.rate_near a.scale.pos hq hcQ] with g hg ht hq' root hx vs ho y v hv hz
  obtain ⟨hX,he,_⟩ := hg y (from_retained a p hx ho hv)
  let z := (readings C g).v y / Q g
  have h := ht (C.Q g (recover true y),z) ⟨hX,hz⟩
  have he' : Q g*z = (C.Q g (recover true y)).1.2.2.1 := mul_div_cancel₀ _ hq'.1.ne'
  dsimp only [B] at h
  rw [he,he',sub_self,mul_zero,add_zero] at h
  exact h

theorem Covers.initial (hu : Covers a p C u) (P Q : Global.Diff → ℝ)
    (hp : P (nominal a p) = s^4) (hq : Q (nominal a p) = s^4)
    (hcP : ContinuousAt P (nominal a p)) (hcQ : ContinuousAt Q (nominal a p)) :
    Initial a p C P Q (u.initial P Q) :=
  initial_of_continuous hu P Q _ hp hq hcP hcQ
    (fun z _ => u.initial_nominal P Q hp hq z)
    (fun z _ => u.initial_continuous P Q hp hcP hcQ z)

#print axioms initial_of_continuous
#print axioms Covers.initial
end Link

end Closing.StripMark
