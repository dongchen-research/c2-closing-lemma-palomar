module

public import ClosingVerification.StripObservedSeed

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Quantitative recovery of the actual normalized mixed variable.
The oval witness is chosen with the prescribed phase of the seed. -/
noncomputable section
namespace Closing.StripObserved
open Filter Set Topology Function Metric
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global Local.Split
open StripPeriodic StripDomain StripOrbit StripGate Filtration Carry CarryTrace DigitsReal
set_option maxHeartbeats 1800000

section Low
variable {Δ s E L R A B U V p q : ℝ} {d : Switch.Data Δ}
    {z : Angular.Direction} {x : Concrete.V}

structure Trial (d : Switch.Data Δ) (s E U V p q : ℝ) (z : Angular.Direction)
    (x : Concrete.V) : Prop where
  clock : |x.1-1| ≤ E*s^9
  plane : ‖x.2.1-zRead z.val‖ ≤ E*s^9
  residual : ‖Global.equations d x‖ ≤ E*s^9*(1+‖x‖+‖x‖^2)
  read : ‖(p-s^5*U,q-s^5*V) - Closing.Gate.read (s^4) x‖ ≤ E*s^9

theorem Trial.scalar (h : Trial d s E U V p q z x) :
    let w := Sample.inputs x
    |(1-s^4)*(Local.X₀ w+s^4*Local.X₁ w)+s^5*U-p| ≤ 2*E*s^9 := by
  have hh := (norm_fst_le _).trans h.read
  change |p-s^5*U-(1-(x.1-(1-s^4)*(Local.X₀ (Sample.inputs x)+s^4*Local.X₁ (Sample.inputs x))))| ≤ _
    at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh, abs_le.mp h.clock]

def lifted (d : Switch.Data Δ) (z : Angular.Direction) (j : Fin 3) (e : Fin 4) (u : Oval.Plane) :
    Angular.V := (1,z.val,Sample.pack (Oval.point d.τ d.ρ (z.val 0) (z.val 1) (j,e) u))

theorem fixed_phase (d : Switch.Data Δ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (r : ℝ) (x : Concrete.V) (z : Angular.Direction) (η : ℝ),
      0 ≤ r → r ≤ 1/2 → ‖x‖ ≤ R → |x.1-1| ≤ η → ‖x.2.1-zRead z.val‖ ≤ η →
      ‖Global.equations d x‖ ≤ η → L*η < 1 →
      ∃ j e, ∃ y ∈ Oval.component d.τ (j,e),
        ‖Sample.inputs x-lifted d z j e y‖ ≤ L*η ∧
        ‖Closing.Gate.read r x-Closing.Gate.model r j e y‖ ≤ L*η := by
  obtain ⟨A,hA,ha⟩ := Closing.Gate.close_to_oval d.geom (Sample.smooth_quad d.B d.e) hR
  obtain ⟨J,hj⟩ := Closing.Gate.read_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:ℝ × Concrete.V) (R+1)) (isCompact_closedBall _ _)
  let L := (1+J+‖Sample.inputs‖ : ℝ)*A
  have h₀ := zero_lt_one.trans_le hA
  have h₁ : A ≤ L := by
    unfold L
    linarith [mul_nonneg J.coe_nonneg h₀.le,mul_nonneg (norm_nonneg Sample.inputs) h₀.le]
  refine ⟨L,hA.trans h₁,?_⟩
  intro r x z η hr hr' hx hy hz hg he
  have hη : 0 ≤ η := (norm_nonneg _).trans hg
  obtain ⟨⟨j,e⟩,y,hm,hd⟩ := ha x _ η hx (Sample.unit z) hy hz hg
    ((mul_le_mul_of_nonneg_right h₁ hη).trans_lt he)
  let q : Concrete.V := (1,zRead z.val,Geometry.param d.τ d.ρ (zRead z.val) (j,e) y)
  change ‖x-q‖ ≤ A*η at hd
  have hq : ‖q‖ ≤ R+1 := by
    have h := norm_sub_le x (x-q)
    rw [sub_sub_cancel] at h
    linarith [mul_le_mul_of_nonneg_right h₁ hη]
  have hball (u : Concrete.V) (hu : ‖u‖ ≤ R+1) : (r,u) ∈ closedBall (0:ℝ × Concrete.V) (R+1) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hr]
    exact max_le (by linarith) hu
  have hb := hj.dist_le_mul _ (hball x (by linarith)) _ (hball q hq)
  rw [dist_eq_norm,Prod.dist_eq] at hb
  simp only [dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)] at hb
  have hh : Closing.Gate.read r q = Closing.Gate.model r j e y := by
    have ht := physical_oval hr' d.geom j e z y hm
    exact Prod.ext ht.2.1 ht.2.2
  have hJ := J.coe_nonneg
  have hh₀ : ‖Sample.inputs‖*A ≤ L := by
    unfold L
    linarith [mul_nonneg hJ h₀.le]
  have hh₁ : (J:ℝ)*A ≤ L := by
    unfold L
    linarith [mul_nonneg (norm_nonneg Sample.inputs) h₀.le]
  refine ⟨j,e,y,hm,?_,?_⟩
  · change ‖Sample.inputs x-Sample.inputs q‖ ≤ _
    rw [← map_sub]
    exact ((Sample.inputs.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hh₀ hη)
  · rw [← hh]
    exact (hb.trans (mul_le_mul_of_nonneg_left hd hJ)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hh₁ hη)


variable {u v C : ℝ}

def Selected (d : Switch.Data Δ) (s C U V u v : ℝ) (z : Angular.Direction) (x : Concrete.V) : Prop :=
  ∃ j e, ∃ y ∈ Oval.component d.τ (j,e), ∃ a b : ℝ,
    u = cell (s^4) j.castSucc a ∧ v = cell (s^4) j.succ b ∧
    ‖Sample.inputs x-lifted d z j e y‖ ≤ C*s^9 ∧ LowError s C U V j e y a b

private theorem selected_of_error {x y : ℝ} {P : Concrete.V} {Z : Angular.Direction} (hs : 0 < s) {j : Fin 3} {e : Fin 4} {z : Oval.Plane}
    (hz : z ∈ Oval.component d.τ (j,e))
    (hwit : ‖Sample.inputs P-lifted d Z j e z‖ ≤ C*s^9)
    (he : ‖(x-s^5*U,y-s^5*V) - Closing.Gate.model (s^4) j e z‖ ≤ C*s^9) :
    Selected d s C U V x y Z P := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) (by positivity : 0 < s^9)
  let w (i : Fin 4) (t : ℝ) := (t-(1-s^4)*digit i)/(s^4*width i)
  have hw (i : Fin 4) : 0 < width i := zero_lt_one.trans_le (wid i).1
  have hcell (i : Fin 4) (t : ℝ) : t = cell (s^4) i (w i t) := by
    unfold cell w
    rw [mul_div_cancel₀ _ (mul_pos (pow_pos hs 4) (hw i)).ne',add_sub_cancel]
  have bound (i : Fin 4) (t u : ℝ) (h : |(s^4*width i)*(t-u)| ≤ C*s^9) :
      |t-u| ≤ C*s^5 := by
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hs 4) (hw i))
    rw [abs_mul,abs_of_pos (mul_pos (pow_pos hs 4) (hw i))] at h
    refine h.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (wid i).1 (show 0 ≤ C*s^9 by positivity)]
  rw [Prod.norm_def] at he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Closing.Gate.model] at h₁ h₂
  refine ⟨j,e,z,hz,_,_,hcell j.castSucc x,hcell j.succ y,hwit,?_,?_⟩
  · apply bound j.castSucc
    convert h₁ using 2
    unfold w
    have := hw j.castSucc
    field_simp
    ring
  · apply bound j.succ
    convert h₂ using 2
    unfold w
    have := hw j.succ
    field_simp
    ring

theorem Selected.label {x y : ℝ} {P : Concrete.V} {Z : Angular.Direction} (h : Margins Δ s B C) (hu : |U| ≤ B) (hv : |V| ≤ B)
    {j : Fin 3} {e : Fin 4} (hn : Near (observe (s^4) x) (j.castSucc,e))
    (he : Selected d s C U V x y Z P) :
    ∃ z ∈ Oval.component d.τ (j,e),
      ‖Sample.inputs P-lifted d Z j e z‖ ≤ C*s^9 ∧
      LowError s C U V j e z (observe (s^4) x).2 (observe (s^4) y).2 := by
  obtain ⟨k,l,z,hz,a,b,rfl,rfl,hwit,hh⟩ := he
  obtain ⟨h₁,h₂⟩ := hh.near h hu hv hz
  have hb₁ : |a| ≤ 3 := by linarith [bounded h.angle h₁]
  have hb₂ : |b| ≤ 3 := by linarith [bounded h.angle h₂]
  have hr := pow_pos h.pos 4
  rw [observe_cell hr h.size hb₁] at hn ⊢
  rw [observe_cell hr h.size hb₂]
  have ht : Near (cell (s^4) k.castSucc a,a) (k.castSucc,l) :=
    ⟨(cell_near hr h.size hb₁ _).trans (by norm_num),h₁.trans (by linarith [h.angle])⟩
  have hid := same_label ht hn (by simp [Link])
  have hk : k = j := Fin.ext (congrArg (fun z : Fin 4 => z.val) (Prod.mk.inj hid).1)
  have hl : l = e := (Prod.mk.inj hid).2
  subst k l
  exact ⟨z,hz,hwit,hh⟩


/-- Uniformity in s, the visit length, the phase, the shift and the
perturbation. In particular no hidden-coordinate bound is assumed. -/
theorem selection (d : Switch.Data Δ) {E : ℝ} (hE : 0 < E) :
    ∃ L R : ℝ, 1 ≤ R ∧ 2*E ≤ L ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ {U V p q : ℝ} {z : Angular.Direction} {x : Concrete.V},
      Trial d s E U V p q z x → ‖Sample.inputs x‖ ≤ R ∧ Selected d s L U V p q z x := by
  have hcont := (Sample.smooth_quad d.B d.e).continuous
  obtain ⟨η,R,hη,hR,habs⟩ := Closing.Gate.absorb d.geom hcont zero_le_one
  obtain ⟨C,hC,hrd⟩ := fixed_phase d hR
  let M := 1+R+R^2
  have hR0 := zero_lt_one.trans_le hR
  have hC0 := zero_lt_one.trans_le hC
  have hm : 1 ≤ M := by unfold M; linarith [sq_nonneg R]
  have hm' := zero_lt_one.trans_le hm
  let L := E+C*E*M
  refine ⟨L,max 1 (‖Sample.inputs‖*R),le_max_left _ _,?_,?_⟩
  · unfold L
    linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hC hm) hE.le]
  have small (f : ℝ → ℝ) (h : Continuous f) (t : ℝ) (ht : f 0 < t) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s < t :=
    (h.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    small (fun s => s^4) (by fun_prop) (1/2) (by norm_num),
    small (fun s => E*s^9) (by fun_prop) 1 (by norm_num),
    small (fun s => E*s^9) (by fun_prop) η (by simpa using hη),
    small (fun s => C*(E*s^9*M)) (by fun_prop) 1 (by norm_num)] with s hs hs' h1 h2 hc
  change 0 < s at hs
  intro U V p q z x h
  have hx : ‖x‖ ≤ R := by
    apply habs x
    · rw [abs_le];constructor <;> linarith [abs_le.mp h.clock]
    · linarith only [Sample.unit z,h1,h.plane,norm_le_norm_sub_add x.2.1 (zRead z.val),
        show ‖zRead z.val‖ = 1 from Sample.unit z]
    · refine h.residual.trans ?_
      rw [mul_add (E*s^9) (1+‖x‖) _]
      exact add_le_add (mul_le_mul_of_nonneg_right h1.le (by positivity))
        (mul_le_mul_of_nonneg_right h2.le (by positivity))
  have he : ‖Global.equations d x‖ ≤ E*s^9*M :=
    h.residual.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hx)
      (pow_le_pow_left₀ (norm_nonneg _) hx _)) (by positivity))
  have hm₁ : E*s^9 ≤ E*s^9*M := le_mul_of_one_le_right (by positivity) hm
  obtain ⟨j,e,y,hy,hy₁,hy₂⟩ := hrd (s^4) x z _ (by positivity) hs'.le hx
    (h.clock.trans hm₁) (h.plane.trans hm₁) he hc
  refine ⟨((Sample.inputs.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))).trans
    (le_max_right _ _),selected_of_error hs hy (hy₁.trans ?_) ?_⟩
  · unfold L
    linarith only [show 0 < E*s^9 by positivity]
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (Closing.Gate.read (s^4) x) _).trans
      ((add_le_add h.read hy₂).trans_eq (by unfold L;ring))

#print axioms selection
#print axioms Selected.label
end Low


section Aux
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}

/-- A normalized auxiliary point is close to the fixed linear map.
Both auxiliary arguments are evaluated in the very same extension. -/
theorem aux_error (e : Extension a p C) {T : ℝ} (hT : 1 ≤ T) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ (o w : Angular.V) (y : Angular.Y) (h : ℝ),
      ‖o‖ ≤ 1 → ‖w‖ ≤ T → ‖y‖ ≤ |h| → h ≠ 0 → |h| ≤ 1 →
      ‖h⁻¹ • (e.aux g (o+h • w,y)-e.aux g (o,0))-auxMap (s^4) w‖ ≤ s^9 := by
  have hs := a.scale.pos
  have ht := zero_lt_one.trans_le hT
  let F := fun (g : Global.Diff) (x : Angular.V × Angular.Y) =>
    e.aux g x - e.aux (nominal a p) x
  have hreg : Saddle.RegularAt (nominal a p) F := by
    refine e.aux_regular.sub (Saddle.RegularAt.const ?_)
    exact contDiff_iff_contDiffAt.mpr (fun x => (e.aux_regular x).smooth.self_of_nhds)
  have hzero : F (nominal a p) = 0 := by funext x; exact sub_self _
  have hb : ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ closedBall (0 : Angular.V × Angular.Y) (1+T),
      ContDiffAt ℝ 2 (F g) z ∧ ‖fderiv ℝ (F g) z‖ < s^9/T := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have hz : ‖fderiv ℝ (F (nominal a p)) z‖ < s^9/T := by rw [hzero]; simp; positivity
    exact (hreg z).smooth.and ((hreg z).first.norm.eventually (gt_mem_nhds hz))
  filter_upwards [hb] with g hg o w y h ho hw hy hh hh'
  have h₁ : (o,(0:Angular.Y)) ∈ closedBall (0:Angular.V × Angular.Y) (1+T) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero];exact max_le (by linarith) (by linarith)
  have hw' : ‖h • w‖ ≤ |h| * T := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have h₂ : (o+h • w,y) ∈ closedBall (0:Angular.V × Angular.Y) (1+T) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ((norm_add_le _ _).trans (by linarith [mul_le_of_le_one_left ht.le hh']))
      (by linarith)
  have hh₀ := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => first_diff (hg z hz).1) (fun z hz => (hg z hz).2.le) h₁ h₂
  have he : ‖(o+h • w,y)-(o,(0:Angular.Y))‖ ≤ |h| * T := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,sub_zero]
    exact max_le hw' (hy.trans (le_mul_of_one_le_right (abs_nonneg _) hT))
  have hv := hh₀.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hdiff : F g (o+h • w,y)-F g (o,0) =
      e.aux g (o+h • w,y)-e.aux g (o,0)-h • auxMap (s^4) w := by
    simp only [F,e.aux_reference,aux_linear]
    change _ = _ - h • auxLinear (s^4) w
    abel
  rw [hdiff] at hv
  rw [show h⁻¹ • (e.aux g (o+h • w,y)-e.aux g (o,0))-auxMap (s^4) w =
      h⁻¹ • (e.aux g (o+h • w,y)-e.aux g (o,0)-h • auxMap (s^4) w)
      by symm;rw [smul_sub,inv_smul_smul₀ hh],norm_smul,Real.norm_eq_abs,abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr hh)]
  exact hv.trans_eq (by field_simp)
#print axioms aux_error
end Aux


section Matched
variable {Δ b s F E D L β γ A B U V : ℝ} {d : Switch.Data Δ}
   {i : ℕ} {P Q : ℕ → Model} {x : Concrete.V} {z : Angular.Direction}

structure PhysicalAt (d : Switch.Data Δ) (s E β : ℝ) (k : ℕ) (o : Angular.U)
    (P Q : Model) (x : Concrete.V) : Prop where
  first : P.1.1 = (-β)^k*x.1
  second : zRead Q.1.2.1 = (-β)^k • x.2.1
  data : pair P Q = switchPair (s^4) (axis o + (-β)^k • Sample.inputs x)
  residual : ‖Global.equations d x‖ ≤ E*s^9*(1+‖x‖+‖x‖^2)

theorem trial (h : Budget d b s F E D L) (hr : RatesAt s b Δ D β γ A B)
    (hstep : PassageSteps P Q β γ A B D (s^9) (i+1) (i+1))
    (hρ : |(γ/β)^(i+1)-1| ≤ s^9)
    (hU : |U| ≤ 1) (hV : |V| ≤ 1) {o : Angular.U}
    (hshift : ((-β)^(i+1))⁻¹ • Center.observe (s^4) (axis o) = s^5 • (U,V))
    (hraw : PhysicalAt d s E β (i+1) o (P (i+1)) (Q (i+1)) x)
    (hphase : ‖((-γ)^(i+1))⁻¹ • (Q (i+1)).1.2.1-z.val‖ ≤ s^9) :
    Trial d s E U V (1-(P 0).1.2.2.1/(β/A)^(i+1)) ((Q 0).1.2.2.1/(β/B)^(i+1)) z x := by
  obtain ⟨δ,hδ,hdepth⟩ := h.terminal
  have hs := h.margins.pos
  have hb := h.base
  have hβ := lt_of_lt_of_le (by positivity : 0 < b/2) hr.bp
  have hγ := hr.gp
  have hA := zero_lt_one.trans_le hr.ha
  have hB := zero_lt_one.trans_le hr.hb
  have he : s^9 ≤ 1/16 := by linarith [h.radial,pow_pos hs 9]
  have hE : 5*s^9 ≤ E*s^9 := by
    linarith [mul_le_mul_of_nonneg_right h.residual_size (pow_pos hs 9).le,pow_pos hs 9]
  have h₀ : s^9 ≤ s^5 := by
    linarith only [mul_le_mul_of_nonneg_right h.margins.size (pow_pos hs 5).le, pow_pos hs 5]
  obtain ⟨hp,hq⟩ := hstep.clocks.clocks hβ hγ
  have hraw' : SharpRaw d s E β (γ/β) U V (i+1) (P (i+1)) (Q (i+1)) :=
    ⟨hρ.trans (by linarith [pow_pos hs 9]),x,o,hshift,hraw.first,hraw.second,hraw.data,hraw.residual⟩
  have hT := hdepth (pow_pos hs 4).le (by linarith [h.margins.size]) hδ h.coarse
    (by apply le_of_eq;ring) hr.bp hr.bq hγ hr.gq le_rfl le_rfl (hp.trans h₀)
    (by obtain ⟨z,hz⟩ := hq; exact ⟨z,hz.trans h₀⟩)
    (hraw'.coarse hs (by linarith [h.margins.size]) h.tiny hU hV) (i+1) (by omega)
  have h₁ := hstep.forward.propagate hr.ha hβ hβ (by linarith [hr.bq]) le_rfl
    (by rw [div_self hβ.ne',one_pow]; norm_num) hT.1
  have h₂ := hstep.backward.propagate hr.hb hβ hγ (by linarith [hr.gq]) le_rfl
    (by linarith [abs_le.mp hρ]) hT.2
  have h₃ := (plane_gate z hβ hγ hr.gq le_rfl he hE hρ hphase).2 rfl
  have hn : (-β)^(i+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ.ne')
  rw [hraw.first,inv_mul_cancel_left₀ hn] at hp
  rw [hraw.second,inv_smul_smul₀ hn] at h₃
  have hh : s^9 ≤ E*s^9 := by linarith [pow_pos hs 9]
  exact ⟨hp.trans hh,h₃,hraw.residual,(centered o x hn hshift hraw.data
    (weak_scalar hβ hA h₁) (weak_scalar hβ hB h₂)).trans hh⟩

#print axioms trial
end Matched


section Actual
variable {Δ b R s σ l δ t F E D L H : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
   {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
   {z : Fold.ClockSeed a p} {P Q : Global.Diff → ℝ}

theorem periodic_low (c : Solution a p C) (h : Budget d b s F E D L)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (β θ ratio : Global.Diff → ℝ) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), b/2 ≤ β g → β g ≤ 1/16 →
    ∀ (y : M), SwitchArrow a p g y →
    let P := C.P g (recover false y)
    let Q := C.Q g (recover true (g y))
    ∀ (i : ℕ), c.good β θ ratio g i 0 →
      ‖Q.1.2.2.2‖ + 2*‖P.2‖ ≤ s^9*((-β g)^(i+1))^2 →
      ∃ x : Concrete.V,
        mixedInput C g (s^4) (undo P) =
          axis (c.recentered.shift g) + (-β g)^(i+1) • Sample.inputs x ∧
        PhysicalAt d s E (β g) (i+1) (c.recentered.shift g) P Q x := by
  obtain ⟨e,w,r,_,hD,hw,hJ,he⟩ := switch_domain a p C hP c
  filter_upwards [he,h.residual w hD] with g hg hf
  intro hβ hβ' y hy P Q i hgood htail
  obtain ⟨z,hz,hq,_,hK,hf'⟩ := hg.2 y hy
  change prep z = P at hz
  have hz' : Q = C.read g z := hq.symm
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb₂ : 0 < b/2 := by positivity
  have hβ₀ := hb₂.trans_le hβ
  have hs := h.margins.pos
  have hE : 0 < E := by linarith [h.residual_size]
  have hnz : (-β g)^(i+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ₀.ne')
  obtain ⟨x,hx⟩ := scaled_input hnz (c.recentered.shift g) (mixedInput C g (s^4) z)
  have hphys : (C.replace g z).1 =
      Local.physical (s^4) (axis (c.recentered.shift g) + (-β g)^(i+1) • Sample.inputs x) := by
    rw [← hx]
    exact (Local.physical_inverse (by linarith [a.scale.shift]) _).symm
  obtain ⟨h₁,h₂,h₃⟩ := mixed_components hz.symm hz' hphys
  have hp : undo P = z := by rw [← hz,undo_prep]
  refine ⟨x,by rw [hp,hx],h₁,h₂,h₃,?_⟩
  have hinput : w.input g ((-β g)^(i+1)) x = mixedInput C g (s^4) z := by
    rw [hx,Center.Result.input,hw]
  have hsm : ((b/2)^2)^2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hb₂.le (by linarith))
  refine le_trans (hf _ _ hnz (by rw [hinput];exact hK) ?_)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hsm) (by positivity))
  have h₄ : ‖e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9*((-β g)^(i+1))^2 := by
    rw [hz'] at htail
    rw [← hz] at htail
    exact hf'.trans htail
  obtain ⟨hμ,hj⟩ := c.coefficients β θ ratio hgood
  let H := (-β g)^(i+1)
  have h₅ : ‖(H^2)⁻¹ • e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9 := by
    have hp : 0 < H^2 := sq_pos_of_ne_zero hnz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
    exact h₄
  unfold Center.Result.Fits
  rw [hinput,hg.1,hJ]
  exact ⟨(add_le_add h₅ hμ).trans_eq (by ring),
    hj.trans (by linarith [pow_pos hs 9])⟩


theorem phase_control {f g : Global.Diff} {C : Frame f} {ε γ B : ℝ}
    {L V : Set Model} {P : VP → VP} {Q : VQ → VQ} {θ : ℝ} {v : Visit} {x : M}
    (hv : VisitBounds C g H (ε/2) x v) (hγ : 0 < γ)
    (ha : Local.Split.Agrees C g L V P Q)
    (hq : Mixed.Frame.stay (C.Q g) (reverseDiff g) true V v.2 (qPath C g x v))
    (cq : Controls Q (rotation θ) H γ B D ε) :
    ‖((-γ)^v.2)⁻¹ • (qPath C g x v v.2).1.2.1 -
      (System.angles (v.2 • (θ : Rotation.Direction))).val‖ ≤ ε := by
  let w := fun i => atQ (qPath C g x v i)
  have hQ := cq v.2 w (fun i hi => sizeQ (hv.q i hi)) (by
    intro i hi
    unfold w
    rw [(hq i hi).2,ha.q _ (hq i hi).1])
  obtain ⟨ξ,hξ,hc,ht⟩ := hQ.clock
  have h₂ := clock_end (n := v.2) (ε := ε) (rotation θ)
    (fun j => zRead (qPath C g x v j).1.2.1) (zRead Local.e) (fun i => ‖w i‖)
    hγ hξ ((add_le_add hv.unit hc).trans_eq (add_halves ε)) ht
  rw [← angular_power] at h₂
  exact (EuclideanClock.sup_le _).trans h₂


def Trials (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
    (C : Frame (nominal a p)) (z : Fold.ClockSeed a p) (P Q : Global.Diff → ℝ)
    (c : Verified a p C) (g : Global.Diff) (E : ℝ) : Prop :=
  ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i, Switch.magnitude s i (c.recentered.seed (s^4) z.β z.θ z.ratio g) ≤ 1 →
    ∀ y, Retained (g : M → M) (a.member p).regions i root y (i+1,i+1) →
      let X := level c z g i
      let h := (-z.β g)^(i+1)
      let Z := pPath C g y (i+1)
      ∃ x : Concrete.V,
        mixedInput C g (s^4) (undo Z) =
          axis (c.recentered.shift g) + h • Sample.inputs x ∧
        ‖Z.2‖ ≤ |h| ∧ Trial d s E (Window.U X) (Window.W X)
          (enter (g : M → M) (readings C g) (P g) (i+1) y)
          (leave (readings C g) (Q g) (i+1) (g^[duration (i+1,i+1)] y))
          (System.angles (Window.z X)) x

theorem actual_trials (h : Budget d b s F E D L) (hb' : b < 1/100)
    (hab : Regime a.r) (hl : a.r.lam < σ) (hu : σ ≤ 1) (hr : σ ≤ (b/2)^2)
    (hb : R * σ ≤ s^9/3 * (b/2)^2) (hH : 0 < H)
    (hv : Values a p C z P Q t) (hen : Entrances a p C H (s^9/2)) :
    ∀ c : Verified a p C, ∀ᶠ g in 𝓝 (nominal a p), Trials a p C z P Q c g E := by
  obtain ⟨w,γ,A,B,H₀,ε₀,hγ,hA,hB,cγ,cA,cB,he,hbox,_,har⟩ := hv.prepared
  have hrate := rates h hb' hv hγ hA hB cγ cA cB he
  have hs := h.margins.pos
  have hctrl := on_boxes hbox (z.nominal.1.trans a.rate.symm) (hγ.trans a.rate.symm)
    (hA.trans a.expansion.symm) (hB.trans a.expansion.symm)
    z.varies.1 cγ cA cB w.hp (w.hq.image ((form a p).step 3).continuous) hab hH D (pow_pos hs 9)
  have ht := tail_bound a p C z.β w.hp w.hq w.ip w.iq w.cp (q_convex _ w.cq)
    hv.hp hv.hq hl hu (zero_le_one.trans a.radius) hr hb
  intro c
  filter_upwards [har,hen,hrate,hctrl,ht,
    periodic_low c.toSolution h hv.hp z.β z.θ z.ratio]
    with g har hen hrates hctrl htail hgate root hx vs ho i hi y hret
  let x : Node M := (y,(i+1,i+1))
  let u := c.recentered.seed (s^4) z.β z.θ z.ratio g
  have hgood : c.toSolution.good z.β z.θ z.ratio g i 0 :=
    (Switch.mass_eq s u (fun _ => 0) i).trans_le hi
  obtain ⟨hρ,hp,hq⟩ := he g
  obtain ⟨hinv,P',Q',ha,hP,hQ⟩ := hctrl
  obtain ⟨hstay,hstay',hQ₀⟩ := stays (har root hx vs ho) hret
  have hP₀ : ‖(pPath C g x.1 0).2‖ ≤ R := by
    have hu' := (w.ip (hstay 0 (by omega)).1).2.2
    exact (norm_snd_le ((pPath C g x.1 0).1.2.2,(pPath C g x.1 0).2)).trans hu'.le
  have hstrong := htail hrates.bp (w.planes hinv) i (i+1) (i+1)
    le_rfl le_rfl _ _ hstay hstay' hP₀ hQ₀
  have hb₀ := h.base
  have hβ := lt_of_lt_of_le (by positivity : 0 < b/2) hrates.bp
  let H := (-z.β g)^(i+1)
  have hsize : |H| ≤ 1 := by
    rw [abs_pow,abs_neg,abs_of_pos hβ]
    exact pow_le_one₀ hβ.le (by linarith [hrates.bq])
  have hsm : s^9 * H^2 ≤ |H| := by
    have ht : H^2 ≤ |H| := by rw [← sq_abs];exact pow_le_of_le_one (abs_nonneg _) hsize (by norm_num)
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [h.radial])).trans ht
  have ht' : ‖(pPath C g y (i+1)).2‖ ≤ |H| := by
    have hu := hstrong.trans hsm
    linarith [norm_nonneg (pPath C g y (i+1)).2,
      norm_nonneg (qPath C g y (i+1,i+1) (i+1)).1.2.2.2]
  rw [q_terminal] at hstrong
  obtain ⟨v,hv',hraw⟩ := hgate hrates.bp hrates.bq
    (atSwitch g y (i+1,i+1)) (on_switch hx ho hret) i hgood hstrong
  rw [← q_terminal] at hraw
  have hΔ : Δ ≤ 1/128 := by linarith [h.margins.angle]
  have hvisit := hen root hx vs ho i y (i+1,i+1) hret
  have hsteps := full_steps hvisit ha hstay hstay' hP hQ
    (hrates.deepP.trans hΔ) (hrates.deepQ.trans hΔ)
  have hphase := phase_control hvisit hrates.gp ha hstay' hQ
  let X := level c z g i
  have hw : |Window.U X| + |Window.W X| ≤ 1 := (le_max_right _ _).trans
    (show Window.mass X ≤ 1 from hgood)
  have ho' := c.recentered.observe_depth (s^4) z.β z.θ z.ratio g s hs.ne' hβ.ne' i 0 0
  simp only [Center.Result.input,map_zero,smul_zero,add_zero,Center.observe_zero] at ho'
  have hrad := (shifts c.toSolution z.β z.θ z.ratio hβ hgood).1
  rw [hρ] at hrad
  refine ⟨v,hv',ht',?_⟩
  rw [hp,hq]
  exact trial (i := i) (z := System.angles (Window.z X)) h hrates hsteps hrad
    (by linarith [abs_nonneg (Window.W X)] : |Window.U X| ≤ 1)
    (by linarith [abs_nonneg (Window.U X)] : |Window.W X| ≤ 1) ho' hraw hphase

#print axioms periodic_low
#print axioms phase_control
#print axioms actual_trials
end Actual


section Packed
variable {Δ b R s σ l δ t F E D L H : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
   {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
   {z : Fold.ClockSeed a p} {P Q : Global.Diff → ℝ} {c : Verified a p C}
   {e : Extension a p C} {g : Global.Diff}

/-- Placement of the actual scaled point and its auxiliary coordinates.
The two observations before division refer to the same oval witness. -/
structure Packed (e : Extension a p C) (g : Global.Diff) (o : Angular.V) (h U V L : ℝ)
    (z : Angular.Direction) (j : Fin 3) (k : Fin 4) (X Y : ℝ) (P : VP) (Q : VQ)
    (u : StripDomain.Unknown) (y : Oval.Plane) : Prop where
  match_at : Match e g P Q (unscale e g o h u).1 (unscale e g o h u).2
  oval : y ∈ Oval.component d.τ (j,k)
  point : ‖u.1-lifted d z j k y‖ ≤ L*s^9
  aux : ‖u.2-auxMap (s^4) u.1‖ ≤ L*s^9
  scalar : |(1-s^4)*(Local.X₀ u.1+s^4*Local.X₁ u.1)+s^5*U-X| ≤ L*s^9
  low : LowError s L U V j k y (StripOrbit.observe (s^4) X).2 (StripOrbit.observe (s^4) Y).2

def PackedVisits (e : Extension a p C) (g : Global.Diff) (z : Fold.ClockSeed a p)
    (P Q : Global.Diff → ℝ) (c : Verified a p C) (L : ℝ) : Prop :=
  ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i, Switch.magnitude s i (c.recentered.seed (s^4) z.β z.θ z.ratio g) ≤ 1 →
    ∀ y, Retained (g : M → M) (a.member p).regions i root y (i+1,i+1) →
      let X := level c z g i
      let h := (-z.β g)^(i+1)
      let T := enter (g : M → M) (readings C g) (P g) (i+1) y
      let W := leave (readings C g) (Q g) (i+1) (g^[duration (i+1,i+1)] y)
      ∀ j : Fin 3, ∀ k, Near (StripOrbit.observe (s^4) T) (j.castSucc,k) →
        ∃ u y', Packed e g (axis (c.recentered.shift g)) h (Window.U X) (Window.W X) L
          (System.angles (Window.z X)) j k T W (traceP C g y (i+1))
          (traceQ C g y (i+1,i+1) (i+1)) u y'

structure Selection (d : Switch.Data Δ) (s E L T : ℝ) : Prop where
  size : 1 ≤ T
  bound : 1 ≤ L
  scale : 2*E ≤ L
  margins : Margins Δ s 1 L
  select : ∀ {U V p q : ℝ} {z : Angular.Direction} {x : Concrete.V},
      Trial d s E U V p q z x → ‖Sample.inputs x‖ ≤ T ∧ Selected d s L U V p q z x

theorem packable (d : Switch.Data Δ) {E : ℝ} (hE : 35 ≤ E)
    (hd : 0 < Δ) (hd' : Δ ≤ 1/1024) :
    ∃ L T, 1 ≤ L ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, Selection d s E L T := by
  obtain ⟨L,T,hT,hL,h⟩ := selection d (show 0 < E by linarith)
  have hc : 1 ≤ L := by linarith
  refine ⟨L,T,hc,?_⟩
  have small (f : ℝ → ℝ) (h : Continuous f) (t : ℝ) (ht : f 0 < t) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s < t :=
    (h.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h,
    small (fun s => s^4) (by fun_prop) (1/1024) (by norm_num),
    small (fun s => s^4+1*s+L*s^5) (by fun_prop) Δ (by simpa using hd),
    small (fun s => 10*s^4) (by fun_prop) Δ (by simpa using hd)] with s hs he h₁ h₂ h₃
  exact ⟨hT,hc,hL,⟨hs,h₁.le,hd',h₂.le,h₃.le⟩,he⟩


theorem pack_trials {T : ℝ} (hs : Selection d s E L T)
    (c : Verified a p C) (z : Fold.ClockSeed a p)
    (P Q : Global.Diff → ℝ) (e : Extension a p C) (hb : b < 1/100) :
    ∀ᶠ g in 𝓝 (nominal a p), Trials a p C z P Q c g E → Captures e g →
      PackedVisits e g z P Q c L := by
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have ho : ∀ᶠ g in 𝓝 (nominal a p), ‖axis (c.recentered.shift g)‖ < 1 := by
    have hu : ContinuousAt (fun g => axis (c.recentered.shift g)) (nominal a p) :=
      axis.continuous.continuousAt.comp c.recentered.cont.1
    exact hu.norm.eventually (gt_mem_nhds (by simp [c.recentered.at_zero.1]))
  filter_upwards [aux_error e hs.size,ho,
    z.varies.1.eventually (lt_mem_nhds (show 0 < z.β (nominal a p) by rw [z.nominal.1];exact hb₀)),
    z.varies.1.eventually (gt_mem_nhds (show z.β (nominal a p) < 1 by rw [z.nominal.1];linarith))]
    with g haux ho hβ hβ' htr hc root hroot vs hvs i hi y hy X h T' W j k hn
  obtain ⟨x,hx,hZ,ht⟩ := htr root hroot vs hvs i hi y hy
  obtain ⟨z₀,hp,hq,hm⟩ := hc root hroot vs hvs i y (i+1,i+1) hy
  have hundo : undo (pPath C g y (i+1)) = z₀ := by
    change prep z₀ = pPath C g y (i+1) at hp
    rw [← hp,undo_prep]
  rw [hundo] at hx
  have hw : |Window.U X| + |Window.W X| ≤ 1 := (le_max_right _ _).trans
    (show Window.mass X ≤ 1 from (Switch.mass_eq s
      (c.recentered.seed (s^4) z.β z.θ z.ratio g) (fun _ => 0) i).trans_le hi)
  obtain ⟨hx',hsel⟩ := hs.select ht
  obtain ⟨r,hr,hr₁,hr₂⟩ := hsel.label hs.margins
    (by linarith [abs_nonneg (Window.W X)] : |Window.U X| ≤ 1)
    (by linarith [abs_nonneg (Window.U X)] : |Window.W X| ≤ 1) hn

  let o := axis (c.recentered.shift g)
  let Z := pPath C g y (i+1)
  let w := Sample.inputs x
  let v := h⁻¹ • (e.aux g (o+h • w,Z.2)-e.aux g (o,0))
  have hh : h ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ.ne')
  have hsize : |h| ≤ 1 := by
    unfold h
    rw [abs_pow,abs_neg,abs_of_pos hβ]
    exact pow_le_one₀ hβ.le hβ'.le
  have hpos := pow_pos hs.margins.pos 9
  have he : ‖v-auxMap (s^4) w‖ ≤ s^9 := haux o w Z.2 h ho.le hx' hZ hh hsize
  refine ⟨(w,v),r,?_,hr,hr₁,he.trans (le_mul_of_one_le_left hpos.le hs.bound),
    ht.scalar.trans (mul_le_mul_of_nonneg_right hs.scale hpos.le),hr₂⟩
  rw [hx] at hm
  have h₂ : (unscale e g o h (w,v)).2 = extract (prep z₀) (C.read g z₀) := by
    rw [hm.auxiliary]
    change e.aux g (o,0)+h • v = e.aux g (o+h • w,Z.2)
    unfold v
    rw [smul_inv_smul₀ hh,add_sub_cancel]
  rw [show (unscale e g (axis (c.recentered.shift g)) h (w,v)).2 = _ from h₂]
  exact hm

#print axioms pack_trials


/-- The scale is chosen after the clock and gate constants. The strong
rates can depend on the scale, and precede the family and the frame.
No calibration is repeated in a new frame. -/
theorem uniform_packed (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1/1024) (R δ : ℝ) (K : Set Concrete.V) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
        (C : Frame (nominal a p)) (z : Fold.ClockSeed a p) (P Q : Global.Diff → ℝ) (t : ℝ),
        Values a p C z P Q t → ∀ c : Verified a p C, ∀ e : Extension a p C,
        ∀ᶠ g in 𝓝 (nominal a p), Captures e g → PackedVisits e g z P Q c L := by
  obtain ⟨F,E,D,L₀,_,_,hbud⟩ := budget d hb hΔ hΔ'
  obtain ⟨_,hb₀⟩ := hbud.exists
  obtain ⟨L,T,hL,hsel⟩ := packable d hb₀.residual_size hΔ hΔ'
  obtain ⟨H,hH,he⟩ := all_entrances R
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, 2*s^4 < b :=
    (show Continuous (fun s : ℝ => 2*s^4) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  refine ⟨L,hL,?_⟩
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,hbud,hsel] with s hs h hselt
  have hsp := h.margins.pos
  have h₂ : ∀ᶠ σ : ℝ in 𝓝 0, b/s^4*(4*σ) < b :=
    (show Continuous (fun σ : ℝ => b/s^4*(4*σ)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  filter_upwards [Fold.saddle_rates d hb hb' hsp R δ K,he (s^9/2) (by positivity),
    h₂.filter_mono nhdsWithin_le_nhds] with σ hσ hen hlt l hl a p C z P Q t hv c e
  obtain ⟨hgap,hla,hu,hr,hbσ⟩ := hσ l hl a
  have hreg : Regime a.r := by
    refine ⟨hgap,by rw [a.rate]; linarith,?_,by rwa [a.expansion,a.transverse,a.rate]⟩
    rw [a.expansion,inv_div,div_lt_iff₀ hb]
    linarith
  filter_upwards [actual_trials h hb' hreg hla hu hr hbσ (zero_lt_one.trans_le hH) hv
    (hen a p C hv.hp) c,pack_trials hselt c z P Q e hb'] with g htr hpack
  exact hpack htr

#print axioms uniform_packed


open Fold.Nominal

theorem graph_local {i : Fin 3} {j : Fin 4} (r : Arc d i j) :
    ∀ᶠ y : Oval.Plane in 𝓝 0, y ∈ Oval.component d.τ (i,j) → y.2 = r.h y.1 := by
  obtain ⟨f,_,_,hg,_⟩ := (d.geom.ovals (i,j)).contact.2
  have h0 : (0:ℝ) ∈ Icc (-r.size) r.size := ⟨neg_nonpos.mpr r.pos.le,r.pos.le⟩
  have hc : Tendsto (fun y : Oval.Plane => (y.1,r.h y.1)) (𝓝 0) (𝓝 ((0:ℝ),0)) := by
    have ht : ContinuousAt (fun y : Oval.Plane => (y.1,r.h y.1)) 0 :=
      continuousAt_fst.prodMk ((r.regular _ h0).continuousAt.comp (f := (Prod.fst : Oval.Plane → ℝ)) (x := 0) continuousAt_fst)
    simpa [r.zero] using ht.tendsto
  have hf : Tendsto (fun y : Oval.Plane => y.1) (𝓝 0) (𝓝 0) := continuousAt_fst
  filter_upwards [hg,hc.eventually hg,hf.eventually (r.graph 0 h0)] with y hy hy' hy'' hm
  exact (hy.mp hm).symm.trans (hy'.mp hy'')

theorem on_guide {i : Fin 3} {j : Fin 4} (r : Arc d i j) {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ η > (0:ℝ), ∀ y ∈ Oval.component d.τ (i,j), ‖y‖ ≤ η →
      |y.1| ≤ t₀ ∧ ∀ z, lifted d z i j y = PerturbArc.nominal r z.val y.1 := by
  obtain ⟨η,hη,hg⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (graph_local r)
  refine ⟨min η t₀,lt_min hη ht,?_⟩
  intro y hy hh
  have he := hg (show y ∈ closedBall 0 η by
    rw [mem_closedBall,dist_zero_right];exact hh.trans (min_le_left _ _)) hy
  refine ⟨(norm_fst_le y).trans (hh.trans (min_le_right _ _)),?_⟩
  intro z
  change (1,z.val,Sample.pack (Oval.point d.τ d.ρ (z.val 0) (z.val 1) (i,j) y)) = _
  have he' : y = (y.1,r.h y.1) := Prod.ext rfl he
  exact congrArg (fun q => (1,z.val,Sample.pack (Oval.point d.τ d.ρ (z.val 0) (z.val 1) (i,j) q)) :
    Oval.Plane → Angular.V) he'

#print axioms on_guide

end Packed
end Closing.StripObserved
