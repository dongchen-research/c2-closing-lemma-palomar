module

public import ClosingVerification.PerturbImplicitCell

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A single family of uniform bounds for all auxiliary matrices
and all perturbations with the prescribed normalized defect. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 125000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Angular.V →L[ℝ] F}
    {P : Point F → Point F} {D : Point F → Ends}

def bound (A N : ℝ) : ℝ := (1+A)*(N*(1+‖row‖))
def widthAt (A N M s : ℝ) := radius (bound A N) M * s^4

theorem cost_bound (hH : ‖H‖ ≤ A) (hn : 1 ≤ N) :
    inverseCost row H N ≤ bound A N :=
  mul_le_mul_of_nonneg_right (add_le_add le_rfl hH)
    (mul_nonneg (by linarith) (by positivity))

def compEq (d : Switch.Data Δ) (z : Direction) (φ : Switch.Params) (s U : ℝ)
    (H : Angular.V →L[ℝ] F) := full d φ s row H (bias s U z φ)

def ref (a : Arc d i j) (z : Direction) (φ : Switch.Params) (s U : ℝ) (E : ℝ → ℝ)
    (H : Angular.V →L[ℝ] F) (A N M : ℝ) :=
  PerturbImplicit.branch (compEq d z φ s U H) (guide a z s E H) keep (widthAt A N M s)

def selected (a : Arc d i j) (z : Direction) (φ : Switch.Params) (s U : ℝ) (E : ℝ → ℝ)
    (H : Angular.V →L[ℝ] F) (A N M : ℝ) (P : Point F → Point F) :=
  solve P (compEq d z φ s U H) (guide a z s E H) keep (widthAt A N M s)

structure Small (d : Switch.Data Δ) (H : Angular.V →L[ℝ] F)
    (s C N M A ε : ℝ) : Prop where
  aux : ‖H‖ ≤ A
  lower : 1 ≤ M
  size : ‖(hessian d : Point F →L[ℝ] Point F →L[ℝ] Point F)‖ ≤ M
  terminal : ‖outputZero‖ + ‖outputOne‖ ≤ M
  room : (1+A)*C*s^9 ≤ widthAt A N M s / 8
  error : ε ≤ allowance (bound A N) M * s^8

def Close (d : Switch.Data Δ) (z : Direction) (φ : Switch.Params) (s U V A N M ε : ℝ)
    (H : Angular.V →L[ℝ] F) (P : Point F → Point F) (D : Point F → Ends)
    (x : Arguments) (q : Angular.V) :=
  ∀ p ∈ closedBall ((x,q,H q) : Point F) (widthAt A N M s),
    Error P (compEq d z φ s U H) p ε ∧ Error D (read s V) p ε

theorem Ready.tube {x : Arguments} {q : Angular.V} (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε) (hh : Close d z φ s U V A N M ε H P D x q)
    (hq : Reading d i z φ s U V (scalar s i x) v q)
    (hi : ∀ v, ‖v‖ ≤ N/s^4 * ‖measuredAt d q φ s v‖) :
    Tube P (compEq d z φ s U H) (x,q,H q) (keep x) (widthAt A N M s)
      (bound A N/s^4) M ε := by
  have hN := (inverse_ge row H h.cond).trans (cost_bound hS.aux h.cond)
  have hs := h.pos
  have hr : 0 < widthAt A N M s := mul_pos (radius_pos hN hS.lower) (by positivity)
  have he : compEq d z φ s U H (x,q,H q) = keep x :=
    full_reading input H x hq (chart_unchart (by positivity : 0 < s^4) i x.1).symm
  apply Defect.scaled _ hs h.one hN hS.lower hS.error
  · intro v
    refine (full_inverse row H (bias s U z φ) x (H q) hs h.one h.cond hi v).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (cost_bound hS.aux h.cond) (by positivity)) (norm_nonneg _)
  · refine ⟨he,fun u hu => (hh u hu).1.smooth,?_,?_,?_,
      (hh _ (mem_closedBall_self hr.le)).1.value,fun u hu => (hh u hu).1.first,
      fun u hu => (hh u hu).1.hess⟩
    · exact fun _ _ => (full_smooth _ _ _ _ _ _).contDiffAt
    · intro u hu
      unfold compEq
      rw [full_second,full_second]
    · unfold compEq
      rw [full_second]
      exact hS.size

theorem center_dist {x : Arguments} {q : Angular.V}
    (hS : Small d H s C N M A ε)
    (hq : ‖q - nominal a z.val (E (scalar s i x))‖ ≤ C*s^9) :
    dist ((x,q,H q) : Point F) (guide a z s E H x) ≤ widthAt A N M s / 8 := by
  have h := joint_dist x q _ (H q) hS.aux hq (show ‖H q-H q‖ ≤ 0 by simp)
  rw [zero_add,← mul_assoc] at h
  exact h.trans hS.room

#print axioms Ready.tube
end Closing.PerturbImplicit
/-! The actual scaled solve is regular, satisfies the physical
comparison jet bounds on a cell, and agrees with actual passages. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 125000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Angular.V →L[ℝ] F} {P : Point F → Point F} {D : Point F → Ends}

def Covered (a : Arc d i j) (z : Direction) (φ : Switch.Params) (s U V : ℝ) (E J : ℝ → ℝ)
    (H : Angular.V →L[ℝ] F) (C τ A N M ε : ℝ) (P : Point F → Point F)
    (D : Point F → Ends) :=
  ∀ x : Arguments, |scalar s i x - digit j| ≤ τ → ‖x.2‖ ≤ 9 → ∀ q,
    Reading d i z φ s U V (scalar s i x) (low a s U V E J (scalar s i x)) q →
    ‖q-nominal a z.val (E (scalar s i x))‖ ≤ C*s^9 →
    Close d z φ s U V A N M ε H P D x q

theorem Ready.ref_eq {x : Arguments} (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε)
    (hC : Covered a z φ s U V E J H C τ A N M ε P D)
    (hf : f i j = low a s U V E J)
    (hx : |scalar s i x - digit j| ≤ τ) (hy : ‖x.2‖ ≤ 9) :
    read s V (ref a z φ s U E H A N M x) = Perturb.comparison (s^4) f i j x := by
  obtain ⟨q,hq,hp,hi⟩ := h.pick _ hx
  have ht := h.tube hS (hC x hx hy q hq hp) hq hi
  have he := (ht.guide (h.continuous hx) (center_dist (a := a) (x := x) (E := E) (z := z) hS hp)).1
  unfold ref
  rw [he]
  refine Prod.ext ?_ rfl
  change (1-s^4)*(Local.Y₀ q+s^4*Local.Y₁ q)+s^5*V =
    Tuning.chart (s^4) i.succ (f i j (scalar s i x))
  rw [hf]
  exact hq.last

theorem Ready.out {x : Arguments} (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε)
    (hC : Covered a z φ s U V E J H C τ A N M ε P D)
    (hx : |scalar s i x - digit j| ≤ τ) (hy : ‖x.2‖ ≤ 9) :
    let g := selected a z φ s U E H A N M P
    let u := ref a z φ s U E H A N M
    P (g x) = keep x ∧
    Output (D ∘ g) (read s V ∘ u) x (70*M^3*(bound A N/s^4)^5*ε) ∧
    ∀ q ∈ closedBall (u x) (widthAt A N M s), P q = keep x → q = g x := by
  obtain ⟨q,hq,hp,hi⟩ := h.pick _ hx
  have hh := hC x hx hy q hq hp
  have ht := h.tube hS hh hq hi
  have hc := h.continuous (H := H) hx
  have hd := center_dist (a := a) (x := x) (E := E) (z := z) hS hp
  obtain ⟨he,hm,_⟩ := ht.guide hc hd
  obtain ⟨hz,hl,hu⟩ := ht.solved hc hd keep_size
  let g := selected a z φ s U E H A N M P
  let u := ref a z φ s U E H A N M
  change u x = (x,q,H q) at he
  have hg : g x ∈ closedBall (u x) (widthAt A N M s) := by
    rw [mem_closedBall,dist_eq_norm]
    exact hl.value.trans (by linarith only [ht.move,ht.radius])
  have hm' := (hh (g x) (by rw [← he]; exact hg)).2
  have hh' := terminal_read hm' (by linarith [h.half]) hS.terminal (u x)
  exact ⟨hz,hl.output hh' hm ht.scale hS.lower ht.nonneg,
    fun v hv => hu v (by rw [← he]; exact hv)⟩

theorem output_jet {g u b : Arguments → Ends} {x : Arguments}
    (h : Output g u x ε) (he : u =ᶠ[𝓝 x] b) (hl : ε < δ) :
    Cell.JetNear δ g b x := by
  unfold Cell.JetNear
  rw [← he.self_of_nhds,← he.fderiv_eq,← he.fderiv.fderiv_eq,
    dist_eq_norm,dist_eq_norm]
  refine ⟨h.value.trans_lt hl,h.first.trans_lt hl,?_⟩
  exact (dist_eq_norm (LinkRound.second g x) (LinkRound.second u x)).trans_lt (h.second.trans_lt hl)

theorem Ready.estimate (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε)
    (hC : Covered a z φ s U V E J H C τ A N M ε P D)
    (hf : f i j = low a s U V E J) (ht : τ' < τ)
    (he : 70*M^3*(bound A N/s^4)^5*ε < δ) :
    Perturb.Estimate (s^4) τ' δ f i j (D ∘ selected a z φ s U E H A N M P) := by
  constructor
  · intro x hx
    exact (h.out (x := x) hS hC (le_trans hx.1 ht.le) (hx.2.trans (by norm_num))).2.1.smooth
  · intro x hx
    have hx' : |scalar s i x - digit j| < τ := lt_of_le_of_lt hx.1 ht
    have hy : ‖x.2‖ < 9 := hx.2.trans_lt (by norm_num)
    apply output_jet (h.out (x := x) hS hC hx'.le hy.le).2.1 _ he
    have hs := ((scalar_cont s i).continuousAt (x := x)).sub
      (continuousAt_const (y := digit j))
    filter_upwards [hs.abs.eventually (gt_mem_nhds hx'),
      continuousAt_snd.norm.eventually (gt_mem_nhds hy)] with y h₁ h₂
    exact h.ref_eq (x := y) hS hC hf h₁.le h₂.le

theorem Ready.actual (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε) (hC : Covered a z φ s U V E J H C τ A N M ε P D)
    (hk : 0 ≤ K) (hr : jointCost K C L A*s ≤ radius (bound A N) M)
    (x : Point F) (hx : |scalar s i x.1 - digit j| ≤ τ)
    (hy : ‖x.1.2‖ ≤ 9) (hl : Located a z H r s U K x) (hz : P x = keep x.1) :
    x = selected a z φ s U E H A N M P x.1 := by
  obtain ⟨q,hq,hp,hi⟩ := h.pick _ hx
  have ht := h.tube hS (hC x.1 hx hy q hq hp) hq hi
  have hd := center_dist (a := a) (x := x.1) (E := E) (z := z) hS hp
  have hs := h.pos
  have he : (1-s^4)*(Local.X₀ q+s^4*Local.X₁ q)+s^5*U=x.1.1 :=
    hq.first.trans (chart_unchart (by positivity : 0 < s^4) i x.1.1)
  have hm := hl.dist_to hS.aux h.lip (h.size _ hx) h.pos h.one h.half hk
    (by linarith [h.cost]) hp he
  apply (ht.solved (h.continuous hx) hd keep_size).2.2 x _ hz
  rw [mem_closedBall]
  apply hm.trans
  unfold widthAt
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ s^4 by positivity)]

#print axioms Ready.actual
#print axioms Ready.estimate
end Closing.PerturbImplicit
/-! A fixed bounded domain suffices for the normalized defect. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 125000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Angular.V →L[ℝ] F} {P : Point F → Point F} {D : Point F → Ends}

def inputBound (i : Fin 3) (j : Fin 4) (τ : ℝ) :=
  |digit i.castSucc| + |width i.castSucc| * (τ + |digit j|) + 9

theorem point_bound {x : Arguments} (hs : 0 < s) (hs' : s ≤ 1)
    (hx : |scalar s i x - digit j| ≤ τ) (hy : ‖x.2‖ ≤ 9) :
    ‖x‖ ≤ inputBound i j τ := by
  let u := scalar s i x
  have h₀ := (abs_nonneg _).trans hx
  have hu : |u| ≤ τ + |digit j| :=
    (norm_le_norm_sub_add u (digit j)).trans (add_le_add hx le_rfl)
  have hn : s^4 ≤ 1 := pow_le_one₀ hs.le hs'
  have hw : 0 ≤ 1-s^4 := by linarith
  have h₁ : |1-s^4| ≤ 1 := by rw [abs_of_nonneg hw]; linarith [show 0 ≤ s^4 by positivity]
  have h₂ : |s^4| ≤ 1 := by rw [abs_of_nonneg (by positivity : 0 ≤ s^4)]; exact hn
  unfold inputBound
  rw [Prod.norm_def,max_le_iff]
  constructor
  · rw [Real.norm_eq_abs,← chart_unchart (by positivity : 0 < s^4) i x.1]
    change |(1-s^4)*digit i.castSucc + s^4*width i.castSucc*u| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul]
    refine (add_le_add (mul_le_of_le_one_left (abs_nonneg _) h₁)
      (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) h₂) hu
      (abs_nonneg _) (abs_nonneg _))).trans ?_
    linarith
  · exact hy.trans (le_add_of_nonneg_left (by positivity))

theorem arc_bound (a : Arc d i j) : ∃ B : ℝ, ∀ r L, ArcLip a r L →
    ∀ (z : Direction) t, |t| ≤ r → ‖nominal a z.val t‖ ≤ L*r+B := by
  have hk : IsCompact (univ : Set Direction) := by
    rw [← range_eq_univ.mpr System.angles_surjective]
    exact isCompact_range System.angles_continuous
  have hf : ContinuousOn (fun z : Direction => nominal a z.val 0) univ := by
    intro z _
    exact ((nominal_smooth a z.val).continuousAt.comp (x := z)
      (f := fun q : Direction => (q.val,0)) (by fun_prop)).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨B,fun r L ha z t ht => ?_⟩
  have hz := ha.estimate z t 0 ht (by simpa using ha.rad.le)
  rw [sub_zero] at hz
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (hz.trans (mul_le_mul_of_nonneg_left ht (by linarith [ha.cost]))) (hB z (mem_univ _)))

theorem radius_one (hn : 1 ≤ N) (hm : 1 ≤ M) : radius N M ≤ 1 := by
  have h₁ : 1 ≤ 8*N*M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hn) hm
  exact (div_le_iff₀ (by linarith : 0 < 8*N*M)).mpr (by simpa using h₁)

def inBox (d : Switch.Data Δ) (z : Direction) (φ : Switch.Params) (s U V W ε : ℝ)
    (H : Angular.V →L[ℝ] F) (P : Point F → Point F) (D : Point F → Ends) :=
  ∀ p, ‖p‖ ≤ W → Error P (compEq d z φ s U H) p ε ∧ Error D (read s V) p ε

def totalBound (i : Fin 3) (j : Fin 4) (τ A C B : ℝ) :=
  max (inputBound i j τ) ((1+A)*(C+B)) + 1

theorem Ready.cover {B : ℝ} (h : Ready a r L s U V C τ N z φ E J)
    (hS : Small d H s C N M A ε)
    (hb : ∀ (z : Direction) t, |t| ≤ r → ‖nominal a z.val t‖ ≤ B)
    (hB : inBox d z φ s U V (totalBound i j τ A C B) ε H P D) :
    Covered a z φ s U V E J H C τ A N M ε P D := by
  intro x hx hy q _ hq p hp
  let u := E (scalar s i x)
  have hv : ‖q‖ ≤ C+B := by
    have hc : C*s^9 ≤ C := mul_le_of_le_one_right (by linarith [h.cost]) (pow_le_one₀ h.pos.le h.one)
    exact (norm_le_norm_sub_add q (nominal a z.val u)).trans
      (add_le_add (hq.trans hc) (hb z u (h.size _ hx)))
  have ha := (norm_nonneg _).trans hS.aux
  have hd := (norm_nonneg _).trans hv
  have h₁ : ‖H q‖ ≤ (1+A)*(C+B) := (H.le_opNorm _).trans
    (mul_le_mul (by linarith [hS.aux]) hv (norm_nonneg _) (by linarith))
  have h₂ : ‖q‖ ≤ (1+A)*(C+B) := hv.trans (le_mul_of_one_le_left hd (by linarith))
  have h₃ : ‖((x,q,H q) : Point F)‖ ≤ max (inputBound i j τ) ((1+A)*(C+B)) :=
    max_le_max (point_bound h.pos h.one hx hy) (max_le h₂ h₁)
  have h₄ : 1 ≤ bound A N := (inverse_ge row H h.cond).trans (cost_bound hS.aux h.cond)
  have h₅ : widthAt A N M s ≤ 1 :=
    (mul_le_of_le_one_right (radius_pos h₄ hS.lower).le
      (pow_le_one₀ h.pos.le h.one)).trans (radius_one h₄ hS.lower)
  apply hB
  rw [mem_closedBall,dist_eq_norm] at hp
  rw [totalBound,add_comm]
  exact (norm_le_norm_sub_add p _).trans (add_le_add (hp.trans h₅) h₃)

#print axioms Ready.cover
end Closing.PerturbImplicit
