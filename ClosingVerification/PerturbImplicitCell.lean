module

public import ClosingVerification.PerturbImplicitRead
public import ClosingVerification.PerturbArcSlope

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Identification at a common scalar input. The raw observation
controls the difference in arc coordinates up to a factor s⁻⁴. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure ArcLip (a : Arc d i j) (r L : ℝ) : Prop where
  rad : 0 < r
  cost : 1 ≤ L
  cont : ∀ z : Direction, ∀ t, |t| ≤ r → ContinuousAt (nominal a z.val) t
  estimate : ∀ z : Direction, ∀ t u, |t| ≤ r → |u| ≤ r →
    ‖nominal a z.val t - nominal a z.val u‖ ≤ L*|t-u|

theorem uniform_lip (a : Arc d i j) : ∃ r L, ArcLip a r L := by
  let g : Clock × ℝ → Angular.V := fun p => nominal a p.1 p.2
  let J : ℝ × Direction → Angular.V := fun p => fderiv ℝ g (p.2.val,p.1) (0,1)
  have hk : IsCompact (univ : Set Direction) := by
    rw [← range_eq_univ.mpr System.angles_surjective]
    exact isCompact_range System.angles_continuous
  have hs (z : Direction) : ContDiffAt ℝ 2 g (z.val,0) := (nominal_smooth a z.val).of_le (by simp)
  have hj (z : Direction) : ContinuousAt J (0,z) :=
    (((hs z).fderiv_right (m := 1) (by decide)).continuousAt.comp
      (f := fun p : ℝ × Direction => (p.2.val,p.1)) (x := (0,z)) (by fun_prop)).clm_apply
        continuousAt_const
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    (f := fun z => J (0,z)) (fun z _ => ((hj z).comp (x := z)
      (f := fun z => (0,z)) (by fun_prop)).continuousWithinAt)
  let L := |M|+1
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ (univ : Set Direction),
      ContDiffAt ℝ 2 g (z.val,t) ∧ ‖J (t,z)‖ < L := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have hw : ‖J (0,z)‖ < L := by unfold L; linarith [hM z hz,le_abs_self M]
    exact (((show ContinuousAt (fun p : ℝ × Direction => (p.2.val,p.1)) (0,z)
      by fun_prop).eventually ((hs z).eventually (by decide)))).and
      ((hj z).norm.eventually (gt_mem_nhds hw))
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have hd (z : Direction) (t : ℝ) (ht : t ∈ closedBall 0 r) :
      HasDerivAt (nominal a z.val) (J (t,z)) t := by
    have h := (hh ht z (mem_univ _)).1.differentiableAt (by decide)
    exact h.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ z.val).prodMk (hasDerivAt_id' t))
  have mem (t : ℝ) (ht : |t| ≤ r) : t ∈ closedBall 0 r := by
    simpa [mem_closedBall,Real.norm_eq_abs] using ht
  refine ⟨r,L,hr,by unfold L; linarith [abs_nonneg M],
    fun z t ht => (hd z t (mem t ht)).continuousAt,fun z t u ht hu => ?_⟩
  have hb (t : ℝ) (ht : t ∈ closedBall 0 r) : ‖deriv (nominal a z.val) t‖ ≤ L := by
    rw [(hd z t ht).deriv]
    exact (hh ht z (mem_univ _)).2.le
  have h := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd z x hx).differentiableAt) hb (mem u hu) (mem t ht)
  rwa [Real.norm_eq_abs] at h

def obsCost : ℝ := ‖X‖ + ‖Xone‖

theorem obs_diff (hs : s^4 ≤ 1) (u v : Angular.V) :
    |obs s X Xone u - obs s X Xone v| ≤ obsCost * ‖u-v‖ := by
  rw [← map_sub,← Real.norm_eq_abs]
  exact ((obs s X Xone).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (obs_le _ _ hs) (norm_nonneg _))

theorem read_nominal (a : Arc d i j) (s t : ℝ) (z : Direction) :
    obs s X Xone (nominal a z.val t) =
      (1-s^4)*(digit i.castSucc+s^4*(width i.castSucc*(digit j+t))) := by
  have h := Local.observations d.τ d.ρ i j z (t,a.h t)
  change (1-s^4)*(Local.X₀ (Local.point d.τ d.ρ i j z (t,a.h t)) +
    s^4 * Local.X₁ (Local.point d.τ d.ρ i j z (t,a.h t))) = _
  rw [h.1,h.2.2.1]

theorem arc_coordinate (a : Arc d i j) (hs : 0 < s) (hs' : s^4 ≤ 1/2) (z : Direction)
    {t u B : ℝ}
    (h : |obs s X Xone (nominal a z.val t) - obs s X Xone (nominal a z.val u)| ≤ B*s^9) :
    |t-u| ≤ 2*B*s^5 := by
  rw [read_nominal,read_nominal] at h
  rw [show (1-s^4)*(digit i.castSucc+s^4*(width i.castSucc*(digit j+t))) -
        (1-s^4)*(digit i.castSucc+s^4*(width i.castSucc*(digit j+u))) =
        (1-s^4)*width i.castSucc*s^4*(t-u) by ring] at h
  have hh : 1/2 ≤ (1-s^4)*width i.castSucc := by
    have hw : 1 ≤ width i.castSucc := by linarith [(Tuning.width_bounds i.castSucc).1]
    exact (show (1:ℝ)/2 ≤ 1-s^4 by linarith).trans
      (le_mul_of_one_le_right (by linarith) hw)
  rw [abs_mul,abs_of_pos (mul_pos (by linarith) (by positivity) :
    0 < (1-s^4)*width i.castSucc*s^4)] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
  linarith only [h,mul_le_mul_of_nonneg_right hh (show 0 ≤ s^4*|t-u| by positivity)]

def lossCost (K C : ℝ) := K + obsCost*(K+C)

theorem arc_recover {u : ℝ} {p q : Angular.V}
    (hs : 0 < s) (hs' : s^4 ≤ 1/2)
    (hp : ‖p-nominal a z.val t‖ ≤ K*s^9)
    (hq : ‖q-nominal a z.val u‖ ≤ C*s^9)
    (h : |obs s X Xone p - obs s X Xone q| ≤ K*s^9) :
    |t-u| ≤ 2*lossCost K C*s^5 := by
  apply arc_coordinate a hs hs' z
  have hc : 0 ≤ obsCost := by unfold obsCost; positivity
  have hv : s^4 ≤ 1 := by linarith
  have h₁ := (obs_diff hv _ _).trans (mul_le_mul_of_nonneg_left hp hc)
  have h₂ := (obs_diff hv _ _).trans (mul_le_mul_of_nonneg_left hq hc)
  unfold lossCost
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp h₁,abs_le.mp h₂]

#print axioms uniform_lip
#print axioms arc_recover
end Closing.PerturbImplicit
/-! Physical-input identification in the full normalized unknowns. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Angular.V →L[ℝ] F}

def pointCost (K C L : ℝ) := K+C+L*(2*lossCost K C)
def jointCost (K C L A : ℝ) := K+(1+A)*pointCost K C L

theorem ArcLip.near (ha : ArcLip a r L) {u : ℝ} {p q : Angular.V} (ht : |t| ≤ r)
    (hu : |u| ≤ r) (hs : 0 < s) (hs₁ : s ≤ 1) (hs' : s^4 ≤ 1/2)
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hp : ‖p-nominal a z.val t‖ ≤ K*s^9)
    (hq : ‖q-nominal a z.val u‖ ≤ C*s^9)
    (h : |obs s X Xone p - obs s X Xone q| ≤ K*s^9) :
    ‖p-q‖ ≤ pointCost K C L*s^5 := by
  let a₁ := nominal a z.val t
  let a₂ := nominal a z.val u
  have h₁ : ‖a₁-a₂‖ ≤ L*(2*lossCost K C*s^5) :=
    (ha.estimate z t u ht hu).trans (mul_le_mul_of_nonneg_left
      (arc_recover hs hs' hp hq h) (by linarith [ha.cost]))
  have hm := pow_le_pow_of_le_one hs.le hs₁ (by decide : (5:ℕ) ≤ 9)
  have h₂ : ‖p-a₁‖ ≤ K*s^5 := hp.trans (mul_le_mul_of_nonneg_left hm hk)
  have h₃ : ‖a₂-q‖ ≤ C*s^5 := by
    rw [norm_sub_rev]
    exact hq.trans (mul_le_mul_of_nonneg_left hm hc)
  unfold pointCost
  linarith only [h₁,h₂,h₃,norm_sub_le_norm_sub_add_norm_sub p a₁ q,
    norm_sub_le_norm_sub_add_norm_sub a₁ a₂ q]

theorem joint_dist (x : Arguments) (p q : Angular.V) (b : F) (hH : ‖H‖ ≤ A)
    {δ θ : ℝ} (hp : ‖p-q‖ ≤ δ) (hb : ‖b-H p‖ ≤ θ) :
    dist ((x,p,b) : Point F) (x,q,H q) ≤ θ+(1+A)*δ := by
  have hd := (norm_nonneg _).trans hp
  have ht := (norm_nonneg _).trans hb
  have ha := (norm_nonneg _).trans hH
  have hq : ‖H p-H q‖ ≤ A*δ := by
    rw [← map_sub]
    exact (H.le_opNorm _).trans (mul_le_mul hH hp (norm_nonneg _) ha)
  rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  refine max_le (by positivity) (max_le ?_ ?_)
  · linarith only [hp,ht,mul_nonneg ha hd]
  · linarith only [norm_sub_le_norm_sub_add_norm_sub b (H p) (H q),hb,hq,hd]

structure Located (a : Arc d i j) (z : Direction) (H : Angular.V →L[ℝ] F)
    (r s U K : ℝ) (x : Point F) : Prop where
  graph : ∃ t, |t| ≤ r ∧ ‖x.2.1 - nominal a z.val t‖ ≤ K*s^9
  aux : ‖x.2.2 - H x.2.1‖ ≤ K*s^9
  observation : |(1-s^4)*(Local.X₀ x.2.1+s^4*Local.X₁ x.2.1)+s^5*U-x.1.1| ≤ K*s^9

theorem Located.dist_to {u : ℝ} {q : Angular.V} {x : Point F}
    (hx : Located a z H r s U K x) (hH : ‖H‖ ≤ A) (ha : ArcLip a r L) (hu : |u| ≤ r)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hs' : s^4 ≤ 1/2) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (h₁ : ‖q-nominal a z.val u‖ ≤ C*s^9)
    (h₂ : (1-s^4)*(Local.X₀ q+s^4*Local.X₁ q)+s^5*U=x.1.1) :
    dist x (x.1,q,H q) ≤ jointCost K C L A*s^5 := by
  obtain ⟨t,ht,hp⟩ := hx.graph
  have h : |obs s X Xone x.2.1 - obs s X Xone q| ≤ K*s^9 := by
    have h₀ := hx.observation
    rw [← h₂,add_sub_add_right_eq_sub] at h₀
    exact h₀
  have hm := pow_le_pow_of_le_one hs.le hs₁ (by decide : (5:ℕ) ≤ 9)
  have hq := ha.near ht hu hs hs₁ hs' hk hc hp h₁ h
  exact (joint_dist x.1 x.2.1 q x.2.2 hH hq
    (hx.aux.trans (mul_le_mul_of_nonneg_left hm hk))).trans_eq (by unfold jointCost; ring)

#print axioms Located.dist_to
end Closing.PerturbImplicit
/-! On the regular interval the comparison branch is selected by a
continuous guide. This pins down the same actual solution on overlaps. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal PerturbArc
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ K L t r A τ τ' : ℝ} {z : Direction} {φ : Switch.Params}
    {a : Arc d i j} {E J : ℝ → ℝ} {f : Fold.Perturb.Arcs}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Angular.V →L[ℝ] F}

def scalar (s : ℝ) (i : Fin 3) (x : Arguments) := unchart (s^4) i x.1

theorem scalar_cont (s : ℝ) (i : Fin 3) : Continuous (scalar s i) := by
  unfold scalar unchart
  fun_prop

def guide (a : Arc d i j) (z : Direction) (s : ℝ) (E : ℝ → ℝ)
    (H : Angular.V →L[ℝ] F) (x : Arguments) : Point F :=
  let q := nominal a z.val (E (scalar s i x))
  (x,q,H q)

structure Ready (a : Arc d i j) (r L s U V C τ N : ℝ) (z : Direction)
    (φ : Switch.Params) (E J : ℝ → ℝ) : Prop where
  lip : ArcLip a r L
  pos : 0 < s
  one : s ≤ 1
  half : s^4 ≤ 1/2
  cost : 1 ≤ C
  cond : 1 ≤ N
  cont : ∀ w, |w-digit j| ≤ τ → ContinuousAt E w
  size : ∀ w, |w-digit j| ≤ τ → |E w| ≤ r
  pick : ∀ w, |w-digit j| ≤ τ → ∃ q,
    Reading d i z φ s U V w (low a s U V E J w) q ∧
    ‖q - nominal a z.val (E w)‖ ≤ C*s^9 ∧
    ∀ v, ‖v‖ ≤ N/s^4 * ‖measuredAt d q φ s v‖

theorem uniform_ready (a : Arc d i j) (hc : 1 ≤ C) (ht : 0 < τ') :
    ∃ r L τ N : ℝ, 0 < r ∧ 1 ≤ L ∧ 0 < τ ∧ 1 ≤ N ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ (z : Direction) (φ : Switch.Params) (U V : ℝ) (E J : ℝ → ℝ),
      ‖φ‖ ≤ 1 → |U| ≤ 1 → Normal a s U V C τ' z φ E J →
      Ready a r L s U V C τ N z φ E J := by
  obtain ⟨r,L,ha⟩ := uniform_lip a
  obtain ⟨u,N,hu,hn,h⟩ := uniform_inverse a hc ht
  have hr := ha.rad
  refine ⟨r,L,min τ' (min u (r/2)),N,hr,ha.cost,by positivity,hn,?_⟩
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 := tiny (f := id) continuous_id zero_lt_one
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/2 := tiny (by fun_prop) (by norm_num)
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, (1+C)*s ≤ r/2 := tiny (by fun_prop) (by simp; positivity)
  filter_upwards [hs,h₁,h₂,h₃,h] with s hs hs₁ hs₂ hs₃ hh z φ U V E J hp hU hN
  refine ⟨ha,hs,hs₁,hs₂,hc,hn,?_,?_,?_⟩
  · intro w hw
    exact (hN.position w (le_min_iff.mp hw).1).smooth.continuousAt
  · intro w hw
    obtain ⟨hw',hv⟩ := le_min_iff.mp hw
    exact (hN.argument hs hs₁ hc hU hw').trans (by linarith [(le_min_iff.mp hv).2])
  · intro w hw
    exact hh z φ U V E J hp hU hN w (le_min_iff.mp (le_min_iff.mp hw).2).1

theorem Ready.continuous {x : Arguments} (h : Ready a r L s U V C τ N z φ E J)
    (hx : |scalar s i x - digit j| ≤ τ) :
    ContinuousAt (guide a z s E H) x := by
  have hc := (h.cont _ hx).comp (scalar_cont s i).continuousAt
  have hm := (h.lip.cont z _ (h.size _ hx)).comp (x := x) (f := E ∘ scalar s i) hc
  exact continuousAt_id.prodMk (hm.prodMk (H.continuous.continuousAt.comp hm))

#print axioms uniform_ready
end Closing.PerturbImplicit
