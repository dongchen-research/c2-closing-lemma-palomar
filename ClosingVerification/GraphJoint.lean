module

public import ClosingVerification.FiveGraphs
public import ClosingVerification.CenterInverse

@[expose] public section
/-! Continuity through order two at the nominal saddle, from uniform
block estimates alone. No differentiability in the map is required. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Center
open scoped NNReal
set_option maxHeartbeats 1100000

variable {P S U : Type} [TopologicalSpace P] [NormedAddCommGroup S] [NormedAddCommGroup U]
  [NormedSpace ℝ S] [NormedSpace ℝ U] {p : P}

private theorem squeeze_jet {X F : Type} [NormedAddCommGroup F]
    (t : Filter X) (f : X → F) (g : X → ℝ) (hg : Tendsto g t (𝓝 0))
    (h : ∀ᶠ z in t, ‖f z‖ ≤ g z) : Tendsto f t (𝓝 0) := squeeze_zero_norm' h hg

theorem vanishing_jet {φ : P → S → U} {l h : P → ℝ}
    (hn : φ p = 0) (hl : Tendsto l (𝓝 p) (𝓝 0)) (hh : Tendsto h (𝓝 p) (𝓝 0))
    (hu : ∀ᶠ q in 𝓝 p, ContDiff ℝ 2 (φ q) ∧ φ q 0 = 0 ∧ 0 ≤ l q ∧
      (∀ x y, dist (φ q x) (φ q y) ≤ l q * dist x y) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (φ q)) x‖ ≤ h q) (x : S) :
    Joint φ (p,x) := by
  have ht : Tendsto (@Prod.fst P S) (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have tl := hl.comp ht
  have th := hh.comp ht
  have tx : Tendsto (fun z : P × S => ‖z.2‖) (𝓝 (p,x)) (𝓝 ‖x‖) := continuousAt_snd.norm
  have hv := ht.eventually hu
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hv] with z hz
    exact hz.1.contDiffAt
  · rw [ContinuousAt,hn,Pi.zero_apply]
    apply squeeze_zero_norm' _ (show Tendsto (fun z : P × S => l z.1 * ‖z.2‖)
      (𝓝 (p,x)) (𝓝 0) from by simpa only [zero_mul,Function.comp_apply] using tl.mul tx)
    filter_upwards [hv] with z hz
    simpa only [hz.2.1,dist_zero_right] using hz.2.2.2.1 z.2 0
  · rw [ContinuousAt,hn]
    have hz : fderiv ℝ (0 : S → U) = 0 := by ext; simp
    rw [hz,Pi.zero_apply]
    apply squeeze_zero_norm' _ tl
    filter_upwards [hv] with z hq
    have h0 : 0 ≤ l z.1 := hq.2.2.1
    exact norm_fderiv_le_of_lipschitz ℝ
      (show LipschitzWith ⟨l z.1,h0⟩ (φ z.1) from lipschitzWith_iff_dist_le_mul.mpr hq.2.2.2.1)
  · rw [ContinuousAt,hn]
    have hz : fderiv ℝ (0 : S → U) = 0 := by ext; simp
    have hz' : fderiv ℝ (0 : S → S →L[ℝ] U) = 0 := by ext; simp
    rw [hz,hz',Pi.zero_apply]
    have he : ∀ᶠ z : P × S in 𝓝 (p,x), ‖fderiv ℝ (fderiv ℝ (φ z.1)) z.2‖ ≤ (h ∘ Prod.fst) z :=
      hv.mono fun z hq => hq.2.2.2.2 z.2
    exact squeeze_jet (F := S →L[ℝ] S →L[ℝ] U) (𝓝 (p,x))
      (fun z => fderiv ℝ (fderiv ℝ (φ z.1)) z.2) (h ∘ Prod.fst) th he

variable [CompleteSpace S] [CompleteSpace U]
structure BoundsAt (T : S × U → S × U) (a b ε : ℝ≥0) : Prop where
  data : ∃ (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) (f : S × U → S) (g : S × U → U),
    T = step A B f g ∧ ‖A‖ ≤ a ∧ ‖(B.symm : U →L[ℝ] U)‖ ≤ b ∧
    ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧ f 0 = 0 ∧ g 0 = 0 ∧
    (∀ x, ‖fderiv ℝ f x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ ε) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε)

theorem block_family {T : P → S × U → S × U} {s : ℝ} {a b : ℝ≥0} {ε : P → ℝ≥0}
    (hs : 0 < s) (ha : (a:ℝ) < s) (hb : (b:ℝ) * max s (s^2) < 1)
    (he : Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0)) (he₀ : ε p = 0)
    (ht : ∀ᶠ q in 𝓝 p, BoundsAt (T q) a b (ε q)) :
    ∃ d : P → Sheet S U, (d p).fn = 0 ∧ (∀ x, Joint (fun q => (d q).fn) (p,x)) ∧
    ∀ᶠ q in 𝓝 p, ∀ x : S × U, x.2 = (d q).fn x.1 ↔ Growth s (fun i => (T q)^[i] x) := by
  let l (e : ℝ) := (b:ℝ)*e/(1-b*s)
  let h (e : ℝ) := (e + (b:ℝ)*e)*(max 1 (max s s⁻¹))^2 /
    (1-max (((a:ℝ)+e)/s) ((b:ℝ)*(max s (s^2)+e)))
  have hp : 0 < 1-(b:ℝ)*s := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) b.coe_nonneg) hb)
  have hu : 0 < 1-max (((a:ℝ)+0)/s) ((b:ℝ)*(max s (s^2)+0)) := by
    simp only [add_zero]
    exact sub_pos.mpr (max_lt (by rwa [div_lt_iff₀ hs,one_mul]) hb)
  have cl : ContinuousAt l 0 := by unfold l; fun_prop
  have ch : ContinuousAt h 0 := by unfold h; fun_prop (disch := exact hu.ne')
  have tl := cl.tendsto.comp he
  have th := ch.tendsto.comp he
  rw [show l 0 = 0 by simp [l]] at tl
  rw [show h 0 = 0 by simp [h]] at th
  have ha' : ∀ᶠ q in 𝓝 p, (a:ℝ) + ε q < s :=
    (he.eventually (gt_mem_nhds (sub_pos.mpr ha))).mono fun _ hx =>
      (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hx)
  have hb' : ∀ᶠ q in 𝓝 p, (b:ℝ)*(max s (s^2)+ε q) < 1 := by
    have hc : ContinuousAt (fun x : ℝ => (b:ℝ)*(max s (s^2)+x)) 0 := by fun_prop
    exact he.eventually (hc.eventually (gt_mem_nhds (by simpa using hb)))

  let Good (q : P) (d : Sheet S U) : Prop :=
    (∀ x y, dist (d.fn x) (d.fn y) ≤ l (ε q)*dist x y) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ d.fn) x‖ ≤ h (ε q)) ∧
    ∀ x : S × U, x.2 = d.fn x.1 ↔ Growth s (fun i => (T q)^[i] x)
  have hex : ∀ᶠ q in 𝓝 p, ∃ d, Good q d := by
    filter_upwards [ht,ha',hb',tl.eventually (eventually_le_nhds
      (show (0:ℝ) < 1/2 by norm_num))] with q hq h₁ h₂ h₃
    obtain ⟨A,B,f,g,e,hA,hB,cf,cg,f0,g0,df,dg,ff,gg⟩ := hq.data
    obtain ⟨φ,c,z,_,hess,lip,crit,_⟩ := block_graph_general hs hA hB h₁ h₂ cf cg f0 g0 df dg ff gg
    have small : ∀ x y, dist (φ x) (φ y) ≤ (1/2:ℝ) * dist x y :=
      fun x y => (lip x y).trans (mul_le_mul_of_nonneg_right h₃ dist_nonneg)
    exact ⟨⟨φ,c,z,small⟩,lip,hess,by rw [e]; exact crit⟩
  classical
  let d (q : P) := if t : ∃ d, Good q d then t.choose else hex.self_of_nhds.choose
  have hd : ∀ᶠ q in 𝓝 p, Good q (d q) := by
    filter_upwards [hex] with q hq
    simp only [d,dite_eq_left hq]
    exact hq.choose_spec
  have hn : (d p).fn = 0 := by
    funext x
    have hz := hd.self_of_nhds.1 x 0
    simp only [he₀,NNReal.coe_zero,l,mul_zero,zero_div,zero_mul,dist_le_zero] at hz
    exact hz.trans (d p).zero
  refine ⟨d,hn,fun x => vanishing_jet (p := p) (φ := fun q => (d q).fn) hn tl th ?_ x,hd.mono fun _ hq => hq.2.2⟩
  filter_upwards [hd] with q hq
  exact ⟨(d q).smooth,(d q).zero,div_nonneg (by positivity) hp.le,hq.1,hq.2.1⟩

#print axioms vanishing_jet
#print axioms block_family
end Closing.Saddle

