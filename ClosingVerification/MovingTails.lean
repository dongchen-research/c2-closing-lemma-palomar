module

public import ClosingVerification.StrongDerivative
public import ClosingVerification.MixedTails

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Strong estimates in the coordinates used to read the switch.
The hypotheses on the saddle are restricted to the one-step planes and
the two-jet regularity of the frame. The depth and both lengths are
chosen after the perturbation neighborhood. -/
noncomputable section
open Filter Topology Set
namespace Closing.Mixed
open Center Local Local.Escape Local.Escape.FilterData Global Angular
set_option maxHeartbeats 1800000

namespace Frame
variable {f : Global.Diff} (C : Frame f)

def dropP (x : Model) : Model := (x.1,0)
def dropQ (x : Model) : Model := ((x.1.1,x.1.2.1,x.1.2.2.1,0),x.2)

theorem distP (x : Model) : ‖x-dropP x‖ = ‖x.2‖ := by
  simp [dropP, Prod.norm_def]

theorem distQ (x : Model) : ‖x-dropQ x‖ = ‖x.1.2.2.2‖ := by
  rcases x with ⟨⟨y,z,t,W⟩,l⟩
  simp [dropQ, Prod.norm_def]

/-- The coordinate slices used in the mean value theorem stay in
the chart. Only the corresponding strong component has to vanish. -/
def Planes (g : Global.Diff) (L V : Set Model) : Prop :=
  (∀ x ∈ L, dropP x ∈ L ∧ C.strongP g (dropP x) = 0) ∧
  (∀ x ∈ V, dropQ x ∈ V ∧ C.strongQ g (dropQ x) = 0)

def stay (E : Model ≃ Model) (g : Global.Diff) (q : Bool) (L : Set Model)
    (n : ℕ) (X : ℕ → Model) : Prop :=
  ∀ i < n, X i ∈ L ∧ X (i+1) = E (localMap q q g (E.symm (X i)))

theorem decay {L : Set Model} (hc : Convex ℝ L) (F π : Model → Y)
    (drop : Model → Model) (he : ∀ x, ‖x-drop x‖ = ‖π x‖)
    (hz : ∀ x ∈ L, drop x ∈ L ∧ F (drop x) = 0)
    {lam D : ℝ} (hl : 0 ≤ lam)
    (hd : ∀ x ∈ L, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ lam)
    (X : ℕ → Model) {n : ℕ}
    (hx : ∀ i < n, X i ∈ L ∧ π (X (i+1)) = F (X i))
    (h₀ : ‖π (X 0)‖ ≤ D) :
    ‖π (X n)‖ ≤ D * lam^n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have hi := ih (fun i h => hx i (by omega))
    obtain ⟨hm,hs⟩ := hx n (by omega)
    obtain ⟨hm',hz'⟩ := hz _ hm
    have hb := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun x h => (hd x h).1) (fun x h => (hd x h).2) hm' hm
    rw [hz',sub_zero,he] at hb
    rw [hs,pow_succ,← mul_assoc,mul_comm _ lam]
    exact hb.trans (mul_le_mul_of_nonneg_left hi hl)
end Frame

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s}
  {C : Frame (nominal a p)} (c : Solution a p C)

open Closing.Mixed.Frame

/-- At a genuine switch near the origin, the mixed inverse recovers the
same P point, so the strong output on the Q side is the solved one. -/
theorem Solution.at_switch :
    ∃ U ∈ 𝓝 (0 : Model), ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ U,
    ∀ (A : Angular.V) (y : Y), C.replace g z = Solution.insert (s^4) (A,y) →
      c.full g (A,y) = (C.read g z).1.2.2.2 := by
  obtain ⟨W,hW,U,hU,h⟩ := mem_nhds_prod_iff.mp c.solves
  refine ⟨U,hU,?_⟩
  filter_upwards [hW] with g hg
  intro z hz A y he
  have hi : c.u g (C.replace g z) = z :=
    (h (show (g,z) ∈ W ×ˢ U from ⟨hg,hz⟩)).2
  unfold Solution.full
  rw [← he,hi]

/-- Uniform in depth i and in the two independently chosen stay lengths.
All geometric hypotheses refer to individual steps and fixed boxes. -/
theorem Solution.all_depths (β θ ratio : Global.Diff → ℝ)
    {L U : Set Model} (hL : IsCompact L) (hU : IsCompact U)
    (hiL : L ⊆ inner (form a p) R 1) (hiU : U ⊆ inner (form a p) R 3)
    (hcL : Convex ℝ L) (hcQ : Convex ℝ ((form a p).step 3 '' U))
    (hP : ∀ x, Joint (fun g x => C.P g x) (nominal a p,x))
    (hQ : ∀ x, Joint (fun g x => (C.Q g).symm x) (nominal a p,x))
    {lam D : ℝ} (hl : a.r.lam < lam) (hu : lam ≤ 1) (hd : 0 ≤ D)
    (hr : lam ≤ (b/2)^2) (hb : D * lam ≤ s^9/3 * (b/2)^2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ W ∈ 𝓝 (0 : Model), ∀ᶠ g in 𝓝 (nominal a p),
    b/2 ≤ β g → C.Planes g L ((form a p).step 3 '' U) →
    ∀ (i n m : ℕ), i+1 ≤ n → i+1 ≤ m →
    ∀ (v : Switch.Tail) (x : Concrete.V) (P Q : ℕ → Model) (z : Model),
      let t := (-β g)^(i+1)
      let A := c.recentered.input g t x
      c.good β θ ratio g i v →
      stay (C.P g) g false L n P →
      stay (C.Q g) (reverseDiff g) true ((form a p).step 3 '' U) m Q →
      ‖(P 0).2‖ ≤ D → ‖(Q 0).1.2.2.2‖ ≤ D →
      z ∈ W → P n = prep z → Q m = C.read g z →
      (C.replace g z).1 = Local.physical (s^4) A →
      ‖(A,(P n).2)‖ ≤ ρ → c.recentered.Fits g t x (2*s^9) := by
  obtain ⟨ρ,hρ,hs⟩ := c.fits_from_decay β θ ratio
  obtain ⟨W,hW,hw⟩ := c.at_switch
  refine ⟨ρ,hρ,W,hW,?_⟩
  filter_upwards [Frame.strong_derivative a p C hL hU hiL hiU hP hQ hl,hs,hw] with g hj hf hk
  intro hg hp i n m hn hm v x P Q z t A hgood h₁ h₂ hi hj₀ hz hprep hread hrepl hc
  have hpos := (a.r.hl.trans hl).le
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hs₀ := a.scale.pos
  have hsq : (b/2)^2 ≤ (β g)^2 := by nlinarith
  apply hf i n m v x (P n).2 D lam hgood hc hpos hu (hr.trans hsq) hd
    (hb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) hn hm
  · apply Frame.decay hcL (C.strongP g) Prod.snd dropP distP hp.1 hpos hj.1 P _ hi
    intro j h
    refine ⟨(h₁ j h).1,?_⟩
    rw [(h₁ j h).2]
    rfl
  · have he : C.replace g z = Solution.insert (s^4) (A,(P n).2) := by
      refine Prod.ext hrepl ?_
      change z.2 + 0 = (P n).2
      rw [add_zero,hprep]
      rfl
    rw [hk z hz A (P n).2 he,← hread]
    apply Frame.decay hcQ (C.strongQ g) (fun y => y.1.2.2.2) dropQ distQ hp.2
      hpos hj.2 Q _ hj₀
    intro j h
    refine ⟨(h₂ j h).1,?_⟩
    rw [(h₂ j h).2]
    rfl

#print axioms Frame.decay
#print axioms Solution.at_switch
#print axioms Solution.all_depths
end Closing.Mixed

