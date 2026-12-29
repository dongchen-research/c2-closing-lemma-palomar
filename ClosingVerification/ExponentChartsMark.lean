module

public import ClosingVerification.ExponentCharts
public import ClosingVerification.GlobalMarks

@[expose] public section
/-! Normalized coordinates at the mark and the chain rule for every return. -/
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

def unreadMark (r : Rates) (ρ t : ℝ) (x : Model) : Ends :=
  (ρ⁻¹ * x.1.2.2.1, (t⁻¹ * x.1.1, t⁻¹ • x.2),
    t⁻¹ • (r.σ⁻¹ • (x.1.2.1 - e)), t⁻¹ • (r.lam⁻¹ • x.1.2.2.2))

def encode (r : Rates) (ρ t : ℝ) := chart true ∘ readMark r ρ t
def decode (r : Rates) (ρ t : ℝ) := unreadMark r ρ t ∘ recover true
def coord (r : Rates) (ρ t : ℝ) (g : M → M) (n : ℕ) :=
  decode r ρ t ∘ g^[n] ∘ encode r ρ t

variable {r : Rates} {ρ t : ℝ}

theorem unread_read (hρ : ρ ≠ 0) (ht : t ≠ 0) (x : Ends) :
    unreadMark r ρ t (readMark r ρ t x) = x := by
  simp [unreadMark,readMark,inv_smul_smul₀ r.hσ.ne',inv_smul_smul₀ r.hl.ne',
    inv_smul_smul₀ ht, inv_mul_cancel_left₀ hρ, inv_mul_cancel_left₀ ht]

theorem read_unread (hρ : ρ ≠ 0) (ht : t ≠ 0) (x : Model) :
    readMark r ρ t (unreadMark r ρ t x) = x := by
  simp [unreadMark,readMark,smul_inv_smul₀ r.hσ.ne',smul_inv_smul₀ r.hl.ne',
    smul_inv_smul₀ ht, mul_inv_cancel_left₀ hρ, mul_inv_cancel_left₀ ht]

theorem decode_encode (hρ : ρ ≠ 0) (ht : t ≠ 0) (x : Ends) :
    decode r ρ t (encode r ρ t x) = x := by
  simp only [decode,encode,Function.comp_apply,recover_chart,unread_read hρ ht]

theorem encode_decode (hρ : ρ ≠ 0) (ht : t ≠ 0) {x : M} (hx : x ∈ north) :
    encode r ρ t (decode r ρ t x) = x := by
  simp only [decode,encode,Function.comp_apply,read_unread hρ ht,chart_recover true hx]

theorem encode_north (r : Rates) (ρ t : ℝ) (x : Ends) : encode r ρ t x ∈ north :=
  chart_north _ _

theorem encode_cont (r : Rates) (ρ t : ℝ) : Continuous (encode r ρ t) :=
  (chart_cont _).comp (readMark_cont r ρ t)

theorem unread_smooth (r : Rates) (ρ t : ℝ) : ContDiff ℝ ∞ (unreadMark r ρ t) := by
  unfold unreadMark
  fun_prop

theorem read_smooth (r : Rates) (ρ t : ℝ) : ContDiff ℝ ∞ (readMark r ρ t) := by
  unfold readMark
  fun_prop

theorem decode_cont (r : Rates) (ρ t : ℝ) {x : M} (hx : x ∈ north) :
    ContinuousAt (decode r ρ t) x :=
  (unread_smooth r ρ t).continuous.continuousAt.comp (recover_cont _ hx)

theorem iterate_smooth (r : Rates) (ρ t : ℝ) (g : Global.Diff) (n : ℕ) :
    ContDiff ℝ 2 (embed ∘ g^[n] ∘ encode r ρ t) := by
  induction n with
  | zero => exact ((chart_smooth true).comp (read_smooth r ρ t)).of_le (by decide)
  | succ n ih =>
    have he : embed ∘ g^[n+1] ∘ encode r ρ t = radial g ∘ embed ∘ g^[n] ∘ encode r ρ t := by
      funext x
      simp only [Function.comp_apply,Function.iterate_succ_apply',radial_embed]
    rw [he]
    exact contDiff_iff_contDiffAt.mpr fun x => (g.forward _).comp x ih.contDiffAt

theorem coord_smooth {g : Global.Diff} {n : ℕ} {x : Ends}
    (hx : g^[n] (encode r ρ t x) ∈ north) :
    ContDiffAt ℝ 2 (coord r ρ t g n) x := by
  have he : coord r ρ t g n =
      unreadMark r ρ t ∘ (recover true ∘ retract) ∘ embed ∘ g^[n] ∘ encode r ρ t := by
    funext z
    simp only [coord,decode,Function.comp_apply,retract_embed]
  rw [he]
  exact ((unread_smooth r ρ t).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x
    (((recover_smooth true hx).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp x
      (iterate_smooth r ρ t g n).contDiffAt)

theorem coord_deriv_cont {g : Global.Diff} {n : ℕ} {x : Ends}
    (hx : g^[n] (encode r ρ t x) ∈ north) :
    ContinuousAt (fderiv ℝ (coord r ρ t g n)) x :=
  (coord_smooth hx).continuousAt_fderiv (by decide)

theorem coord_fderiv_add (hρ : ρ ≠ 0) (ht : t ≠ 0)
    {g : Global.Diff} {n m : ℕ} {x y z : Ends}
    (hx : g^[n] (encode r ρ t x) = encode r ρ t y)
    (hy : g^[m] (encode r ρ t y) = encode r ρ t z) :
    fderiv ℝ (coord r ρ t g (n+m)) x =
      (fderiv ℝ (coord r ρ t g m) y).comp (fderiv ℝ (coord r ρ t g n) x) := by
  have hn : g^[n] (encode r ρ t x) ∈ north := by rw [hx]; exact encode_north _ _ _ _
  have hm : g^[m] (encode r ρ t y) ∈ north := by rw [hy]; exact encode_north _ _ _ _
  have he : coord r ρ t g n x = y := by
    simp only [coord,Function.comp_apply,hx,decode_encode hρ ht]
  have hv : coord r ρ t g (n+m) =ᶠ[𝓝 x] coord r ρ t g m ∘ coord r ρ t g n := by
    have ha : Continuous (g^[n] ∘ encode r ρ t) :=
      (g.homeo.continuous.iterate n).comp (encode_cont r ρ t)
    filter_upwards [ha.continuousAt (open_north.mem_nhds hn)] with w hw
    change g^[n] (encode r ρ t w) ∈ north at hw
    simp only [coord,Function.comp_apply,Nat.add_comm n m,Function.iterate_add_apply,
      encode_decode hρ ht hw]
  have hd : DifferentiableAt ℝ (coord r ρ t g m) (coord r ρ t g n x) := by
    rw [he]
    exact (coord_smooth (g := g) hm).differentiableAt (by decide)
  rw [hv.fderiv_eq,fderiv_comp x hd ((coord_smooth (g := g) hn).differentiableAt (by decide)),he]


