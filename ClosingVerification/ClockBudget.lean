module

public import ClosingVerification.PassageDecay
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section
/-! Choose the saddle perturbation tolerance before the orbit or its
length. Both endpoint budgets tend to zero at the nominal map. -/
noncomputable section
namespace Closing.Local.Split
open Passage Filter Topology Set
open scoped NNReal
set_option maxHeartbeats 1200000

def weakCost (β A σ C D R ε : ℝ) : ℝ :=
  let η := ε*(1 + stableFactor ε β R*C)
  Real.exp (2*η*R) * (2*η*(R*D + 2*((A*σ/β)/(1-A*σ/β))))

structure Budget (β A σ C D R ε t : ℝ) : Prop where
  hb : 0 < β
  ha : 0 < A
  stable : β < 1/2
  unstable : A⁻¹ < 1/2
  fast : A*σ < β
  gap : 1/2+2*ε < 1
  data : C+C < (1-(1/2+2*ε))*R
  mass : A⁻¹*ε*R < 1/2
  strong : σ*ε < 1
  small : ε*(1+stableFactor ε β R*C)*R < 1/2
  clock : ε*stableFactor ε β R/β*R < t/2
  scalar : weakCost β A σ C D R ε < t

variable {P : Type} [TopologicalSpace P] {p : P} {β A : P → ℝ}
    {σ C D R ε t : ℝ}

theorem budget_eventually (hβ : ContinuousAt β p) (hA : ContinuousAt A p)
    {u : P → ℝ} (hu : ContinuousAt u p) (h : Budget (β p) (A p) σ C D R (u p) t) :
    ∀ᶠ q in 𝓝 p, Budget (β q) (A q) σ C D R (u q) t := by
  have hb := h.hb
  have ha := h.ha
  have hi : ContinuousAt (fun q => (A q)⁻¹) p := hA.inv₀ ha.ne'
  have hj : ContinuousAt (fun q => stableFactor (u q) (β q) R) p :=
    (Real.continuous_exp.continuousAt.comp ((hu.mul_const R).div hβ hb.ne')).mul_const R
  have hf : ContinuousAt (fun q => A q * σ / β q) p := (hA.mul_const _).div hβ hb.ne'
  have hd : 0 < 1 - A p*σ/β p := sub_pos.mpr ((div_lt_one hb).mpr h.fast)
  have hk := hf.div (continuousAt_const.sub hf) hd.ne'
  have hη : ContinuousAt (fun q => u q * (1 + stableFactor (u q) (β q) R*C)) p :=
    hu.mul (continuousAt_const.add (hj.mul_const _))
  have hw : ContinuousAt (fun q => weakCost (β q) (A q) σ C D R (u q)) p :=
    (Real.continuous_exp.continuousAt.comp (((continuousAt_const (y := (2:ℝ))).mul hη).mul_const R)).mul
      (((continuousAt_const (y := (2:ℝ))).mul hη).mul ((continuousAt_const (y := R*D)).add ((continuousAt_const (y := (2:ℝ))).mul hk)))
  have hg : ContinuousAt (fun q => 1/2+2*u q) p :=
    continuousAt_const.add (continuousAt_const.mul hu)
  have hdata : ContinuousAt (fun q => (1-(1/2+2*u q))*R) p :=
    (continuousAt_const.sub hg).mul_const _
  have hc := ((hu.mul hj).div hβ hb.ne').mul_const R
  have hmass := (hi.mul hu).mul_const R
  have hstrong : ContinuousAt (fun q => σ * u q) p := continuousAt_const.mul hu
  have hfast : ContinuousAt (fun q => β q - A q*σ) p := hβ.sub (hA.mul_const _)
  filter_upwards [hβ.eventually (lt_mem_nhds hb),
    hA.eventually (lt_mem_nhds ha),
    hβ.eventually (gt_mem_nhds h.stable),
    hi.eventually (gt_mem_nhds h.unstable),
    hfast.eventually (lt_mem_nhds (sub_pos.mpr h.fast)),
    hg.eventually (gt_mem_nhds h.gap),
    hdata.eventually (lt_mem_nhds h.data),
    hmass.eventually (gt_mem_nhds h.mass),
    hstrong.eventually (gt_mem_nhds h.strong),
    (hη.mul_const R).eventually (gt_mem_nhds h.small),
    hc.eventually (gt_mem_nhds h.clock),
    hw.eventually (gt_mem_nhds h.scalar)] with q a b c d e f g j k l m n
  exact ⟨a,b,c,d,sub_pos.mp e,f,g,j,k,l,m,n⟩

theorem budget (hβ : ContinuousAt β p) (hA : ContinuousAt A p)
    (hb : 0 < β p) (ha : 0 < A p) (hb' : β p < 1/2) (ha' : (A p)⁻¹ < 1/2)
    (hσ : A p*σ < β p) (hC : 0 < C) (D : ℝ) (ht : 0 < t) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ᶠ q in 𝓝 p, Budget (β q) (A q) σ C D (8*C) ε t := by
  have h₀ : Budget (β p) (A p) σ C D (8*C) 0 t := by
    refine ⟨hb,ha,hb',ha',hσ,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [weakCost,zero_mul,mul_zero,add_zero,zero_div,Real.exp_zero] <;> linarith
  have hh : ∀ᶠ z : ℝ in 𝓝 0, Budget (β p) (A p) σ C D (8*C) z t :=
    budget_eventually (β := fun _ => β p) (A := fun _ => A p) (u := id)
      continuousAt_const continuousAt_const continuousAt_id h₀
  have hpos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨e,he,he'⟩ := (hpos.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨e,le_of_lt he⟩,he,?_⟩
  exact budget_eventually hβ hA (u := fun _ => e) continuousAt_const he'

#print axioms budget
end Closing.Local.Split
