module

public import ClosingVerification.StripObservedActual
public import ClosingVerification.AuxMap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The constants, derivatives and signed observations of the extended
mixed inverse are those of the seed used by the exclusion argument. -/
noncomputable section
namespace Closing.StripObserved
open Filter Set Topology Function Metric
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global Local.Split
open StripPeriodic StripDomain StripOrbit StripGate Filtration Carry
set_option maxHeartbeats 1600000

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff} {i : ℕ}

def level (c : Verified a p C) (z : Fold.ClockSeed a p) (g : Global.Diff) (i : ℕ) :=
  Switch.atLevel s (c.recentered.seed (s^4) z.β z.θ z.ratio g) i 0

structure IdentityAt (e : Extension a p C) (g : Global.Diff)
    (o : Angular.V) (h θ ρ : ℝ) (k : ℕ) (x : StripStep.Entry) : Prop where
  nonzero : h ≠ 0
  zeroP : o.1 = 0
  zeroQ : o.2.1 = 0
  input : (Local.physical (s^4) o).2.2.1 / h = -(s^5*Window.U x)
  output : (Local.physical (s^4) o).2.2.2 0 / h = s^5*Window.W x
  radial : ρ^k = 1+s^9*(Window.jet x).2.2
  direction : (rotation θ)^[k] (zRead Local.e) = zRead (System.angles (Window.z x)).val
  value : (h^2)⁻¹ • e.scalar g o = s^9 • (Window.jet x).1
  derivative : h⁻¹ • fderiv ℝ (e.scalar g) o = s^9 • jmap d (Window.jet x).2.1

theorem IdentityAt.linear {o : Angular.V} {h θ ρ : ℝ} {k : ℕ} {x : StripStep.Entry}
    (hi : IdentityAt e g o h θ ρ k x) (v : Angular.V) :
    h⁻¹ • fderiv ℝ (e.scalar g) o v = s^9 • d.ι (Window.jet x).2.1 v :=
  congrArg (fun L : Angular.V →L[ℝ] Angular.Y => L v) hi.derivative

theorem identity_at (c : Verified a p C) (z : Fold.ClockSeed a p)
    (w : Center.Result d (nominal a p) e.scalar)
    (hs : w.shift = c.recentered.shift) (hj : w.J = c.recentered.J)
    (hm : w.μ g = c.recentered.μ g)
    (hc : fderiv ℝ (e.scalar g) (axis (w.shift g)) = jmap d (w.J g))
    (hb : z.β g ≠ 0) (i : ℕ) :
    IdentityAt e g (axis (w.shift g)) ((-z.β g)^(i+1))
      (z.θ g) (z.ratio g) (i+1) (level c z g i) := by
  let x := level c z g i
  let h := (-z.β g)^(i+1)
  have ht := c.recentered.observe_depth (s^4) z.β z.θ z.ratio g s a.scale.pos.ne' hb i 0 0
  simp only [Center.Result.input,map_zero,smul_zero,add_zero,Center.observe_zero] at ht
  have h₁ : h⁻¹*(0-(Local.physical (s^4) (axis (w.shift g))).2.2.1) = s^5*Window.U x := by
    rw [hs]; exact congrArg Prod.fst ht
  have h₂ : h⁻¹*(Local.physical (s^4) (axis (w.shift g))).2.2.2 0 = s^5*Window.W x := by
    rw [hs]; exact congrArg Prod.snd ht
  have he := c.recentered.jet_depth (s^4) z.β z.θ z.ratio g s a.scale.pos.ne' i 0
  have h₃ : s^9*(Window.jet x).2.2 = z.ratio g^(i+1)-1 := congrArg (fun u => u.2.2) he
  have h₄ : s^9 • (Window.jet x).1 = (h^2)⁻¹ • c.recentered.μ g := congrArg Prod.fst he
  have h₅ : s^9 • (Window.jet x).2.1 = h⁻¹ • c.recentered.J g := congrArg (fun u => u.2.1) he
  refine ⟨pow_ne_zero _ (neg_ne_zero.mpr hb),rfl,rfl,?_,?_,?_,
    (angular_power (z.θ g) (i+1)).symm,?_,?_⟩
  · rw [div_eq_inv_mul]
    change h⁻¹*_ = -(s^5*Window.U x)
    rw [← h₁,zero_sub,mul_neg,neg_neg]
  · rw [div_eq_inv_mul]; exact h₂
  · exact (by rw [h₃];ring : z.ratio g^(i+1) = 1+s^9*(Window.jet x).2.2)
  · rw [w.value,hm];exact h₄.symm
  · rw [hc,hj,← map_smul,← map_smul]
    exact congrArg (jmap d) h₅.symm

theorem capture_seed (c : Verified a p C) (z : Fold.ClockSeed a p)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) :
    ∃ (e : Extension a p C) (w : Center.Result d (nominal a p) e.scalar),
      w.shift = c.recentered.shift ∧ w.J = c.recentered.J ∧
      ∀ᶠ g in 𝓝 (nominal a p), w.μ g = c.recentered.μ g ∧ Captures e g ∧
        ∀ i, IdentityAt e g (axis (w.shift g)) ((-z.β g)^(i+1))
          (z.θ g) (z.ratio g) (i+1) (level c z g i) := by
  obtain ⟨e,w,hs,hj,he⟩ := capture hP c.toSolution
  refine ⟨e,w,hs,hj,?_⟩
  have hb : 0 < z.β (nominal a p) := z.nominal.1.symm ▸ (a.rate ▸ a.r.hb : 0 < b)
  filter_upwards [he,w.center,z.varies.1.eventually (lt_mem_nhds hb)] with g hg hc hβ
  exact ⟨hg.1,hg.2,identity_at c z w hs hj hg.1 hc hβ.ne'⟩

#print axioms IdentityAt.linear
#print axioms identity_at
#print axioms capture_seed

end Closing.StripObserved
