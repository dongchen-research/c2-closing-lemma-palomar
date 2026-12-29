module

public import ClosingVerification.MovingFrame

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The mixed map has jointly continuous spatial jets up to order two
in the topology on all C² perturbations of the compactified diffeomorphism. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Closing.Mixed
open Center Local Local.Escape Local.Escape.FilterData Global Angular

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem read_joint : Joint C.read (nominal a p,0) :=
  (nearby a p C).self_of_nhds.1

theorem mixed_joint : Joint C.replace (nominal a p,0) :=
  (nearby a p C).self_of_nhds.2

def atZero (r : ℝ) (z : V) : Model := (Local.physical r z,0)

theorem atZero_smooth (r : ℝ) : ContDiff ℝ ∞ (atZero r) :=
  (smooth_physical r).prodMk contDiff_const

theorem atZero_zero (r : ℝ) : atZero r 0 = 0 := by
  have hx : Local.physical r 0 = 0 := by
    simp [Local.physical,X₀,X₁,Y₀,Y₁,Quadrics.M₁,Quadrics.M₂]
    exact cons_tail (0 : Y)
  rw [atZero,hx]; rfl

def measure {f : Global.Diff} (C : Frame f) (r : ℝ) (u : Global.Diff → Model → Model) (g : Global.Diff) (z : V) : Y :=
  (C.read g (u g (atZero r z))).1.2.2.2

variable {u : Global.Diff → Model → Model}

theorem measure_nominal (hi : u (nominal a p) =ᶠ[𝓝 0] id) :
    measure C (s^4) u (nominal a p) =ᶠ[𝓝 0] d.system.G := by
  have ht : Tendsto (atZero (s^4)) (𝓝 0) (𝓝 0) := by
    simpa only [atZero_zero] using (atZero_smooth (s^4)).continuous.tendsto 0
  filter_upwards [ht.eventually hi,ht.eventually (frame_step a p C)] with z h k
  unfold measure
  rw [h,id,k,step_eq]
  change Gph d.B (s^4) (Local.physical (s^4) z) - 0 = _
  rw [Gph,inverse_physical (by linarith [a.scale.shift]),sub_zero]
  rfl

theorem measure_joint (hi : u (nominal a p) =ᶠ[𝓝 0] id)
    (hj : Joint u (nominal a p,0)) : Joint (measure C (s^4) u) (nominal a p,0) := by
  let L : Model → Y := fun x => x.1.2.2.2
  have hL : ContDiff ℝ 2 L := by unfold L; fun_prop
  have h₀ : Joint (fun _ : Global.Diff => atZero (s^4)) (nominal a p,0) :=
    Joint.const ((atZero_smooth _).contDiffAt.of_le (by decide))
  have h₁ : Joint u (nominal a p,atZero (s^4) 0) := by rw [atZero_zero]; exact hj
  have h₂ : Joint C.read (nominal a p,u (nominal a p) (atZero (s^4) 0)) := by
    rw [atZero_zero,hi.self_of_nhds,id]
    exact read_joint a p C
  have h₃ : Joint (fun _ : Global.Diff => L)
      (nominal a p,C.read (nominal a p) (u (nominal a p) (atZero (s^4) 0))) :=
    Joint.const hL.contDiffAt
  exact ((h₀.comp h₁).comp h₂).comp h₃

theorem centered_family (hi : u (nominal a p) =ᶠ[𝓝 0] id) (hj : Joint u (nominal a p,0)) :
    Center.Family d (nominal a p) (measure C (s^4) u) := by
  have h := measure_joint a p C hi hj
  exact ⟨measure_nominal a p C hi,h.value,h.first,h.second,
    h.smooth.mono (fun _ hz => ⟨first_diff hz,second_diff hz⟩)⟩
#print axioms mixed_joint
#print axioms centered_family
end Closing.Mixed
