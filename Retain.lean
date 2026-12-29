module

public import Fibers
public import SmoothSys

@[expose] public section
open Filter Topology
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular
open Closing.ExplicitOval (data)
set_option linter.concreteInstances false
set_option maxHeartbeats 1500000

def Stable (Δ : ℝ) (x : Pars) : Prop :=
  ∀ (des : Design),
    letI : Design := des
    letI := data (x .g) (x .del)
    Matching (lifts x) (x .g) (x .del) (x .tau) (x .nu) →
    lifts x .del ≠ 0 → 0 < x .nu →
    Moving.Slopes (lifts x) →
    (∀ i, Oval.Properties Δ (x .tau) i) →
    Geometric Δ (x .tau) (x .nu) (sys x)

theorem persists (Δ τ ρ c L : ℝ) (_hΔ : 0 < Δ) (_hs : 100*Δ < 1/10000)
    (_ht : 0 < τ) (_ht' : τ ≤ 1/1073741824) (_hr : 0 < ρ) (_hr' : ρ ≤ 1/128)
    (hc : 0 ≤ c) (h : Starting.Geometric Δ τ ρ (Starting.Homogeneous.system ρ τ c 150 L)) :
    ∀ᶠ x in 𝓝 (base τ ρ c L), Stable Δ x := by
  have he : initial c L (base τ ρ c L) = sys (base τ ρ c L) := by rw [initial,specP_id]
  have h₀ : Starting.Geometric Δ τ ρ (initial c L (base τ ρ c L)) := by rwa [he,same]
  have hG := smooth_initial τ ρ c L
  obtain ⟨_,_,hi⟩ := Starting.Geometric.moving_if (base τ ρ c L)
    (initial c L) (initial c L) h₀ rfl hG hG
    (Eventually.of_forall fun _ => Sample.scale_quad _ _) avoid avoid_open (avoid_base h)
  obtain ⟨C,hC,hp⟩ := Starting.Geometric.moving_if (base τ ρ c L)
    (initial c L) sys h₀ he hG (smooth_sys τ ρ c L)
    (Eventually.of_forall fun _ => Sample.scale_quad _ _) avoid avoid_open (avoid_base h)
  filter_upwards [hi,hp] with x ia pa
  intro des
  letI : Design := des
  letI : OvalData := data (x .g) (x .del)
  intro H hd hn hsl ho
  have hν : lifts x .nu ≠ 0 := by simpa [lifts] using hn.ne'
  have hi' := (ia (fun _ _ _ hq => hq)).2
  have back (z : Concrete.Z) (hu : ‖z‖=1) (w : Concrete.U)
      (hw : initial c L x (1,z,w) = 0) :
      ∃ i : Oval.Label, ∃ y ∈ Oval.component (x .tau) i,
        w = Geometry.param (x .tau) (x .nu) z i y := by
    have hz : (z 0)^2+(z 1)^2 = 1 := by
      simpa [Fin.sum_univ_two,hu] using (EuclideanSpace.real_norm_sq_eq z).symm
    have hne := ((hi' z hu w).2 hw).2.2
    obtain ⟨i,y,hy,hw'⟩ := H.converse (recovered c L x z w hu hw) hd hν hsl hc hz hne
    exact ⟨i,y,hy,congrArg (WithLp.toLp 2) hw'⟩
  have hsub (z : Concrete.Z) (hu : ‖z‖=1) (w : Concrete.U) (hw : initial c L x (1,z,w)=0) :
      sys x (1,z,w) = 0 := by
    obtain ⟨i,y,hy,rfl⟩ := back z hu w hw
    exact forward H hd z hu i y hy
  obtain ⟨hb,hj⟩ := pa hsub
  refine ⟨Sample.scale_quad _ _,⟨C,hC,hb⟩,ho,Geometry.readings_param _ _,?_,?_⟩
  · intro z hu w
    constructor
    · exact fun hw => back z hu w ((hj z hu w).1.mpr hw)
    · rintro ⟨i,y,hy,rfl⟩
      exact forward H hd z hu i y hy
  · exact fun z hu w hw => ((hj z hu w).2 hw).2.1

#print axioms persists
end C2.Transfer.Nominal
