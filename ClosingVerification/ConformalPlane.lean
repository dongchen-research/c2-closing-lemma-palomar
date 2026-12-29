module

public import ClosingVerification.PlaneBasis
public import ClosingVerification.SaddleCoordinates

@[expose] public section
/-! Reduction of a two-dimensional weak clock in a varying family. -/
noncomputable section
open Filter Topology
namespace Closing.Saddle.Clock
set_option maxHeartbeats 1300000
variable {P : Type} [TopologicalSpace P] {p : P}

def matrix (B : V →L[ℝ] V) : Entries :=
  ⟨(B (1,0)).1,(B (0,1)).1,(B (1,0)).2,(B (0,1)).2⟩

theorem action (B : V →L[ℝ] V) (x : V) : (matrix B).action x = B x := by
  conv => rhs; rw [show x = x.1 • ((1,0):V) + x.2 • ((0,1):V) by ext <;> simp]
  rw [map_add,map_smul,map_smul]
  apply Prod.ext <;> simp [Entries.action,matrix,mul_comm]

def basis (m : Entries) : V ≃L[ℝ] V :=
  if h : 0 < m.rad ∧ m.c < 0 then m.equiv h.1 h.2 else ContinuousLinearEquiv.refl _ _

theorem prod_at {a b : P → V →L[ℝ] ℝ} (h : ContinuousAt a p) (h' : ContinuousAt b p) :
    ContinuousAt (fun q => (a q).prod (b q)) p := by
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  let J := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hI : ContinuousAt (fun _ : P => I) p := continuousAt_const
  have hJ : ContinuousAt (fun _ : P => J) p := continuousAt_const
  apply ((hI.clm_comp h).add (hJ.clm_comp h')).congr
  filter_upwards with q
  apply ContinuousLinearMap.ext
  intro x
  change (a q x, (0:ℝ)) + (0,b q x) = (a q x,b q x)
  simp

theorem regular {g : P → Entries}
    (hp : 0 < (g p).rad ∧ (g p).c < 0) (hi : (g p).basis = id)
    (hz : (g p).scale = 1)
    (ht : ContinuousAt (fun q => (g q).tilt) p) (hc : ContinuousAt (fun q => (g q).scale) p)
    (he : ∀ᶠ q in 𝓝 p, 0 < (g q).rad ∧ (g q).c < 0) :
    Coordinates p (fun q => (basis (g q)).toEquiv) := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : ContinuousAt (fun _ : P => L) p := continuousAt_const
  have hR : ContinuousAt (fun _ : P => R) p := continuousAt_const
  have hs := hc.inv₀ (by rw [hz]; exact one_ne_zero)
  have hf : ContinuousAt (fun q => (basis (g q)).toContinuousLinearMap) p := by
    have h : ContinuousAt (fun q => (L + (g q).tilt • R).prod ((g q).scale • R)) p := by
      have h₁ := hL.add (ht.smul hR)
      have h₂ := hc.smul hR
      exact prod_at h₁ h₂
    apply h.congr
    filter_upwards [he] with q hq
    rw [basis,dite_eq_left hq]
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hb : ContinuousAt (fun q => (basis (g q)).symm.toContinuousLinearMap) p := by
    have h : ContinuousAt (fun q => (L - (g q).tilt • ((g q).scale⁻¹ • R)).prod
        ((g q).scale⁻¹ • R)) p := by
      have h₂ := hs.smul hR
      have h₁ := hL.sub (ht.smul h₂)
      exact prod_at h₁ h₂
    apply h.congr
    filter_upwards [he] with q hq
    rw [basis,dite_eq_left hq]
    apply ContinuousLinearMap.ext
    intro x
    change (x.1 - (g q).tilt*((g q).scale⁻¹*x.2),(g q).scale⁻¹*x.2) =
      (x.1 - (g q).tilt*(x.2/(g q).scale),x.2/(g q).scale)
    rw [div_eq_inv_mul]
  refine ⟨?_,RegularAt.linear hf,RegularAt.linear hb⟩
  rw [basis,dite_eq_left hp]
  exact Equiv.ext (fun x => congrFun hi x)

def spin (t : ℝ) (x : V) : V :=
  (Real.cos (2*Real.pi*t)*x.1 - Real.sin (2*Real.pi*t)*x.2,
   Real.sin (2*Real.pi*t)*x.1 + Real.cos (2*Real.pi*t)*x.2)

theorem normalize {B : P → V →L[ℝ] V} {b u v : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hu : u^2+v^2=1) (h : ContinuousAt B p)
    (h₀ : matrix (B p) = ⟨-b*u,b*v,-b*v,-b*u⟩) :
    ∃ (E : P → V ≃L[ℝ] V) (γ θ : P → ℝ), Coordinates p (fun q => (E q).toEquiv) ∧
      γ p = b ∧ θ p = Real.arccos u / (2 * Real.pi) ∧
      ContinuousAt γ p ∧ ContinuousAt θ p ∧
      ∀ᶠ q in 𝓝 p, 0 < γ q ∧ ∀ x, B q (E q x) = E q ((-γ q) • spin (θ q) x) := by
  let g := fun q => matrix (B q)
  obtain ⟨h₁,h₂,h₃,h₄,_,_,h₅,h₆⟩ := (g p).nominal hb hv hu h₀
  have hL := h.clm_apply (continuousAt_const (y := ((1,0) : V)))
  have hR := h.clm_apply (continuousAt_const (y := ((0,1) : V)))
  obtain ⟨hm,hc,_,ht,hs,he⟩ := Entries.continuous_parameters (g := g)
    hL.fst hR.fst hL.snd hR.snd h₁ h₂
  refine ⟨fun q => basis (g q),fun q => (g q).modulus,fun q => (g q).turns,
    regular (g := g) ⟨h₁,h₂⟩ h₆ h₅ ht hs he,h₃,by change (g p).turns = _; rw [Entries.turns,h₄],hm,
    Entries.varies_turns (g := g) hc,?_⟩
  filter_upwards [he] with q hq
  refine ⟨((g q).norm_data hq.1).1,?_⟩
  intro x
  rw [basis,dite_eq_left hq,← action]
  change (g q).action ((g q).basis x) = (g q).basis _
  rw [(g q).change_basis hq.1,(g q).at_turns hq.1]
  rfl

#print axioms regular
#print axioms normalize
end Closing.Saddle.Clock
