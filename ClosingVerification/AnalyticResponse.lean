module

public import ClosingVerification.ResponsePhase

@[expose] public section
/-! Detection without a finite sample condition. -/
noncomputable section
namespace Closing.Angular.System
variable (D : System)

def Rigidity : Prop :=
  ∀ J : ErrorMap, ∀ s : ℝ, (∀ z, D.response J z = s) → ∃ c, D.translate c = J

theorem analytic_iff (hc : D.Contacts) (hrig : D.Rigidity) (J : ErrorMap) (s : ℝ) :
    (∀ z, D.response J z = s) ↔ (∃ c, D.translate c = J) ∧ s = 0 := by
  constructor
  · intro h
    obtain ⟨c,he⟩ := hrig J s h
    refine ⟨⟨c,he⟩,?_⟩
    rw [← h (angles 0),← he,D.translate_zero hc,Pi.zero_apply]
  · rintro ⟨⟨c,rfl⟩,rfl⟩ z
    rw [D.translate_zero hc, Pi.zero_apply]

theorem height_zero_analytic (ha : D.NoAxis) (hc : D.Contacts) (hrig : D.Rigidity) (μ : Y)
    (h : ∀ i, D.response (fun _ => μ) i = 0) : μ = 0 := by
  have hh : ∀ i, D.response (height μ) i = 0 := by
    intro i
    simpa [height, response, A] using h i
  obtain ⟨⟨c,hc'⟩,_⟩ := (D.analytic_iff hc hrig (height μ) 0).mp hh
  have hv : D.B (uAxis c) (uAxis c) = 0 := by
    change D.translate c (uAxis c) = 0
    rw [hc']
    simp [height, uAxis]
  have hc0 := (ha 0 c ((D.G_zero_iff _).2 hv)).2
  rw [hc0, map_zero] at hc'
  have hμ := congrArg (fun f : ErrorMap => f hAxis) hc'.symm
  simpa [hAxis, height] using hμ

theorem constant_error_injective_analytic (ha : D.NoAxis) (hc : D.Contacts) (hrig : D.Rigidity) :
    Function.Injective (fun μ : Y => D.response (fun _ => μ)) := by
  intro μ ν h
  change D.response (fun _ => μ) = D.response (fun _ => ν) at h
  apply sub_eq_zero.mp
  apply D.height_zero_analytic ha hc hrig
  intro i
  change D.response ((fun _ : V => μ) - (fun _ : V => ν)) i = 0
  rw [map_sub, h, sub_self, Pi.zero_apply]

theorem radial_nonzero_analytic (ha : D.NoAxis) (hc : D.Contacts) (hrig : D.Rigidity) :
    ∃ i, D.response D.radial i ≠ 0 := by
  by_contra hn
  have hrad (i : Direction) : D.response D.radial i = 0 := by
    by_contra h
    exact hn ⟨i,h⟩
  have hh (i : Direction) : D.response (D.B.flip hAxis) i = 0 := by
    have h := D.radial_balance hc i
    rwa [hrad i, zero_add] at h
  obtain ⟨⟨c,he⟩,_⟩ := (D.analytic_iff hc hrig (D.B.flip hAxis) 0).mp hh
  let q : V := (1,0,-c)
  have heq : D.B q (uAxis c) = D.B q hAxis := congrArg (fun f : ErrorMap => f q) he
  have dec : hAxis - uAxis c = q := by ext <;> simp [hAxis, uAxis, q]
  have hq : D.B q q = 0 := by
    calc
      D.B q q = D.B q (hAxis - uAxis c) := by rw [dec]
      _ = 0 := by rw [map_sub, heq, sub_self]
  exact one_ne_zero (ha 1 (-c) ((D.G_zero_iff q).2 hq)).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Z : Type} [TopologicalSpace Z] (param : Z → Direction)

theorem detect_analytic (hr : D.Regular param) (hp : Function.Surjective param)
    (ι : E →ₗ[ℝ] ErrorMap) (hinj : Function.Injective ι)
    (hdisj : Disjoint (LinearMap.range ι) (LinearMap.range D.translate))
    (ha : D.NoAxis) (hc : D.Contacts) (hrig : D.Rigidity) :
    Closing.Phase.Detect (D.phaseResponse param hr ι) := by
  constructor
  · obtain ⟨i, h⟩ := D.radial_nonzero_analytic ha hc hrig
    obtain ⟨z, hz⟩ := hp i
    refine ⟨z, ?_⟩
    change -D.response D.radial (param z) ≠ 0
    rw [hz]
    exact neg_ne_zero.mpr h
  · intro u c h
    have hv (z : Direction) : D.response (ι u) z = -c := by
      obtain ⟨w,rfl⟩ := hp z
      have hw : -D.response (ι u) (param w) = c := h w
      exact neg_eq_iff_eq_neg.mp hw
    obtain ⟨⟨a,ha'⟩,_⟩ := (D.analytic_iff hc hrig (ι u) (-c)).mp hv
    apply hinj
    rw [map_zero]
    exact Submodule.disjoint_def.mp hdisj (ι u) ⟨u,rfl⟩ ⟨a,ha'⟩
  · intro μ h
    apply D.height_zero_analytic ha hc hrig
    intro i
    obtain ⟨z, hz⟩ := hp i
    have hμ : -D.response (fun _ => μ) (param z) = 0 := h z
    rw [hz] at hμ
    exact neg_eq_zero.mp hμ



#print axioms detect_analytic
#print axioms constant_error_injective_analytic
end Closing.Angular.System
