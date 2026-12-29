module

public import OvalGraph
public import OvalNeighborhood

@[expose] public section
/-! Uniformly valid geometric data for the dynamical construction. -/
noncomputable section
namespace Closing.ExplicitOval
open Filter Topology Quadrics DigitsReal
open scoped ContDiff
set_option linter.concreteInstances false

theorem properties [des : Design] (g δ τ Δ : ℝ) (i : Oval.Label)
    (hg : 0 < g) (ht : 0 < τ)
    (h : (coeff des.lam ell g i.1).good (des.C i.2) τ Δ) :
    @Oval.Properties des (data g δ) Δ τ i := by
  let k := coeff des.lam ell g i.1
  let C := des.C i.2
  let fig : OvalData := data g δ
  have ha : 0 < k.a := h.1.1
  have hs : 0 < k.s := h.1.2.2.1
  have hc : C ≠ 0 := h.2.1
  have he (y : Oval.Plane) : y ∈ Oval.component τ i ↔ k.eqn C τ y.1 y.2 :=
    scalar_iff _ _ _ _ lam_pos hg i.1 C y.1 y.2
  have hj : ContDiff ℝ ∞ (fun y : Oval.Plane => k.J C τ y.1 y.2) := by
    unfold Coeff.J Coeff.R Coeff.K
    fun_prop
  have hn : k.J C τ 0 0 ≠ 0 := by
    rw [Coeff.J_origin]
    exact mul_ne_zero (by positivity) hc
  constructor
  · intro y hy
    exact (h.2.2 _ _ ((he y).mp hy)).1
  · intro y hy
    have hz := (he y).mp hy
    exact k.sign C τ _ _ ht ha (h.2.2 _ _ hz).2.1 hz
  · intro t
    rw [he]
    change k.eqn C τ t 0 ↔ t = 0
    rw [Coeff.eqn_iff]
    simp [eq_comm,(pow_pos ha 2).ne]
  · intro y hy
    have hz := (he y).mp hy
    exact k.bound C τ _ _ ha (h.2.2 _ _ hz).2.2 hz
  · refine ⟨div_pos (pow_pos ha 2) hs,?_⟩
    obtain ⟨f,h₀,hf,hgraph,hasym⟩ := graph (k.a^2) _ hj hn
    refine ⟨f,h₀,hf,?_,?_⟩
    · exact hgraph.mono fun y hy => (he y).trans ((k.eqn_iff _ _ _ _).trans hy)
    · have hco : k.a^2/k.J C τ 0 0 = Contact.gamma (Oval.kind i.1) * (kappa i.2 / τ) := by
        change k.a^2/k.J C τ 0 0 = k.a^2/k.s * ((C*(1+C^2)^2)⁻¹ / τ)
        rw [Coeff.J_origin]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      rw [← hco]
      exact hasym
  · refine ⟨fun t H => k.J C τ t H / k.a^2,?_,div_ne_zero hn (pow_ne_zero _ ha.ne'),?_⟩
    · exact hj.div_const _
    · intro y hy
      have hz := (k.eqn_iff _ _ _ _).mp ((he y).mp hy)
      change y.2*(k.J C τ y.1 y.2 / k.a^2) = y.1^4
      rw [← mul_div_assoc,hz,mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]

theorem properties_near (Δ : ℝ) (hΔ : 0 < Δ) :
    ∀ᶠ p : Params in 𝓝 (Design.nominal,17/16,0), 0 < p.2.2 →
      ∀ des : Design, des.params = p.1 → ∀ δ i,
        @Oval.Properties des (@data des p.2.1 δ) Δ p.2.2 i := by
  filter_upwards [good_near Δ hΔ] with p hp
  intro ht des he δ i
  let := des
  apply properties p.2.1 δ p.2.2 Δ i hp.1 ht
  have h := hp.2 i ht
  rw [← he,Analytic.Digits.scale,des.center_eq] at h
  exact h

#print axioms properties_near
end Closing.ExplicitOval
