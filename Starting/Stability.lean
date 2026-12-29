module

public import Starting.GeometryTheorem
public import Starting.Persistence

@[expose] public section
/-! Stability of all geometric assertions for smooth homogeneous families
fixing the prescribed ovals, including the pencil in Appendix A. -/
open Filter Topology Metric
noncomputable section
namespace Starting.Geometric
open Concrete Homogeneous Geometry Infinity Persistence

variable {Δ τ ρ : ℝ} {F : Concrete.V → Out}

theorem stable_bounds (h : Geometric Δ τ ρ F)
    (G : ℝ → Concrete.V → Out) (hG : Continuous (Function.uncurry G))
    (h0 : G 0 = F) (hs : ∀ t r : ℝ, ∀ s, G t (r • s) = r^2 • G t s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, G t s = 0 →
      Bound C s ∧ (s ≠ 0 → Strict C s) := by
  obtain ⟨C,hc,hc'⟩ := h.bounds
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ sphere (0 : Concrete.V) 1,
      G t s = 0 → Strict C s := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro s hmem
    have hn : s ≠ 0 := by rintro rfl; simp at hmem
    by_cases hz : F s = 0
    · have hh : ∀ᶠ w : ℝ × Concrete.V in 𝓝 (0,s), Strict C w.2 :=
        continuous_snd.continuousAt.eventually_mem
          ((strict_open C).mem_nhds ((hc' s hz).2 hn))
      exact hh.mono fun _ he _ => he
    · have hv : Function.uncurry G (0,s) ≠ 0 := by simpa [h0] using hz
      exact (hG.continuousAt.eventually_ne hv).mono fun _ he hz => (he hz).elim
  refine ⟨C,hc,?_⟩
  filter_upwards [ht] with t hunit s hz
  by_cases hn : s = 0
  · subst s
    simp [Bound]
  let r := ‖s‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hu : r • s ∈ sphere (0 : Concrete.V) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have hstrict := Strict.of_smul hr (hunit _ hu (by rw [hs,hz,smul_zero]))
  exact ⟨hstrict.bound,fun _ => hstrict⟩

theorem vertical_eq (g : ℝ × Z × Concrete.U → Out) (hg : ContDiff ℝ 1 g)
    (t : ℝ) (z : Z) (w : Concrete.U) :
    vertical g (t,z,w) = fderiv ℝ (fun W => g (t,z,W)) w := by
  have hw := hasFDerivAt_prodMk_right (𝕜 := ℝ) z w
  have hz := hasFDerivAt_prodMk_right (𝕜 := ℝ) t (z,w)
  exact ((hg.differentiable one_ne_zero (t,z,w)).hasFDerivAt.comp w (hz.comp w hw)).fderiv.symm

theorem stable (h : Geometric Δ τ ρ F) (G : ℝ → Concrete.V → Out)
    (hG : Continuous (Function.uncurry G))
    (hd : ContDiff ℝ 1 (fun a : ℝ × Z × Concrete.U => G a.1 (1,a.2)))
    (h0 : G 0 = F) (hs : ∀ t r : ℝ, ∀ s, G t (r • s) = r^2 • G t s)
    (hkeep : ∀ t z, ‖z‖ = 1 → ∀ i : Oval.Label, ∀ y ∈ Oval.component τ i,
      G t (1,z,param τ ρ z i y) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Geometric Δ τ ρ (G t) := by
  let g (a : ℝ × Z × Concrete.U) := G a.1 (1,a.2)
  obtain ⟨C,hc,hb⟩ := h.stable_bounds G hG h0 hs
  let K := sphere (0:Z) 1 ×ˢ closedBall (0:Concrete.U) C
  have hk : IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hr : ∀ y ∈ K, g (0,y) = 0 → Function.Surjective (vertical g (0,y)) := by
    rintro ⟨z,w⟩ hm
    rw [vertical_eq g hd]
    simp only [g,h0]
    exact h.rank z (mem_sphere_zero_iff_norm.mp hm.1) w
  have hp : ∀ q, ∀ y ∈ K, ∀ w, g (0,y.1,w) = 0 → g (q,y.1,w) = 0 := by
    rintro q ⟨z,w⟩ hm W
    have hz := mem_sphere_zero_iff_norm.mp hm.1
    simp only [g,h0]
    intro hz'
    obtain ⟨i,y,hy,rfl⟩ := (h.exact_fiber z hz W).mp hz'
    exact hkeep q z hz i y hy
  filter_upwards [hb, uniform g hd 0 hk hr hp] with t ht ht'
  have hsub (z : Z) (hz : ‖z‖ = 1) (w : Concrete.U) (he : G t (1,z,w) = 0) :
      (z,w) ∈ K := by
    refine ⟨mem_sphere_zero_iff_norm.mpr hz, mem_closedBall_zero_iff.mpr ?_⟩
    simpa using (ht _ he).1.1
  refine ⟨hs t,⟨C,hc,ht⟩,h.ovals,h.lift_cont,h.disjoint,h.values,h.independent,?_,?_⟩
  · intro z hz w
    constructor
    · intro he
      have hbase := (ht' (z,w) (hsub z hz w he)).1.mp he
      exact (h.exact_fiber z hz w).mp (by simpa [g,h0] using hbase)
    · rintro ⟨i,y,hy,rfl⟩
      exact hkeep t z hz i y hy
  · intro z hz w he
    have hsur := (ht' (z,w) (hsub z hz w he)).2 he
    rw [vertical_eq g hd] at hsur
    exact hsur

#print axioms stable
end Starting.Geometric
