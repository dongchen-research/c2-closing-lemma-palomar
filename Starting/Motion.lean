module

public import Starting.Stability

@[expose] public section
/-! A moving family of zeros in Section 9.
A shared normal slice compares two equations with the same base map.
The parameters and the clock both vary. Only one direction of inclusion
is assumed for the perturbed fibers. -/

open Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Starting.Persistence

variable {P Z U Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CompleteSpace P] [CompleteSpace Z] [CompleteSpace U]

def fiberDeriv (F : P × Z × U → Y) (x : P × Z × U) : U →L[ℝ] Y :=
  fderiv ℝ (fun w => F (x.1,x.2.1,w)) x.2.2

omit [FiniteDimensional ℝ Y] [CompleteSpace P] [CompleteSpace Z] [CompleteSpace U] in
theorem fiberDeriv_eq_vertical (F : P × Z × U → Y) (x : P × Z × U)
    (hF : ContDiffAt ℝ 1 F x) :
    fiberDeriv F x = vertical F x := by
  have hw := hasFDerivAt_prodMk_right (𝕜 := ℝ) x.2.1 x.2.2
  have hz := hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2
  exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp x.2.2 (hz.comp x.2.2 hw)).fderiv

set_option maxHeartbeats 1000000 in
/-- The normal direction r is supplied in advance, so that the same
direction can be used for the two equations. -/
theorem normal_correction (F : P × Z × U → Y) (x₀ : P × Z × U)
    (hF : ContDiffAt ℝ 1 F x₀) (h₀ : F x₀ = 0)
    (r : Y →L[ℝ] U) (hr : ∀ b, fiberDeriv F x₀ (r b) = b) :
    ∃ g : P × Z × U → Y,
      Tendsto g (𝓝 x₀) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 x₀, Function.Surjective (fiberDeriv F x) ∧
        F (x.1,x.2.1,x.2.2+r (g x)) = 0) ∧
      (∀ᶠ v : (P × Z × U) × Y in 𝓝 (x₀,0),
        F (v.1.1,v.1.2.1,v.1.2.2+r v.2) = 0 ↔ g v.1 = v.2) := by
  let B := (ContinuousLinearMap.inr ℝ P (Z × U) ∘L ContinuousLinearMap.inr ℝ Z U) ∘L r
  let M (x : P × Z × U) := fderiv ℝ F x ∘L B
  have hm : ContinuousAt M x₀ :=
    (hF.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  rw [fiberDeriv_eq_vertical F x₀ hF] at hr
  have he : M x₀ = ContinuousLinearMap.id ℝ Y := ContinuousLinearMap.ext hr
  have hi : (M x₀).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Y,he.symm⟩
  have hs : ∀ᶠ x in 𝓝 x₀, Function.Surjective (fiberDeriv F x) := by
    filter_upwards [hm.tendsto.eventually hi.eventually_nhds,hF.eventually (by simp)] with x hx hd
    rw [fiberDeriv_eq_vertical F x hd]
    obtain ⟨e,he⟩ := hx
    intro b
    obtain ⟨u,hu⟩ := e.surjective b
    exact ⟨r u,(congrArg (fun m : Y →L[ℝ] Y => m u) he).symm.trans hu⟩
  let H (v : (P × Z × U) × Y) := F (v.1+B v.2)
  have hH : ContDiffAt ℝ 1 H (x₀,0) := by
    have hmap : ContDiffAt ℝ 1 (fun v : (P × Z × U) × Y => v.1+B v.2) (x₀,0) :=
      (contDiff_fst.add (B.contDiff.comp contDiff_snd)).contDiffAt
    exact ContDiffAt.comp (x₀,0) (by simpa using hF) hmap
  have hzero : H (x₀,0) = 0 := by simp [H,h₀]
  have hinv : (fderiv ℝ H (x₀,0) ∘L ContinuousLinearMap.inr ℝ (P × Z × U) Y).IsInvertible := by
    have h₁ := (hH.differentiableAt one_ne_zero).hasFDerivAt.comp (0:Y)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ (0:Y))
    have hB : HasFDerivAt (fun v : Y => x₀+B v) B 0 := B.hasFDerivAt.const_add x₀
    have hD : DifferentiableAt ℝ F (x₀+B 0) := by
      simpa using hF.differentiableAt one_ne_zero
    have h₂ := hD.hasFDerivAt.comp (0:Y) hB
    rw [h₁.unique h₂,map_zero,add_zero]
    exact hi
  let g := hH.implicitFunction one_ne_zero hinv
  have hg : g x₀ = 0 := hH.implicitFunction_apply_self one_ne_zero hinv
  have hgc : ContinuousAt g x₀ := (hH.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt
  have hsol : ∀ᶠ x in 𝓝 x₀, H (x,g x) = 0 := by
    rw [←hzero]
    exact hH.eventually_apply_implicitFunction one_ne_zero hinv
  have huniq : ∀ᶠ v in 𝓝 (x₀,(0:Y)), H v = 0 ↔ g v.1 = v.2 := by
    simpa only [hzero] using hH.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hshift (x : P × Z × U) (w : Y) :
      H (x,w) = F (x.1,x.2.1,x.2.2+r w) := by
    change F (x+((0:P),(0:Z),r w)) = _
    congr 1
    ext <;> simp
  refine ⟨g,by simpa only [hg] using hgc.tendsto,?_,?_⟩
  · filter_upwards [hs,hsol] with x hx hxx
    exact ⟨hx,(hshift x (g x)).symm.trans hxx⟩
  · filter_upwards [huniq] with v hv
    rw [←hshift]
    exact hv

/-- On a shared slice the correction solving G must also solve H.
At a zero of H, the zero correction already solves H, so uniqueness
forces the G correction to vanish. -/
theorem moving_local (G H : P × Z × U → Y) (x₀ : P × Z × U)
    (hG : ContDiffAt ℝ 1 G x₀) (hH : ContDiffAt ℝ 1 H x₀)
    (he : ∀ w, G (x₀.1,x₀.2.1,w) = H (x₀.1,x₀.2.1,w))
    (h₀ : G x₀ = 0) (hs : Function.Surjective (fiberDeriv G x₀)) :
    ∀ᶠ x in 𝓝 x₀,
      (∀ w, G (x.1,x.2.1,w) = 0 → H (x.1,x.2.1,w) = 0) →
      H x = 0 → G x = 0 ∧ Function.Surjective (fiberDeriv G x) ∧
        Function.Surjective (fiberDeriv H x) := by
  obtain ⟨r,hr⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  have hf : fiberDeriv G x₀ = fiberDeriv H x₀ := by
    unfold fiberDeriv
    rw [funext he]
  obtain ⟨g,hg,gs,_⟩ := normal_correction G x₀ hG h₀ r hr
  obtain ⟨k,_,ks,ku⟩ := normal_correction H x₀ hH ((he x₀.2.2).symm.trans h₀) r
    (by rw [←hf]; exact hr)
  filter_upwards [gs,ks,(tendsto_id.prodMk_nhds hg).eventually ku,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ku] with x hx hy eg ez
  intro keep hz
  have h1 : k x = g x := eg.mp (keep _ hx.2)
  have h2 : k x = 0 := ez.mp (by simpa using hz)
  have h3 := hx.2
  rw [←h1,h2,map_zero,add_zero] at h3
  exact ⟨h3,hx.1,hy.1⟩

#print axioms normal_correction
#print axioms moving_local

theorem moving_compact (G H : P × Z × U → Y) (a : P)
    {K : Set (Z × U)} (hK : IsCompact K)
    (hG : ∀ y ∈ K, ContDiffAt ℝ 1 G (a,y))
    (hH : ∀ y ∈ K, ContDiffAt ℝ 1 H (a,y))
    (he : ∀ y, G (a,y) = H (a,y))
    (hr : ∀ y ∈ K, G (a,y) = 0 → Function.Surjective (fiberDeriv G (a,y)))
    (N : Set (P × Z × U)) (ho : IsOpen N)
    (hm : ∀ y ∈ K, G (a,y) = 0 → (a,y) ∈ N) :
    ∀ᶠ q in 𝓝 a, ∀ y ∈ K,
      (∀ w, G (q,y.1,w) = 0 → H (q,y.1,w) = 0) →
      H (q,y) = 0 → G (q,y) = 0 ∧ Function.Surjective (fiberDeriv G (q,y)) ∧
        Function.Surjective (fiberDeriv H (q,y)) ∧ (q,y) ∈ N := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  by_cases hz : G (a,y) = 0
  · have hh := moving_local G H (a,y) (hG y hy) (hH y hy)
      (fun w => he (y.1,w)) hz (hr y hy hz)
    filter_upwards [hh,ho.mem_nhds (hm y hy hz)] with x hx hxn
    intro keep hzero
    obtain ⟨hg,rg,rh⟩ := hx keep hzero
    exact ⟨hg,rg,rh,hxn⟩
  · have hz' : H (a,y) ≠ 0 := by rw [←he]; exact hz
    filter_upwards [(hH y hy).continuousAt.eventually_ne hz'] with x hx
    exact fun _ hh => (hx hh).elim

#print axioms moving_compact
end Starting.Persistence

namespace Starting.Geometric
open Concrete Homogeneous Geometry Infinity Persistence
variable {Δ τ ρ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Compactness on the unit sphere, followed by homogeneity, treats
all nonzero scales. Smoothness away from the base parameter is unnecessary. -/
theorem moving_bounds (a : E) (H : E → Concrete.V → Out)
    (h : Geometric Δ τ ρ (H a))
    (hH : ∀ s, ContinuousAt (Function.uncurry H) (a,s))
    (hs : ∀ᶠ q in 𝓝 a, ∀ t : ℝ, ∀ s, H q (t • s) = t^2 • H q s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 a, ∀ s, H q s = 0 →
      Bound C s ∧ (s ≠ 0 → Strict C s) := by
  obtain ⟨C,hc,hc'⟩ := h.bounds
  have ht : ∀ᶠ q in 𝓝 a, ∀ s ∈ sphere (0 : Concrete.V) 1,
      H q s = 0 → Strict C s := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro s hmem
    have hn : s ≠ 0 := by rintro rfl; simp at hmem
    by_cases hz : H a s = 0
    · have hh : ∀ᶠ w : E × Concrete.V in 𝓝 (a,s), Strict C w.2 :=
        continuous_snd.continuousAt.eventually_mem
          ((strict_open C).mem_nhds ((hc' s hz).2 hn))
      exact hh.mono fun _ he _ => he
    · have hv : Function.uncurry H (a,s) ≠ 0 := hz
      exact ((hH s).eventually_ne hv).mono fun _ he hz => (he hz).elim
  refine ⟨C,hc,?_⟩
  filter_upwards [ht,hs] with q hunit hscale s hz
  by_cases hn : s = 0
  · subst s; simp [Bound]
  let r := ‖s‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hu : r • s ∈ sphere (0 : Concrete.V) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have hstrict := Strict.of_smul hr (hunit _ hu (by rw [hscale,hz,smul_zero]))
  exact ⟨hstrict.bound,fun _ => hstrict⟩

/-- Restrict to h = 1 while keeping the other two clock coordinates free. -/
theorem moving_slice (G : E → Concrete.V → Out) (a : E) (y : Z × Concrete.U)
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (a,1,y)) :
    ContDiffAt ℝ 1 (fun x : E × Z × Concrete.U => G x.1 (1,x.2)) (a,y) := by
  let φ (x : E × Z × Concrete.U) : E × Concrete.V := (x.1,1,x.2)
  have hφ : ContDiffAt ℝ 1 φ (a,y) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact hG.comp (a,y) hφ

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
/-- Both zero sets may move with q. For all unit z the one-way
inclusion becomes equality. Both derivatives retain rank and every
zero remains in any prescribed open neighborhood of the old family.
Only H needs to be homogeneous, since inclusion bounds the zeros of G. -/
theorem moving_if (a : E) (G H : E → Concrete.V → Out)
    (h : Geometric Δ τ ρ (G a)) (he : G a = H a)
    (hG : ∀ s, ContDiffAt ℝ 1 (Function.uncurry G) (a,s))
    (hH : ∀ s, ContDiffAt ℝ 1 (Function.uncurry H) (a,s))
    (hs : ∀ᶠ q in 𝓝 a, ∀ t : ℝ, ∀ s, H q (t • s) = t^2 • H q s)
    (N : Set (E × Z × Concrete.U)) (ho : IsOpen N)
    (hm : ∀ z, ‖z‖ = 1 → ∀ w, G a (1,z,w) = 0 → (a,z,w) ∈ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 a,
      (∀ z, ‖z‖ = 1 → ∀ w, G q (1,z,w) = 0 → H q (1,z,w) = 0) →
      (∀ s, H q s = 0 → Bound C s ∧ (s ≠ 0 → Strict C s)) ∧
      ∀ z, ‖z‖ = 1 → ∀ w, (G q (1,z,w) = 0 ↔ H q (1,z,w) = 0) ∧
        (H q (1,z,w) = 0 →
          Function.Surjective (fderiv ℝ (fun W => G q (1,z,W)) w) ∧
          Function.Surjective (fderiv ℝ (fun W => H q (1,z,W)) w) ∧ (q,z,w) ∈ N) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h' : Geometric Δ τ ρ (H a) := he ▸ h
  obtain ⟨C,hc,hb⟩ := moving_bounds a H h' (fun s => (hH s).continuousAt) hs
  let K := sphere (0:Z) 1 ×ˢ closedBall (0:Concrete.U) C
  have hk : IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  let g (x : E × Z × Concrete.U) := G x.1 (1,x.2)
  let k (x : E × Z × Concrete.U) := H x.1 (1,x.2)
  have hp : ∀ y ∈ K, g (a,y) = 0 → Function.Surjective (fiberDeriv g (a,y)) := by
    rintro ⟨z,w⟩ hy
    exact h.rank z (mem_sphere_zero_iff_norm.mp hy.1) w
  have ht := moving_compact g k a hk
    (fun y _ => moving_slice G a y (hG _))
    (fun y _ => moving_slice H a y (hH _))
    (fun y => congrFun he (1,y)) hp N ho
    (fun y hy => hm y.1 (mem_sphere_zero_iff_norm.mp hy.1) y.2)
  refine ⟨C,hc,?_⟩
  filter_upwards [hb,ht] with q hbound hlocal
  intro hsub
  refine ⟨hbound,?_⟩
  intro z hz w
  have hback (hw : H q (1,z,w) = 0) :
      G q (1,z,w) = 0 ∧ Function.Surjective (fiberDeriv g (q,z,w)) ∧
        Function.Surjective (fiberDeriv k (q,z,w)) ∧ (q,z,w) ∈ N := by
    have hmem : (z,w) ∈ K := by
      refine ⟨mem_sphere_zero_iff_norm.mpr hz,mem_closedBall_zero_iff.mpr ?_⟩
      simpa using (hbound _ hw).1.1
    exact hlocal _ hmem (hsub z hz) hw
  exact ⟨⟨hsub z hz w,fun hw => (hback hw).1⟩,fun hw => (hback hw).2⟩


#print axioms moving_if
end Starting.Geometric
