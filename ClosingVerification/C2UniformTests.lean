module
public import Mathlib.Topology.UniformSpace.Compact

public import ClosingVerification.C2Tests

@[expose] public section
/-! Convergence for compact-open tests on a varying domain. We use
locally uniform convergence on compact sets as in Mathlib's
ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn. -/
noncomputable section
open Filter Set Topology UniformSpace
open scoped Uniformity
namespace Closing.Charts

theorem tendsto_tests_iff {I S X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [UniformSpace Y] (D : I → S → Set X) (J : I → S → X → Y)
    (ho : ∀ i s, IsOpen (D i s)) (hc : ∀ i s x, x ∈ D i s → ContinuousAt (J i s) x)
    {α : Type} {F : Filter α} {g : α → S} {s : S} :
    Tendsto g F (@nhds S (tests D J) s) ↔
      ∀ i K, IsCompact K → K ⊆ D i s →
        (∀ᶠ a in F, K ⊆ D i (g a)) ∧ TendstoUniformlyOn (fun a => J i (g a)) (J i s) F K := by
  unfold tests
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  constructor
  · intro hg i K hK hsub
    have htest (L : Set X) (W : Set Y) (hL : IsCompact L) (hW : IsOpen W)
        (hd : L ⊆ D i s) (hm : MapsTo (J i s) L W) :
        ∀ᶠ a in F, L ⊆ D i (g a) ∧ MapsTo (J i (g a)) L W :=
      hg {t | L ⊆ D i t ∧ MapsTo (J i t) L W} ⟨i,L,W,hL,hW,rfl⟩ ⟨hd,hm⟩
    refine ⟨(htest K univ hK isOpen_univ hsub (fun _ _ => mem_univ _)).mono
      (fun _ h => h.1),?_⟩
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
    intro U hU x hx
    obtain ⟨V,hV,hVo,hVsymm,hVU⟩ := comp_open_symm_mem_uniformity_sets hU
    let W := SetRel.ball V (J i s x)
    have hW : IsOpen W := isOpen_ball _ hVo
    have h : (J i s) ⁻¹' W ∈ 𝓝 x := hc i s x (hsub hx) (SetRel.ball_mem_nhds _ hV)
    obtain ⟨L,hl,hls,hLc⟩ := local_compact_nhds (inter_mem ((ho i s).mem_nhds (hsub hx)) h)
    have hm : MapsTo (J i s) L W := fun _ hy => (hls hy).2
    refine ⟨L,mem_nhdsWithin_of_mem_nhds hl,?_⟩
    filter_upwards [htest L W hLc hW (fun _ hy => (hls hy).1) hm] with a ha y hy
    exact hVU ⟨J i s x,hm hy,SetRel.symm V (ha.2 hy)⟩
  · rintro hall _ ⟨i,K,W,hK,hW,rfl⟩ ⟨hd,hm⟩
    have hcont : ContinuousOn (J i s) K := fun x hx => (hc i s x (hd hx)).continuousWithinAt
    obtain ⟨V,hV,_,hVW⟩ := lebesgue_number_of_compact_open
      (hK.image_of_continuousOn hcont) hW hm.image_subset
    obtain ⟨hd',hu⟩ := hall i K hK hd
    filter_upwards [hd',hu (SetRel.inv V) (symm_le_uniformity hV)] with a ha hb
    exact ⟨ha,fun x hx => hVW _ (mem_image_of_mem (J i s) hx) (hb x hx)⟩

#print axioms tendsto_tests_iff
end Closing.Charts
