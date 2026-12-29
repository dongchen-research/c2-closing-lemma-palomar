module

public import ClosingVerification.LocalLip
public import ClosingVerification.LocalRegular
public import ClosingVerification.LocalCutoff
public import ClosingVerification.LocalCone

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A nonlinear fiber shear smooth across the equator. -/
noncomputable section
open scoped ContDiff NNReal Manifold
open Function Set Filter Topology
namespace Closing.Local.Cutoff
open Angular Global

def scaled (g : Param → Block → Y) (τ : ℝ) (p : Param) (x : Block) := g p (scale τ x)

theorem smooth_scaled {g : Param → Block → Y}
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (fun a : Param × Block => g a.1 a.2) (p,x))
    {τ : ℝ} (ht : 0 < τ) (z : Total) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (shearTotal (scaled g τ)) z := by
  have hu : unpack z.2 ≠ 0 := by
    intro h
    apply hz
    rw [← pack_unpack z.2,h]
    have he := pack_scale 0 0
    simpa using he
  let f (a : Total) := (a.1,scale τ (unpack a.2))
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (scale_smooth.comp
    (contDiff_const.prodMk (smooth_unpack.comp contDiff_snd)))
  have hd : ContDiffAt ℝ ∞ (fun a : Total => g a.1 (scale τ (unpack a.2))) z :=
    (hs _ _ (scale_ne ht hu)).comp (f := f) z hf.contDiffAt
  have hw : ContDiffAt ℝ ∞ (fun a : Total => unpack a.2) z :=
    (smooth_unpack.comp contDiff_snd).contDiffAt
  exact contDiffAt_fst.prodMk (smooth_pack.contDiffAt.comp z
    (hw.fst.prodMk (hw.snd.fst.prodMk (hw.snd.snd.fst.prodMk (hw.snd.snd.snd.sub hd)))))

theorem scale_contract {g : Param → Block → Y}
    (hd : ∀ p (c : ℝ), 0 < c → ∀ z, g p (c • z) = c • g p z)
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (fun a : Param × Block => g a.1 a.2) (p,x))
    (hk : ∃ K : Set Param, IsCompact K ∧ ∀ p ∉ K, ∀ x, g p x = 0) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ p h t W l, ∃ K : ℝ≥0,
      ContractingWith K (fun u => scaled g τ p (h,t,W,u) + l) := by
  obtain ⟨L,hL⟩ := cone_lip g hd hs hk
  let τ : ℝ := 1 / (2 * (L + 1:ℝ))
  have ht : 0 < τ := by unfold τ; positivity
  have he : (L:ℝ)*τ ≤ 1/2 := by
    unfold τ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨τ,⟨ht,?_⟩,?_⟩
  · unfold τ
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [L.coe_nonneg])
  intro p h t W l
  refine ⟨1/2,by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  rw [add_sub_add_right_eq_sub]
  have h₁ := (hL p h t W).norm_sub_le (τ • x) (τ • y)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (by simpa using he) (norm_nonneg _))

def candidate (s : Formulas) (β : Param → ℝ) (D : ℝ) := cone D (front s β) (rim s β D)

theorem build (s : Formulas) (C : Collar) {D : ℝ} (hd : 1 ≤ D) :
    ∃ (S : Shear) (β : Param → ℝ) (τ : ℝ), τ ∈ Ioc (0:ℝ) 1 ∧
      (∀ x ∈ C.K, β (x,1) = 1) ∧ S.g = scaled (candidate s β D) τ := by
  obtain ⟨β,K,hb,hk,hout,hz,h₁⟩ := multiplier C
  let g := candidate s β D
  have h0 : ∀ a x, g (a,0) x = 0 :=
    cone_start D (by simp [front,hz]) (by simp [rim,hz])
  have hs := cone_smooth hd (front_smooth s hb) (rim_smooth s hb D)
  have ho : ∀ p ∉ K, ∀ x, g p x = 0 := cone_outside D
    (fun p hp x => by simp [front,hout p hp]) (fun p hp x => by simp [rim,hout p hp])
  obtain ⟨τ,ht,hc⟩ := scale_contract (cone_degree D _ _) hs ⟨K,hk,ho⟩
  refine ⟨makeShear (scaled g τ) (fun a x => h0 a _) ?_ hc (smooth_scaled hs ht.1),β,τ,ht,h₁,rfl⟩
  intro p c h x
  unfold scaled g candidate
  rw [scale_smul,cone_degree _ _ _ _ _ h]

theorem constructed (s : Formulas) (C : Collar) {A : Set Model} (ha : IsCompact A)
    (hin : ∀ x ∈ A, basePos false x ∈ C.K) :
    ∃ S : Shear, ∀ x ∈ A, S.g (basePos false x,1) (rawBlock false x) =
      Gph s.B s.r (x.1.1,flip (x.1.2.1 - (16:ℝ) • e),x.1.2.2) := by
  obtain ⟨D,hd,hb⟩ := bound ha
  obtain ⟨S,β,τ,ht,hβ,he⟩ := build s C hd
  refine ⟨S,?_⟩
  intro x hx
  rw [he,scaled,candidate,cone_eq hd _ _ _ _ rfl (hb _ hx _ ⟨ht.1.le,ht.2⟩)]
  exact front_eq s _ _ (hβ _ (hin _ hx))

#print axioms scale_contract
#print axioms constructed
end Closing.Local.Cutoff

