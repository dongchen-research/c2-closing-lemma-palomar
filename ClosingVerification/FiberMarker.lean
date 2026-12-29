module

public import ClosingVerification.FiberArrows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! An explicit compact marker in the first copy of the Q chart.
We use the sup norm in the two clock coordinates before applying the
Euclidean reading. The box contains the full central segment and fits
strictly inside the mark domain. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global Filtration Set Filter Topology
open FilterData

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ}

def markDomain (s : Formulas) (R : ℝ) :=
  inner s R 0 ∩ {x | basePos true x ∉ Fold.box.E}

theorem markDomain_open (s : Formulas) (R : ℝ) : IsOpen (markDomain s R) :=
  (inner_open s R 0).inter (Fold.box.Ecomp.isClosed.isOpen_compl.preimage (basePos_cont true))

theorem FilterData.mark_domain (d : FilterData Fold.box s H C R E K δ)
    (a : Fold.Built s.rates H C) {x : Model} (h : x ∈ markDomain s R) :
    chart true x ∈ d.regions.O := by
  have hx : basePos true x ∈ Fold.box.strip true := interior_subset h.1.1
  have hy : basePos false (s.step 0 x) ∈ Fold.box.strip false := interior_subset h.1.2.1
  exact d.mark _ (interior_mono (Fold.strip_sub true) h.1.1) h.2 hx hy
    (on_collar a 0 _ hx hy) h.1.2.2

def marker (σ R : ℝ) :=
  {x : Model | |x.1.1| ≤ 1 ∧ ‖x.1.2.1 - e‖ ≤ σ ∧ ‖(x.1.2.2,x.2)‖ ≤ R/2}

theorem marker_closed (σ R : ℝ) : IsClosed (marker σ R) := by
  simp only [marker,ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop

theorem marker_domain (hσ : s.rates.σ < 1/200) (hR : 0 < R) :
    marker s.rates.σ R ⊆ markDomain s R := by
  rintro x ⟨hy,hz,hf⟩
  have h₀ : |x.1.2.1 0 - 1| ≤ s.rates.σ :=
    (norm_le_pi_norm (x.1.2.1-e) 0).trans hz
  have h₁ : |x.1.2.1 1 - 0| ≤ s.rates.σ :=
    (norm_le_pi_norm (x.1.2.1-e) 1).trans hz
  have hu : |s.rates.σ*x.1.1| < 1/200 := by
    rw [abs_mul,abs_of_pos s.rates.hσ]
    exact (mul_le_of_le_one_right s.rates.hσ.le hy).trans_lt hσ
  let z := s.rates.σ⁻¹ • (x.1.2.1-e)
  have hv (i : Fin 2) : |z i| ≤ 1 := by
    change ‖z i‖ ≤ _
    refine (norm_le_pi_norm z i).trans ?_
    unfold z
    rw [norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.rates.hσ),inv_mul_le_iff₀ s.rates.hσ,mul_one]
    exact hz
  obtain ⟨a,b⟩ := abs_le.mp hy
  refine ⟨⟨?_,?_,by linarith⟩,?_⟩
  · apply Fold.tube_open (I := Speed.Q)
    · change x.1.1+14 ∈ interior (Icc (4:ℝ) 16)
      rw [interior_Icc]
      constructor <;> linarith
    · change |(2:ℝ)⁻¹ * x.1.2.1 0| < 1
      obtain ⟨c,d⟩ := abs_le.mp h₀
      rw [abs_lt]
      constructor <;> linarith
    · change |(2:ℝ)⁻¹ * x.1.2.1 1| < 1
      obtain ⟨c,d⟩ := abs_le.mp h₁
      rw [abs_lt]
      constructor <;> linarith
  · apply Fold.tube_open (I := Speed.P)
    · change 2-(1+s.rates.σ*x.1.1) ∈ interior (Icc (0:ℝ) 3)
      rw [interior_Icc]
      obtain ⟨c,d⟩ := abs_lt.mp hu
      constructor <;> linarith
    · change |(32:ℝ)⁻¹ * (-z 0)| < 1
      rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 32⁻¹)]
      linarith [hv 0]
    · change |(32:ℝ)⁻¹ * z 1| < 1
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32⁻¹)]
      linarith [hv 1]
  · intro he
    have hg : x.1.1 + 14 ∈ Fold.gaps := he.1
    rcases hg with ((⟨u,v⟩|⟨u,v⟩)|⟨u,v⟩) <;> linarith

theorem marker_compact (hσ : s.rates.σ < 1/200) (hR : 0 < R) :
    IsCompact (marker s.rates.σ R) := by
  apply (bounded_compact Fold.box R true).of_isClosed_subset (marker_closed _ _)
  intro x hx
  have hm := marker_domain hσ hR hx
  exact ⟨interior_subset hm.1.1,hm.1.2.2.le⟩

def centerMark (v : ℝ) : Model := ((0,e,v,0),0)
theorem center_mem {r v : ℝ} (hσ : 0 < s.rates.σ) (hR : 4*r ≤ R)
    (hr : 0 ≤ r) (hv : |v| ≤ 2*r) : centerMark v ∈ marker s.rates.σ R := by
  simp only [marker,mem_ofPred_eq,centerMark,abs_zero,sub_self,norm_zero,Prod.norm_def,
    Real.norm_eq_abs,max_le_iff]
  exact ⟨by norm_num,hσ.le,⟨by linarith,by linarith⟩,by linarith⟩


