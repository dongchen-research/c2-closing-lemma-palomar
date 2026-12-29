module

public import ClosingVerification.FiberMark
public import ClosingVerification.BaseClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Exact local dynamics whenever both ends lie in their prescribed
strips. Strict strip and fiber inequalities give agreement on open
neighborhoods of all four types of arrow. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global Filtration Set Filter Topology

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ}

theorem location (s : Formulas) (i : Fin 4) (p : Base)
    (hx : (Fold.physical s i p) 0 ∈ Speed.strip (source i)) :
    p 0 ∈ Speed.zone s.rates.b s.rates.σ i := by
  rw [Fold.coords] at hx
  change (Fold.rows s.rates (p 0) (p 1) (p 2) i).1 ∈ _ at hx
  fin_cases i
  · change 14+(1-p 0)/s.rates.σ ∈ Icc (4:ℝ) 16 at hx
    have hl := (le_div_iff₀ s.rates.hσ).mp (show -10 ≤ (1-p 0)/s.rates.σ by linarith [hx.1])
    have hu := (div_le_iff₀ s.rates.hσ).mp (show (1-p 0)/s.rates.σ ≤ 2 by linarith [hx.2])
    change p 0 ∈ Icc (1-2*s.rates.σ) (1+10*s.rates.σ)
    constructor <;> linarith
  · change 2+(2-p 0)/s.rates.b ∈ Icc (0:ℝ) 3 at hx
    have hl := (le_div_iff₀ s.rates.hb).mp (show -2 ≤ (2-p 0)/s.rates.b by linarith [hx.1])
    have hu := (div_le_iff₀ s.rates.hb).mp (show (2-p 0)/s.rates.b ≤ 1 by linarith [hx.2])
    change p 0 ∈ Icc (2-s.rates.b) (2+2*s.rates.b)
    constructor <;> linarith
  · change p 0 - 6 ∈ Icc (0:ℝ) 3 at hx
    change p 0 ∈ Icc 6 9
    constructor <;> linarith [hx.1,hx.2]
  · change 14+(p 0-14)/s.rates.σ ∈ Icc (4:ℝ) 16 at hx
    have hl := (le_div_iff₀ s.rates.hσ).mp (show -10 ≤ (p 0-14)/s.rates.σ by linarith [hx.1])
    have hu := (div_le_iff₀ s.rates.hσ).mp (show (p 0-14)/s.rates.σ ≤ 2 by linarith [hx.2])
    change p 0 ∈ Icc (14-10*s.rates.σ) (14+2*s.rates.σ)
    constructor <;> linarith

theorem on_collar (a : Fold.Built s.rates H C) (i : Fin 4) (x : Model)
    (hx : basePos (source i) x ∈ Fold.box.strip (source i))
    (hy : basePos (target i) (s.step i x) ∈ Fold.box.strip (target i)) :
    basePos (source i) x ∈ (C i).K := by
  let p := basePos (target i) (s.step i x)
  have he : Fold.physical s i p = basePos (source i) x := by
    unfold Fold.physical p basePos
    rw [base_inverse]
    exact s.compatibility i x
  have hp : p ∈ Fold.core s.rates i :=
    ⟨location s i p (by rw [he]; exact hx.1),hy.2⟩
  rw [a.dom i]
  exact ⟨p,hp,(a.equations i p hp).self_of_nhds.trans ((Fold.coords s i p).symm.trans he)⟩

namespace FilterData
variable (d : FilterData Fold.box s H C R E K δ)

theorem arrow_of_strips (a : Fold.Built s.rates H C) (i : Fin 4) (x : Model)
    (hx : basePos (source i) x ∈ Fold.box.strip (source i))
    (hy : basePos (target i) (s.step i x) ∈ Fold.box.strip (target i))
    (hr : ‖(x.1.2.2,x.2)‖ ≤ R) :
    d.stage.arrow (chart (source i) x) (chart (target i) (s.step i x)) :=
  d.arrow i x ⟨hx,hr⟩ (on_collar a i x hx hy)

def inner (s : Formulas) (R : ℝ) (i : Fin 4) : Set Model :=
  {x | basePos (source i) x ∈ interior (Fold.box.strip (source i)) ∧
    basePos (target i) (s.step i x) ∈ interior (Fold.box.strip (target i)) ∧
    ‖(x.1.2.2,x.2)‖ < R}

theorem inner_open (s : Formulas) (R : ℝ) (i : Fin 4) : IsOpen (inner s R i) := by
  have h₁ := isOpen_interior (s := Fold.box.strip (source i)) |>.preimage (basePos_cont (source i))
  have h₂ := isOpen_interior (s := Fold.box.strip (target i)) |>.preimage
    ((basePos_cont (target i)).comp (s.step i).continuous)
  have h₃ : IsOpen {x : Model | ‖(x.1.2.2,x.2)‖ < R} := isOpen_lt (by fun_prop) continuous_const
  exact h₁.inter (h₂.inter h₃)

theorem local_step (a : Fold.Built s.rates H C) (i : Fin 4) (x : Model) (hx : x ∈ inner s R i) :
    (fun y => d.stage.map (chart (source i) y)) =ᶠ[𝓝 x]
      fun y => chart (target i) (s.step i y) := by
  filter_upwards [(inner_open s R i).mem_nhds hx] with y hy
  exact d.step i y ⟨interior_subset hy.1,hy.2.2.le⟩
    (on_collar a i y (interior_subset hy.1) (interior_subset hy.2.1))

#print axioms arrow_of_strips
#print axioms local_step
end FilterData
end Closing.Local.Escape

