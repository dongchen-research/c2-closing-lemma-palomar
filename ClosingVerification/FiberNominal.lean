module

public import ClosingVerification.FiberStage
public import ClosingVerification.FiberPort
public import ClosingVerification.FiberEstimate
public import ClosingVerification.TransferCharts

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Exact arrow equations on the closed strips imply the strict tests
on the nominal graph. The hypotheses involve finite coordinates. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global Filtration Set

def Covers (b : Box) (R : ℝ) (C : Fin 4 → Collar) (A : Fin 4 → Set Model) :=
  ∀ i x, Bounded b R (source i) x → basePos (source i) x ∈ (C i).K → x ∈ A i

def windows (b : Box) (R : ℝ) (C : Fin 4 → Collar) (i : Fin 4) :=
  {x | Bounded b R (source i) x ∧ basePos (source i) x ∈ (C i).K}

theorem basePos_cont (q : Bool) : Continuous (basePos q) := by
  have hh : Continuous (fun x => proj (chart q x).1) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : (chart q x).1 ≠ pole := fromPlane_ne _
    exact (proj_cont hp).comp (f := fun x => (chart q x).1) (chart_cont q).fst.continuousAt
  convert hh using 1
  funext x
  exact (proj_fromPlane _).symm

theorem compact_windows (b : Box) (R : ℝ) (C : Fin 4 → Collar) (i : Fin 4) :
    IsCompact (windows b R C i) :=
  (bounded_compact b R (source i)).inter_right
    ((C i).compact.isClosed.preimage (basePos_cont (source i)))

def InverseRows (b : Box) (s : Formulas) (H : Base ≃ₘ[ℝ] Base) (C : Fin 4 → Collar) :=
  ∀ i p, H p ∈ (C i).K → H p ∈ b.strip (source i) →
    H p = s.backwards i (baseRead (target i) p).1 (baseRead (target i) p).2

theorem unique_base (s : Formulas) (i : Fin 4) (x y : Model)
    (h : basePos (source i) x = basePos (source i) y) :
    basePos (target i) (s.step i x) = basePos (target i) (s.step i y) := by
  have he := congrArg (baseRead (source i)) h
  simp only [basePos,base_inverse,Prod.mk.injEq] at he
  rcases x with ⟨⟨u,z,w⟩,l⟩
  rcases y with ⟨⟨u',z',w'⟩,l'⟩
  dsimp only at he
  obtain ⟨rfl,rfl⟩ := he
  fin_cases i <;> rfl

theorem backward_input (s : Formulas) (i : Fin 4) (x : Model) (p : Base)
    (h : basePos (source i) x =
      s.backwards i (baseRead (target i) p).1 (baseRead (target i) p).2) :
    basePos (target i) (s.step i x) = p := by
  let z : Model := (((baseRead (target i) p).1,(baseRead (target i) p).2,0),0)
  let y := (s.step i).symm z
  have hy : s.step i y = z := (s.step i).apply_symm_apply _
  have he := s.compatibility i y
  rw [hy] at he
  rw [unique_base s i x y (h.trans he),hy]
  exact base_read_all (target i) p

variable {b : Box} {R δ M : ℝ} {C : Fin 4 → Collar} {s : Formulas}
    {E : Sample.OutputEquiv} {K : Set Concrete.V} {H : Base ≃ₘ[ℝ] Base} {st : Stage}

theorem InverseRows.table (h : InverseRows b s H C) (R : ℝ) :
    s.baseTable (windows b R C) H := by
  intro i x hx
  have he := h i (H.symm (basePos (source i) x))
  rw [H.apply_symm_apply] at he
  rw [s.compatibility,backward_input s i x _ (he hx.2 hx.1.1),H.apply_symm_apply]

theorem nominal_tests (a : Labels b) (hr : 0 < R)
    (hb : BaseConditions b st.data.H C) (ha : Covers b R C st.A)
    (hm : ReadBound b M) (ht : Tests st.model E M R δ) (hk : SwitchBox b R st.model.r K) :
    ∃ c : Charts Global.M, Realizes b R st.model.r E c ∧
      c.Nominal (Sample.inCoordinates st.model.B E) K δ (a.regions st C R) (st.map : Global.M → Global.M) := by
  obtain ⟨c,hc⟩ := realizes_exists b R st.model.r E
  refine ⟨c,hc,a.nominal st C R hr hb c _ _ _ ?_⟩
  intro i y v hy hx hz
  obtain ⟨x,hx',he⟩ := local_recover hx
  have hp : basePos (source i) x = y := by
    have h := congrArg intoCore he
    simp only [chart,intoCore_M,Prod.mk.injEq] at h
    exact h.1
  have hi := ha i x hx' (by rw [hp]; exact hy)
  have he' : chart (target i) (st.model.step i x) = intoM (st.data.H.symm y,st.fibers y v) :=
    (st.chart_eq i x hi).symm.trans ((congrArg st.map he).trans
      (st.compact_map.choose_spec.2.1 (y,v)))
  rw [← he,← he']
  exact hc.check hm ht hk i hx' (bounded_chart (by rw [he']; exact hz))

#print axioms nominal_tests
#print axioms InverseRows.table
end Closing.Local.Escape

