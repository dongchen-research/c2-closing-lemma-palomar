module

public import ClosingVerification.StripObservedActual
public import ClosingVerification.PerturbRowsRule

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A realized old row gives all measured rounds. Realization of the
new row gives its endpoint test, with the *same* physical endpoints. -/
noncomputable section
namespace Closing.StripObserved
open Function Filtration Carry StripOrbit DigitsReal
open Fold Fold.Perturb Fold.Nominal Fold.Nominal.Rows LinkRound
set_option maxHeartbeats 1650000

section Coarse
variable {s B C Δ U V x y : ℝ} {d : Switch.Data Δ}

theorem LowAt.matched (h : Margins Δ s B C) (hΔ : 2*Δ ≤ 1/1024)
    (hu : |U| ≤ B) (hv : |V| ≤ B) (ha : LowAt d s C U V x y) : Matched d (s^4) x y := by
  obtain ⟨j,e,z,hz,a,b,rfl,rfl,he,hf⟩ := ha
  have hs := h.pos
  have aux (i : Fin 4) (t w u : ℝ) (hb : |u| ≤ B)
      (hc : |w-((1-s^4)*t+s*u/width i)| ≤ C*s^5) :
      |cell (s^4) i w - cell (s^4) i ((1-s^4)*t)| ≤ s^4/1024 := by
    have hu' : |s*u/width i| ≤ B*s := by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le (wid i).1),abs_mul,abs_of_pos hs]
      exact (div_le_self (by positivity) (wid i).1).trans
        ((mul_le_mul_of_nonneg_left hb hs.le).trans_eq (mul_comm _ _))
    have hm : |w-(1-s^4)*t| ≤ Δ := by
      rw [abs_le]
      constructor <;> linarith only [h.budget,abs_le.mp hc,abs_le.mp hu',pow_pos hs 4]
    rw [cell,cell,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (mul_pos (pow_pos hs _) (RoundBox.width_pos i)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul (wid i).2 hm (abs_nonneg _) (by norm_num)).trans hΔ)
      (pow_pos hs 4).le).trans_eq (by ring)
  refine ⟨j,e,z,hz,?_⟩
  have hmodel : Closing.Gate.model (s^4) j e z =
      (cell (s^4) j.castSucc ((1-s^4)*(digit e+z.1)),
       cell (s^4) j.succ ((1-s^4)*(digit e+z.1+z.2/width j.succ))) := by
    have hw := RoundBox.width_pos j.succ
    apply Prod.ext
    · simp only [Closing.Gate.model,cell];ring
    · simp only [Closing.Gate.model,cell]
      field_simp
  rw [hmodel,Prod.norm_def]
  exact max_le (aux _ _ _ _ hu he) (aux _ _ _ _ hv hf)

end Coarse

variable {M : Type} {G : M → M} {R : Regions M} {root : M} {vs : List Visit}
  {c : Filtration.Readings M} {i : ℕ} {s B C Δ U V p q D : ℝ} {d : Switch.Data Δ}
  {x y : Node M} {w : Window.LinkScalars} {X : State} {entry : StripStep.Entry}

theorem Precise.classified (h : Precise d G c s p q B C U V i x)
    (hΔ : 2*Δ ≤ 1/1024) : Classified d G c (s^4) p q (i+1) x.1 x.2 := by
  unfold Classified
  dsimp only
  cases hk : high (i+1) x.2 with
  | false => exact (h.first hk).2.2.matched h.margins hΔ h.ub h.vb
  | true =>
    simp only [high,decide_eq_true_eq] at hk
    cases hj : high (i+1+1) x.2 with
    | false =>
      obtain ⟨u,v,hu,hv,he⟩ := h.later _ le_rfl (by omega) (by omega) (by omega) hj
      exact he.matched h.margins hΔ hu hv
    | true =>
      simp only [high,decide_eq_true_eq] at hj
      have hr := pow_pos h.margins.pos 4
      have hid := h.margins.wide
      have he : Endpoint Δ (s^4) 3 (enter G c p (i+1+1) x.1) ∧
          Endpoint Δ (s^4) 0 (leave c q (i+1+1) (exit G x)) := by
        rw [enter_step h.pu,leave_step h.qu]
        cases ht : high (i+1+1+1) x.2 with
        | false =>
          obtain ⟨u,v,hu,hv,hl⟩ := h.later _ (by omega) le_rfl (by omega) (by omega) ht
          obtain ⟨j,h₁,h₂⟩ := hl.ends h.margins hu hv
          exact deep_cells hr hid h.margins.angle h.prate h.qrate
            ((h₁.near hr).trans (by linarith)) ((h₂.near hr).trans (by linarith))
        | true =>
          obtain ⟨h₁,h₂⟩ := h.far ht
          apply deep_cells (i := 3) (j := 0) hr hid h.margins.angle h.prate h.qrate
          · exact h₁
          · simpa [digit] using h₂
      have h₁ := he.1.near hr
      have h₂ := he.2.near hr
      norm_num [digit] at h₁ h₂
      exact ⟨h₁.trans (by linarith),h₂.trans (by linarith)⟩


theorem data_of_realized (ho : OrbitList G R root vs) (hl : 0 < (layer vs i).length)
    (hp : PreciseAt d G R root c s p q B C U V i)
    (hΔ : 2*Δ ≤ 1/1024) (h : Realized G R root c s p q i X)
    (hv : Valid X s D) (he : sensitivity s ≤ s^4/1024)
    (hh : Window.SmallLinks (1/10000) (disp X s)) :
    Data d G R root c (s^4) p q (disp X s) i := by
  obtain ⟨x,hx⟩ := cycle ho hl
  have ht := hp x hx.head
  have hr := pow_pos ht.margins.pos 4
  have hs := ht.margins.size
  refine ⟨hr,hs,ht.margins.angle,ht.pu,ht.qu,ht.prate.trans (by linarith),
    ht.qrate.trans (by linarith),fun x v hx => (hp (x,v) hx).classified hΔ,hh,?_⟩
  apply gaps_of_link hr
  intro x v hx y a hg hy w hw
  obtain ⟨j,z,hz,h₁,h₂⟩ := h x v hx y a hg hy hw
  have ha := hv.end_error (by unfold sensitivity; positivity) hz
  rw [h₁,h₂] at ha
  exact ha.trans he

theorem same_box {r t : ℝ} {j k : Fin 4} {z : Ends} (hr : 0 < r) (hs : r ≤ 1/1024)
    (hz : z ∈ bset r j) (ht : |t| ≤ 21/10) (he : z.1 = StripOrbit.cell r k t) : j = k := by
  have h₁ := hz.1.trans (RoundBox.radius_le hr j)
  have h₂ : |r*digit j| ≤ r := by
    rw [abs_mul,abs_of_pos hr];exact mul_le_of_le_one_right hr.le (dig j)
  have h₃ := on_cell (i := k) hr ht
  rw [← he] at h₃
  unfold Tuning.center at h₁
  apply StripOrbit.separation
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem realized_at (h : Realized G R root c s p q i X)
    (hr : 0 < s^4) (hs : s^4 ≤ 1/1024)
    (hx : Kept G R i root x) (hy : Kept G R i root y) (hg : Edge G R i x y)
    {j : Fin 4} {t : ℝ} (ht : |t| ≤ 21/10)
    (he : leave c q (i+1) (exit G x) = StripOrbit.cell (s^4) j t) :
    ∃ z ∈ bset (s^4) j, z.1 = StripOrbit.cell (s^4) j t ∧ X.F z = enter G c p (i+1) y.1 := by
  obtain ⟨k,z,hz,h₁,h₂⟩ := h _ _ hx _ _ hg hy ⟨j,t,ht,he⟩
  have hz₁ := h₁.trans he
  have heq := same_box hr hs hz ht hz₁
  subst k
  exact ⟨z,hz,hz₁,h₂⟩

theorem Data.tracks (h : Data d G R root c (s^4) p q w i)
    (ho : OrbitList G R root vs) (hl : 0 < (layer vs i).length)
    (hp : PreciseAt d G R root c s p q B C (Window.U entry) (Window.W entry) i)
    (hr : Realized G R root c s p q i X) : Tracks d s C entry X := by
  intro e
  obtain ⟨x,y,⟨u⟩⟩ := h.all_rounds ho hl e
  have hm := h.measured hp u
  refine ⟨W u,T u,hm.start,hm.finish,hm.low,?_⟩
  intro j
  obtain ⟨hx,hy,hg,_⟩ := u.vertices j
  obtain ⟨h₁,h₂,_,_,ht,_⟩ := h.observed_link u j
  obtain ⟨z,hz,hz₁,hz₂⟩ := realized_at hr h.pos h.small hx hy hg ht h₁
  exact ⟨z,hz,hz₁,hz₂.trans h₂⟩

theorem Data.ends_observed (h : Data d G R root c (s^4) p q w i)
    (ho : OrbitList G R root vs) (hl : 0 < (layer vs i).length)
    (hp : PreciseAt d G R root c s p q B C U V i)
    (hr : Realized G R root c s p q (i+1) X) : EndsObserved X s Δ := by
  intro e
  obtain ⟨x,y,⟨u⟩⟩ := h.all_rounds ho hl e
  have hm := h.measured hp u
  obtain ⟨v,j,hv,hj,hz⟩ := hm.left
  obtain ⟨t,k,ht,hk,_⟩ := hm.right
  obtain ⟨z,ha,hb,hc⟩ := realized_at hr h.pos h.small u.left u.right u.gap hz hv
  exact ⟨z,t,v,k,j,ha,hb,hc.trans ht,hk,hj,hz⟩

#print axioms data_of_realized
#print axioms Data.tracks
#print axioms Data.ends_observed


section Physical
variable {L P t a : ℝ} {seed : Switch.Seed} {arc : Nominal.Arcs d}
    {u : Fold.Perturb.Scale arc s L P} {v : ℕ → ℝ}

/-- To apply the analytic induction rule it suffices to propagate
realization. Neither Tracks nor EndsObserved needs to be assumed.
An arbitrary further invariant can record the two physical endpoints. -/
theorem physical_of_realized (ho : OrbitList G R root vs)
    (hp : Parameters s p q t a) (hΔ : 2*Δ ≤ 1/1024)
    (hprec : ∀ i, Switch.magnitude s i seed ≤ 1 →
      let x := Switch.atLevel s seed i 0
      PreciseAt d G R root c s p q B L (Window.U x) (Window.W x) i)
    (ok : ℕ → State → Prop) (h₀ : ok 0 X)
    (hr : ∀ i Y, ok i Y → Realized G R root c s p q i Y)
    (step : ∀ i Y, ok i Y → Valid Y s u.D → Switch.magnitude s i seed ≤ 1 →
      0 < (layer vs i).length → Data d G R root c (s^4) p q (disp Y s) i →
      let x := Switch.atLevel s seed i 0
      Improved Y s u.A u.ρ x → ∀ E J : Fold.Perturb.Arcs,
        PerturbArc.Central arc s (Window.U x) (Window.W x) u.τ u.C u.H u.W P
          (Window.z x) (Window.jet x) E J →
        let f := PerturbArc.family arc s (Window.U x) (Window.W x) E J
        Low s u.τ (shiftBound u.A) u.H u.B f →
        ∃ g : RoundBox.CellsAt, (∀ i j, Estimate (s^4) u.τ (error s) f i j (g j i)) ∧
          (u.TestedAt x Y p q t a g f E J →
            ok (i+1) (advance Y (s^4) u.τ p q t a (v i) g))) :
    Physical u p q t a v seed G R root vs c X := by
  refine ⟨ok,h₀,?_⟩
  intro i Y hY hv hm hl hw x
  have h := hprec i hm
  have hd := data_of_realized ho hl h hΔ (hr i Y hY) hv (u.gain_at hp).align hw
  refine ⟨hr i Y hY,hd.tracks ho hl h (hr i Y hY),?_⟩
  intro hi E J hc f hf
  obtain ⟨g,hg,ht⟩ := step i Y hY hv hm hl hd hi E J hc hf
  exact ⟨g,hg,fun hu => ⟨ht hu,hd.ends_observed ho hl h (hr _ _ (ht hu))⟩⟩

#print axioms physical_of_realized
end Physical


/-- Every new gap is one of the measured rounds, including gaps
through the initial marked point of the list. To prove realization
at the new level it suffices to identify the scalar map on these. -/
theorem Data.next_realized (h : Data d G R root c (s^4) p q w i)
    (hp : PreciseAt d G R root c s p q B C U V i)
    (hnext : ∀ e x y (u : Round G R root c (s^4) p q i e x y),
      Measured d s C U V u → ∃ z ∈ bset (s^4) e, z.1 = leave c q (i+1+1) (exit G x) ∧
        X.F z = enter G c p (i+1+1) y.1) :
    Realized G R root c s p q (i+1) X := by
  intro x v hx y b hg hy _ _
  obtain ⟨e,⟨u⟩⟩ := h.every_gap (x := (x,v)) (y := (y,b)) hx hy hg
  obtain ⟨z,hz,h₁,h₂⟩ := hnext e _ _ u (h.measured hp u)
  exact ⟨e,z,hz,h₁,h₂⟩

#print axioms Data.next_realized

end Closing.StripObserved
