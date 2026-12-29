module

public import ClosingVerification.FiberRead
public import ClosingVerification.FiberLinear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Four nominal arrow tests in the bounded affine charts.
The clock has its Euclidean norm, the fiber its sup norm and the two
residual blocks are measured through the output isomorphism. -/
noncomputable section
namespace Closing.Local.Escape
open Angular Global Filtration Set

def inEuclid (w : V) : Concrete.V := (w.1,zRead w.2.1,WithLp.toLp 2 w.2.2)

theorem norm_rot (z : Clock) : ‖zRead (rot z)‖ = ‖zRead z‖ := by
  have ht (w : Clock) : ‖zRead w‖^2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [ht,ht,rot_norm])

theorem norm_e : ‖zRead e‖ = 1 := by
  have h : ‖zRead e‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    norm_num [zRead,e]
  nlinarith [norm_nonneg (zRead e)]

def ReadBound (b : Box) (M : ℝ) :=
  ∀ q x, basePos q x ∈ b.strip q → |x.1.1| ≤ M ∧ ‖zRead x.1.2.1‖ ≤ M

theorem cont_z : Continuous zRead := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

theorem read_bound (b : Box) : ∃ M, ReadBound b M := by
  have ht (q : Bool) : Continuous (fun p => ((baseRead q p).1, zRead (baseRead q p).2)) :=
    (cont_read q).fst.prodMk (cont_z.comp (cont_read q).snd)
  choose m hm using fun q => (b.stripComp q).exists_bound_of_continuousOn (ht q).continuousOn
  refine ⟨max (m false) (m true),?_⟩
  intro q x hx
  have h := hm q _ hx
  simp only [basePos,base_inverse,Prod.norm_def,Real.norm_eq_abs] at h
  exact max_le_iff.mp (h.trans (by cases q; exact le_max_left _ _; exact le_max_right _ _))

structure Tests (s : Formulas) (E : Sample.OutputEquiv) (M R δ : ℝ) : Prop where
  pos : 0 < δ
  contraction : s.rates.b ≤ 1/10
  clock : s.rates.σ*M < δ
  residual : ‖E.toContinuousLinearMap‖ * (s.rates.lam*R) < δ/4
  inverse : R/s.rates.a < 1/128
  translation : s.r*(1-s.ξ) < 1/32
  factor : s.ζ ≤ 1

def SwitchBox (b : Box) (R r : ℝ) (K : Set Concrete.V) :=
  ∀ x y, Bounded b R false x → Bounded b R true y →
    let p := inEuclid (inverse r (x.1.1,y.1.2.1,x.1.2.2))
    p ∈ interior K ∧ tin p < x.1.2.2.1 + 1/64 ∧ vout p < x.1.2.2.2 0 + 1/64

variable {b : Box} {M R δ : ℝ} {E : Sample.OutputEquiv} {s : Formulas}
    {c : Charts Global.M} {K : Set Concrete.V} {q : Bool} {x y : Model}

theorem Bounded.sizes (h : Bounded b R q x) :
    |x.1.2.2.1| ≤ R ∧ ‖x.1.2.2.2‖ ≤ R ∧ ‖x.2‖ ≤ R := by
  have ht := h.2
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at ht
  exact ⟨ht.1.1,ht.1.2,ht.2⟩

theorem Tests.low (h : Tests s E M R δ) (w : Y) (hw : ‖w‖ ≤ R) :
    ‖E (s.rates.lam • w)‖ < δ/4 := by
  apply lt_of_le_of_lt (E.toContinuousLinearMap.le_opNorm _) (lt_of_le_of_lt _ h.residual)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.rates.hl]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw s.rates.hl.le) (norm_nonneg _)

theorem Tests.high (h : Tests s E M R δ) (w : Y) (hw : ‖s.rates.lam⁻¹ • w‖ ≤ R) :
    ‖E w‖ < δ/4 := by
  simpa only [smul_inv_smul₀ s.rates.hl.ne'] using h.low _ hw

theorem Tests.clockClose (h : Tests s E M R δ) (z : Clock)
    (hz : ‖zRead (s.rates.σ⁻¹ • (z-e))‖ ≤ M) : |‖zRead z‖-1| < δ := by
  have he : zRead z - zRead e = s.rates.σ • zRead (s.rates.σ⁻¹ • (z-e)) := by
    change zRead (z-e) = zRead (s.rates.σ • s.rates.σ⁻¹ • (z-e))
    rw [smul_inv_smul₀ s.rates.hσ.ne']
  rw [← norm_e]
  apply lt_of_le_of_lt (abs_norm_sub_norm_le _ _)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos s.rates.hσ]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz s.rates.hσ.le) h.clock

theorem Tests.mark (h : Tests s E M R δ) (v : ℝ) :
    s.r*(1-s.ξ) - (1+s.ζ)*v < 1/32 + 2*max (-v) 0 := by
  have hh := mul_le_mul_of_nonneg_left (le_max_left (-v) 0) s.mark_sign.le
  have ht := mul_le_mul_of_nonneg_right (show 1+s.ζ ≤ 2 by linarith [h.factor])
    (le_max_right (-v) 0)
  linarith [h.translation]

theorem Tests.decay (h : Tests s E M R δ) (t : ℝ) :
    |-s.rates.b * t| < |t|/10 + 1/20 := by
  rw [abs_mul,abs_neg,abs_of_pos s.rates.hb]
  linarith [mul_le_mul_of_nonneg_right h.contraction (abs_nonneg t)]

theorem Tests.rotate (h : Tests s E M R δ) (z : Clock) :
    |‖zRead z‖| < |‖zRead (s.rates.b⁻¹ • rot z)‖|/10 + 1/20 := by
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  let ht := zRead (s.rates.b⁻¹ • rot z)
  have he : s.rates.b * ‖ht‖ = ‖zRead z‖ := by
    have ha : s.rates.b • ht = zRead (rot z) := by
      change zRead (s.rates.b • s.rates.b⁻¹ • rot z) = _
      rw [smul_inv_smul₀ s.rates.hb.ne']
    rw [← norm_rot z,← ha,norm_smul,Real.norm_eq_abs,abs_of_pos s.rates.hb]
  change _ < ‖ht‖/10 + 1/20
  linarith [mul_le_mul_of_nonneg_right h.contraction (norm_nonneg ht)]

theorem Tests.scalar (h : Tests s E M R δ) (v : ℝ) (hv : |v| ≤ R) :
    -(1/128) < -v / s.rates.a := by
  rw [neg_div,neg_lt_neg_iff]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right ((le_abs_self _).trans hv)
    s.rates.ha.le) h.inverse

theorem Realizes.check (hc : Realizes b R s.r E c)
    (hm : ReadBound b M) (h : Tests s E M R δ) (hk : SwitchBox b R s.r K)
    (i : Fin 4) (hx : Bounded b R (source i) x) (hy : Bounded b R (target i) (s.step i x)) :
    (chart (source i) x,chart (target i) (s.step i x)) ∈
      c.test (Sample.inCoordinates s.B E) K δ (source i) (target i) := by
  fin_cases i
  · let y := s.rates.mark s.r s.ξ s.ζ x
    change Bounded b R true x at hx
    change Bounded b R false y at hy
    change (chart true x,chart false y) ∈ c.test (Sample.inCoordinates s.B E) K δ true false
    simp only [Charts.test,mem_ofPred_eq,hc.l _ _ hy,hc.w _ _ hx,hc.y _ _ hy,
      hc.z _ _ hx,hc.t _ _ hy,hc.v _ _ hx]
    refine ⟨h.low _ hx.sizes.2.2,h.high _ hy.sizes.2.1,?_,h.clockClose _ (hm _ _ hy.1).2,
      h.mark _⟩
    change |1+s.rates.σ*x.1.1-1| < δ
    rw [add_sub_cancel_left,abs_mul,abs_of_pos s.rates.hσ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm _ _ hx.1).1 s.rates.hσ.le) h.clock
  · let y := s.rates.P x
    change Bounded b R false x at hx
    change Bounded b R false y at hy
    change (chart false x,chart false y) ∈ c.test (Sample.inCoordinates s.B E) K δ false false
    simp only [Charts.test,mem_ofPred_eq,hc.l _ _ hy,hc.y _ _ hx,hc.y _ _ hy]
    exact ⟨h.low (flip x.2) (by rw [flip_norm]; exact hx.sizes.2.2),h.decay _⟩
  · let y := switch (Gph s.B s.r) x
    change Bounded b R false x at hx
    change Bounded b R true y at hy
    change (chart false x,chart true y) ∈ c.test (Sample.inCoordinates s.B E) K δ false true
    simp only [Charts.test,mem_ofPred_eq,Charts.lift,hc.u _ _ hx hy,hc.l _ _ hx,hc.w _ _ hy,
      hc.y _ _ hx,hc.z _ _ hy,hc.t _ _ hx,hc.v _ _ hy]
    have ht := hk x y hx hy
    refine ⟨ht.1,?_,ht.2⟩
    let w := Gph s.B s.r (x.1.1,y.1.2.1,x.1.2.2)
    change ‖E w‖ < ‖E x.2‖ + ‖E (w - x.2)‖ + δ/2
    rw [map_sub]
    linarith [norm_le_norm_sub_add (E w) (E x.2),h.pos]
  · let y := s.rates.Q x
    change Bounded b R true x at hx
    change Bounded b R true y at hy
    change (chart true x,chart true y) ∈ c.test (Sample.inCoordinates s.B E) K δ true true
    simp only [Charts.test,mem_ofPred_eq,hc.w _ _ hx,hc.z _ _ hx,hc.z _ _ hy,hc.v _ _ hy]
    exact ⟨h.high _ hy.sizes.2.1,h.rotate _,h.scalar _ hx.sizes.1⟩

#print axioms Realizes.check
end Closing.Local.Escape

