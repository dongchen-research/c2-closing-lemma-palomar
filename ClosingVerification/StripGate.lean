module

public import ClosingVerification.StripAssembly
public import ClosingVerification.MovingTails
public import ClosingVerification.EuclideanClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The gate at a long visit. The plane clock is measured in the
Euclidean norm at the switch. The change from the sup norm is made
once, after estimating the whole passage. The relative modulus is
only raised to the current depth, never to the larger dwell time. -/
noncomputable section
open Filter Set Topology
namespace Closing.StripGate
open Angular Local Local.Escape Center StripOrbit
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

section Clocks
variable {β γ ε δ : ℝ} {n m k : ℕ}

theorem factor {E : Type} [AddCommGroup E] [Module ℝ E] {x : E}
    (hb : 0 < β) (hg : 0 < γ) (hm : k ≤ m) :
    ((-β)^k)⁻¹ • x = (-γ)^(m-k) • ((γ/β)^k • (((-γ)^m)⁻¹ • x)) := by
  rw [smul_smul,smul_smul,← neg_div_neg_eq γ β, div_pow,
    show (-γ)^m = (-γ)^(m-k) * (-γ)^k from
      (congrArg (fun i => (-γ)^i) (Nat.sub_add_cancel hm).symm).trans (pow_add _ _ _)]
  congr 1
  have h₁ := neg_ne_zero.mpr hg.ne'
  have h₂ := neg_ne_zero.mpr hb.ne'
  field_simp

theorem shorter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hg : 0 < γ) (hg' : γ ≤ 1/16) (hm : 0 < m) (h : ‖x‖ ≤ 4) :
    ‖(-γ)^m • x‖ ≤ 1/4 := by
  rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_pos hg]
  have he : γ^m ≤ 1/16 := (pow_le_of_le_one hg.le (by linarith) hm.ne').trans hg'
  exact (mul_le_mul he h (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem scalar_gate {x : ℝ} (hb : 0 < β) (hb' : β ≤ 1/16) (hn : k ≤ n)
    (he : ε ≤ 1/16) (hd : ε ≤ δ) (h : |((-β)^n)⁻¹*x - 1| ≤ ε) :
    Filtration.Gate δ (n-k) (((-β)^k)⁻¹*x) := by
  constructor
  · intro hz
    have hh : n = k := by omega
    subst n
    exact h.trans hd
  · intro hz
    have hi : ‖((-β)^n)⁻¹*x‖ ≤ 4 := by
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [abs_le.mp h]
    have heq := factor (x := x) hb hb hn
    rw [div_self hb.ne',one_pow,one_smul] at heq
    change ‖((-β)^k)⁻¹ • x‖ ≤ _
    rw [heq]
    exact shorter hb hb' hz hi

theorem plane_gate {x : Clock} (z : Direction)
    (hb : 0 < β) (hg : 0 < γ) (hg' : γ ≤ 1/16) (hm : k ≤ m)
    (he : ε ≤ 1/16) (hd : 5*ε ≤ δ) (hr : |(γ/β)^k-1| ≤ ε)
    (h : ‖((-γ)^m)⁻¹ • x - z.val‖ ≤ ε) :
    let y := ((-β)^k)⁻¹ • zRead x
    Filtration.Gate δ (m-k) ‖y‖ ∧
      (m = k → ‖y - zRead z.val‖ ≤ δ) := by
  let v := ((-γ)^m)⁻¹ • zRead x
  let R := (γ/β)^k
  have hv : ‖v - zRead z.val‖ ≤ 2*ε :=
    (EuclideanClock.euclidean_le _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hu : ‖zRead z.val‖ = 1 := Sample.unit z
  have hv' : ‖v‖ ≤ 2 := by linarith [norm_le_norm_sub_add v (zRead z.val)]
  have hr' : |R-1| ≤ ε := hr
  have hw : ‖R • v - zRead z.val‖ ≤ 5*ε := by
    have h₁ : ‖R • v - v‖ ≤ ε*2 := by
      rw [show R • v - v = (R-1) • v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hr' hv' (norm_nonneg _) ((abs_nonneg _).trans hr')
    linarith [norm_sub_le_norm_sub_add_norm_sub (R • v) v (zRead z.val),
      (abs_nonneg _).trans hr']
  have heq : ((-β)^k)⁻¹ • zRead x = (-γ)^(m-k) • R • v := factor hb hg hm
  have h₀ (h₁ : m-k = 0) : ‖((-β)^k)⁻¹ • zRead x - zRead z.val‖ ≤ δ := by
    rw [heq,h₁,pow_zero,one_smul]
    exact hw.trans hd
  refine ⟨⟨fun h₁ => ?_,fun h₁ => ?_⟩,fun h₁ => h₀ (by omega)⟩
  · simpa only [hu] using (abs_norm_sub_norm_le _ _).trans (h₀ h₁)
  · rw [abs_norm,heq]
    exact shorter hg hg' h₁ (by linarith [norm_le_norm_sub_add (R • v) (zRead z.val)])

theorem weak_scalar {x y A : ℝ} (hb : 0 < β) (_ha : 0 < A)
    (h : |(-A)^k*x-y| ≤ β^k * ε) :
    |x/(β/A)^k-((-β)^k)⁻¹*y| ≤ ε := by
  have heq : x/(β/A)^k-((-β)^k)⁻¹*y = ((-β)^k)⁻¹*((-A)^k*x-y) := by
    rw [mul_sub,← mul_assoc,← div_eq_inv_mul ((-A)^k),← div_pow,neg_div_neg_eq,div_pow,div_pow]
    field_simp
  rw [heq,abs_mul,abs_inv,abs_pow,abs_neg,abs_of_pos hb,inv_mul_le_iff₀ (by positivity)]
  exact h

#print axioms scalar_gate
#print axioms plane_gate
#print axioms weak_scalar
end Clocks


section Readout
variable {β γ ε t r A B : ℝ} {n m k : ℕ}

def pair (P Q : Model) : ℝ × ℝ := (P.1.2.2.1,Q.1.2.2.1)

def switchPair (r : ℝ) (x : Angular.V) : ℝ × ℝ :=
  ((Local.physical r x).2.2.1,(Local.physical r x).2.2.2 0)

theorem switch_linear (u : Angular.U) (x : Concrete.V) (h : ℝ) :
    switchPair r (axis u + h • Sample.inputs x) =
      switchPair r (axis u) + h • switchPair r (Sample.inputs x) := by
  change switchPair r (((0,0,u) : Angular.V) + h • Sample.inputs x) =
    switchPair r (0,0,u) + _
  apply Prod.ext <;>
    simp [switchPair,Local.physical,Local.X₀,Local.X₁,Local.Y₀,Local.Y₁,
      Quadrics.M₁,Quadrics.M₂] <;> ring

theorem shift_norm (u : Angular.U) : ‖switchPair r (axis u)‖ = ‖Center.observe r (axis u)‖ := by
  change ‖switchPair r (0,0,u)‖ = ‖Center.observe r (0,0,u)‖
  simp only [switchPair,Center.observe,Prod.norm_def,zero_sub,norm_neg]

theorem read_error (u : Angular.U) (x : Concrete.V) (P Q : Model)
    {h T V : ℝ} (hh : h ≠ 0)
    (hs : ‖h⁻¹ • Center.observe r (axis u)‖ ≤ ε)
    (hc : pair P Q = switchPair r (axis u + h • Sample.inputs x))
    (ht : |T - h⁻¹ * P.1.2.2.1| ≤ ε) (hv : |V - h⁻¹ * Q.1.2.2.1| ≤ ε) :
    ‖(1-T,V) - Closing.Gate.read r x‖ ≤ 2*ε := by
  have hi : ‖(T,V) - h⁻¹ • pair P Q‖ ≤ ε := by
    rw [Prod.norm_def]
    exact max_le ht hv
  have hu : ‖h⁻¹ • pair P Q - switchPair r (Sample.inputs x)‖ ≤ ε := by
    rw [hc,switch_linear,smul_add,inv_smul_smul₀ hh,add_sub_cancel_right,norm_smul,shift_norm]
    rwa [norm_smul] at hs
  have he := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hi hu)
  rw [← two_mul] at he
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,switchPair,Closing.Gate.read,
    Closing.Gate.raw,sub_sub_sub_cancel_left] at he ⊢
  rwa [norm_sub_rev T] at he


/-- Actual unscaled endpoint estimates. Only in the matching case
are the scalar equations required. The clock directions can vary. -/
def Endpoints (β γ A B ε : ℝ) (n m k : ℕ) (P Q : Model) (T V : ℝ) : Prop :=
  |((-β)^n)⁻¹ * P.1.1 - 1| ≤ ε ∧
  (∃ z : Direction, ‖((-γ)^m)⁻¹ • Q.1.2.1 - z.val‖ ≤ ε) ∧
  (n = k → m = k →
    |(-A)^k*T-P.1.2.2.1| ≤ β^k*ε ∧ |(-B)^k*V-Q.1.2.2.1| ≤ β^k*ε)

theorem gate_of_switch {Δ : ℝ} {d₀ : Switch.Data Δ} {P Q : Model} {x : Concrete.V} {u : Angular.U} {T V : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/16) (hg : 0 < γ) (hg' : γ ≤ 1/16)
    (hA : 0 < A) (hB : 0 < B) (hn : k ≤ n) (hm : k ≤ m)
    (he : ε ≤ 1/16) (hd : 5*ε ≤ t*r) (hs : 2*ε ≤ r/2048)
    (hr : |(γ/β)^k-1| ≤ ε)
    (hu : ‖((-β)^k)⁻¹ • Center.observe r (axis u)‖ ≤ ε)
    (h : Endpoints β γ A B ε n m k P Q T V)
    (hp : P.1.1 = (-β)^k*x.1)
    (hq : zRead Q.1.2.1 = (-β)^k • x.2.1)
    (hc : pair P Q = switchPair r (axis u + (-β)^k • Sample.inputs x))
    (hf : ‖Global.equations d₀ x‖ ≤ t*r*(1+‖x‖+‖x‖^2)) :
    GateData d₀ t r (n,m) k (1-T/(β/A)^k) (V/(β/B)^k) := by
  obtain ⟨h₁,⟨z,h₂⟩,h₃⟩ := h
  have ht := scalar_gate hb hb' hn he (by linarith [abs_nonneg ((γ/β)^k-1)] : ε ≤ t*r) h₁
  have hz := plane_gate z hb hg hg' hm he hd hr h₂
  have hβ : (-β)^k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  rw [hp,inv_mul_cancel_left₀ hβ] at ht
  simp only [hq,inv_smul_smul₀ hβ] at hz
  refine ⟨x,ht,hz.1,hf,?_⟩
  intro hn' hm'
  obtain ⟨ht',hv'⟩ := h₃ hn' hm'
  exact ⟨⟨z,hz.2 hm'⟩,(read_error u x P Q hβ hu hc
    (weak_scalar hb hA ht') (weak_scalar hb hB hv')).trans hs⟩

#print axioms read_error
#print axioms gate_of_switch
end Readout


section Residual
variable {Δ : ℝ}

/-- The estimate of Center.Result.gate with the order of quantifiers
made explicit. The coefficient C only uses the original system d,
even when the frame and its domain depend on the scalar scale. -/
theorem uniform_residual (d : Switch.Data Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : Type} [TopologicalSpace P] {p : P} {f : P → Angular.V → Angular.Y}
      {K : Set Angular.V} (a : Center.Result d p f), Center.Domain d p f K →
      ∀ η : ℝ, 0 < η → ∀ᶠ q in 𝓝 p,
      ∀ (t : ℝ) (x : Concrete.V) (M : ℝ), t ≠ 0 → a.input q t x ∈ K → a.Fits q t x M →
        ‖Global.equations d x‖ ≤ C*M*(1+‖x‖) + η*‖x‖^2 := by
  let B := ‖Sample.inputs‖
  let J := ‖jmap d‖
  let E := ‖d.e.toContinuousLinearMap‖
  let C := 1 + E*(1+J*B) + E*B^2
  have he : 0 ≤ E := norm_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  have hj : 0 ≤ J := norm_nonneg (jmap d)
  have hh : 0 ≤ E*B^2 := by positivity
  have h₀ : 1 ≤ C := by unfold C; linarith [show 0 ≤ E*(1+J*B) by positivity]
  have hc : 0 < C := zero_lt_one.trans_le h₀
  refine ⟨C,h₀,?_⟩
  intro P inst p f K a h η hη
  let δ := η/C
  have hd : 0 < δ := div_pos hη hc
  filter_upwards [a.uniform h.compact h.convex h.inside h.regular hd] with q hq
  intro t x M ht hx hf
  let A := Sample.inputs x
  let G := d.system.G A
  let L := jmap d (t⁻¹ • a.J q) A
  let m := (t^2)⁻¹ • a.μ q
  let y := (t^2)⁻¹ • f q (a.input q t x)
  have hf' : ‖y‖ + ‖m‖ ≤ M := hf.1
  have hm : 0 ≤ M := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hf'
  have hA : ‖A‖ ≤ B * ‖x‖ := Sample.inputs.le_opNorm x
  have hl : ‖L‖ ≤ J*M*(B*‖x‖) := by
    refine ((jmap d _).le_opNorm A).trans (mul_le_mul ?_ hA (norm_nonneg _) (by positivity))
    exact ((jmap d).le_opNorm _).trans (mul_le_mul_of_nonneg_left hf.2 hj)
  have hg : ‖y - (G + m + L)‖ ≤ δ * (B*‖x‖)^2 :=
    (hq t A ht hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hA _) hd.le)
  have hG : ‖G‖ ≤ M + J*M*(B*‖x‖) + δ*(B*‖x‖)^2 := by
    have hg' := norm_sub_le y (y - (G + m + L))
    rw [sub_sub_cancel] at hg'
    linarith [norm_le_norm_sub_add G (G+m),norm_le_norm_sub_add (G+m) (G+m+L),
      show ‖G-(G+m)‖ = ‖m‖ by simp,show ‖G+m-(G+m+L)‖ = ‖L‖ by simp]
  have hout : ‖Global.equations d x‖ ≤ E * ‖G‖ := d.e.toContinuousLinearMap.le_opNorm G
  refine (hout.trans (mul_le_mul_of_nonneg_left hG he)).trans ?_
  have hc₁ : E ≤ C := by unfold C; linarith [show 0 ≤ E*(J*B) by positivity]
  have hc₂ : E*J*B ≤ C := by unfold C; linarith
  have hc₃ : E*B^2*δ ≤ η := by
    have h' : E*B^2 ≤ C := by unfold C; linarith [show 0 ≤ E*(1+J*B) by positivity]
    exact (mul_le_mul_of_nonneg_right h' hd.le).trans
      (le_of_eq (mul_div_cancel₀ η hc.ne'))
  linarith only [mul_le_mul_of_nonneg_right hc₁ hm,
    mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ M*‖x‖ by positivity),
    mul_le_mul_of_nonneg_right hc₃ (sq_nonneg ‖x‖)]


theorem move_scale {d : Switch.Data Δ} {r t α B : ℝ} {x : Concrete.V}
    (ht : 0 ≤ t*r) (hb : 0 < B) (hl : B ≤ |α|) (hu : |α| ≤ 1)
    (h : ‖Global.equations d (α • x)‖ ≤
      t*r*B^2*(1+‖α • x‖+‖α • x‖^2)) :
    ‖Global.equations d x‖ ≤ t*r*(1+‖x‖+‖x‖^2) := by
  have ha : 0 < α^2 := by rw [← sq_abs]; exact pow_pos (hb.trans_le hl) _
  have hN : ‖α • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have hB : B^2 ≤ α^2 := sq_abs α ▸ pow_le_pow_left₀ hb.le hl 2
  rw [Global.equations,Sample.scale_quad,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc, mul_comm (α^2) (t*r)]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hB ht)
    (add_le_add (add_le_add le_rfl hN) (pow_le_pow_left₀ (norm_nonneg _) hN 2))
    (by positivity) (mul_nonneg ht ha.le))

#print axioms uniform_residual
#print axioms move_scale
end Residual


section Depth
open Mixed
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
  (c : Solution a p C) (β θ ratio : Global.Diff → ℝ)

/-- First control the observations at the current scale, using the
*unscaled* common shift. No estimate for the shifted hidden vector is
needed. -/
theorem shifts {g : Global.Diff} {i : ℕ} {v : Switch.Tail}
    (hb : 0 < β g) (h : c.good β θ ratio g i v) :
    |ratio g^(i+1)-1| ≤ s^9 ∧
    ‖((-β g)^(i+1))⁻¹ • Center.observe (s^4) (axis (c.recentered.shift g))‖ ≤ s^5 := by
  let w := Switch.atLevel s (c.recentered.seed (s^4) β θ ratio g) i v
  let j := Window.jet w
  have hj : ‖j.1‖ + ‖j.2.1‖ + |j.2.2| ≤ 1 := (le_max_left _ _).trans
    (show Window.mass w ≤ 1 from h)
  have hs := a.scale.pos
  have ht : |Window.U w| + |Window.W w| ≤ 1 := (le_max_right _ _).trans
    (show Window.mass w ≤ 1 from h)
  have hu := c.recentered.observe_depth (s^4) β θ ratio g s hs.ne' hb.ne' i v 0
  simp only [Center.Result.input,map_zero,smul_zero,add_zero,Center.observe_zero] at hu
  constructor
  · have hj' : |(ratio g^(i+1)-1)/s^9| ≤ 1 := by
      change |j.2.2| ≤ 1
      linarith [norm_nonneg j.1,norm_nonneg j.2.1]
    rwa [abs_div,abs_of_pos (by positivity : 0 < s^9),div_le_iff₀ (by positivity),one_mul] at hj'
  · rw [hu,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s^5)]
    apply mul_le_of_le_one_right (by positivity)
    change ‖(Window.U w, Window.W w)‖ ≤ 1
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg (Window.W w)]) (by linarith [abs_nonneg (Window.U w)])

theorem extend_shifts {g : Global.Diff} {i k : ℕ} {v : Switch.Tail} {ε : ℝ}
    (hb : 0 < β g) (hr : |ratio g-1| ≤ s^9) (hs : s ≤ 1)
    (h : c.good β θ ratio g i v) (hi : i+1 ≤ k) (hk : k ≤ i+1+1)
    (he : 3*s^9 ≤ ε) (he' : s^5 ≤ ε) (he'' : s^5 ≤ β g * ε) :
    |ratio g^k-1| ≤ ε ∧
    ‖((-β g)^k)⁻¹ • Center.observe (s^4) (axis (c.recentered.shift g))‖ ≤ ε := by
  obtain ⟨hu,hv⟩ := shifts c β θ ratio hb h
  have hs₀ := a.scale.pos
  rcases (by omega : k = i+1 ∨ k = i+1+1) with rfl|rfl
  · exact ⟨by linarith [abs_nonneg (ratio g^(i+1)-1)],hv.trans he'⟩
  constructor
  · have hr' : |ratio g| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hr,show s^9 ≤ 1 from pow_le_one₀ hs₀.le hs]
    rw [pow_succ,show ratio g^(i+1)*ratio g-1 =
      (ratio g^(i+1)-1)*ratio g + (ratio g-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hu hr' (abs_nonneg _) (by positivity)]
  · rw [pow_succ,mul_inv_rev,← smul_smul,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_neg,abs_of_pos hb,inv_mul_le_iff₀ hb]
    exact hv.trans he''

#print axioms shifts
#print axioms extend_shifts
end Depth


section MixedPoint
open Mixed
variable {f : Global.Diff} {C : Frame f} {g : Global.Diff} {P Q z : Model} {r : ℝ}

/-- The unscaled mixed input is a function of the chart coordinates
at the actual switch. Rescaling after subtracting the common center
always gives a concrete vector, even before any bound on that vector. -/
def mixedInput (C : Frame f) (g : Global.Diff) (r : ℝ) (z : Model) :=
  Local.inverse r (C.replace g z).1

theorem scaled_input {h : ℝ} (hh : h ≠ 0) (u : Angular.U) (A : Angular.V) :
    ∃ x : Concrete.V, A = axis u + h • Sample.inputs x := by
  refine ⟨h⁻¹ • inEuclid (A - axis u),?_⟩
  rw [map_smul,smul_inv_smul₀ hh]
  change A = axis u + (A - axis u)
  abel

theorem mixed_components {u : Angular.U} {h : ℝ} {x : Concrete.V}
    (hp : P = prep z) (hq : Q = C.read g z)
    (he : (C.replace g z).1 = Local.physical r (axis u + h • Sample.inputs x)) :
    P.1.1 = h*x.1 ∧ zRead Q.1.2.1 = h • x.2.1 ∧
      pair P Q = switchPair r (axis u + h • Sample.inputs x) := by
  rw [Frame.replace,pack_eq] at he
  subst P Q
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg (fun p => zRead p.2.1) he
  have e₃ := congrArg (fun p => (p.2.2.1,p.2.2.2 0)) he
  change z.1.1 = 0+h*x.1 at e₁
  change zRead (C.read g z).1.2.1 = 0 + h • x.2.1 at e₂
  rw [zero_add] at e₁ e₂
  exact ⟨e₁,e₂,e₃⟩

/-- Two depth evaluations of the same unscaled point. -/
theorem scaled_input_add {β : ℝ} (u : Angular.U) (x : Concrete.V) (i j : ℕ) :
    axis u + (-β)^(i+j) • Sample.inputs x =
      axis u + (-β)^i • Sample.inputs ((-β)^j • x) := by
  rw [map_smul,smul_smul,pow_add]

#print axioms scaled_input
#print axioms mixed_components
end MixedPoint


section Small
variable {Δ b s t ε : ℝ}

/-- All scalar scale choices precede the chart, perturbation, depth
and dwell times. The coefficient in the residual allows one more
factor of the signed scale when testing the next depth. -/
structure Tuned (d : Switch.Data Δ) (b s t ε : ℝ) : Prop where
  pos : 0 < s
  size : s ≤ 1
  small : ε ≤ 1/16
  clock : 5*ε ≤ t*s^4
  scalar : 2*ε ≤ s^4/2048
  radial : 3*s^9 ≤ ε
  observed : s^5 ≤ ε
  next : s^5 ≤ (b/2)*ε
  residual : ∀ {X : Type} [TopologicalSpace X] {p : X} {f : X → Angular.V → Angular.Y}
      {K : Set Angular.V} (a : Center.Result d p f), Center.Domain d p f K →
      ∀ᶠ q in 𝓝 p, ∀ (h : ℝ) (x : Concrete.V), h ≠ 0 → a.input q h x ∈ K →
        a.Fits q h x (2*s^9) →
        ‖Global.equations d x‖ ≤ t*s^4*(b/2)^2*(1+‖x‖+‖x‖^2)

theorem tuned (d : Switch.Data Δ) (hb : 0 < b) (ht : 0 < t) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ ε, 0 < ε ∧ Tuned d b s t ε := by
  obtain ⟨C,hC,hc⟩ := uniform_residual d
  let B := 3+2/b
  have hB : 3 ≤ B := by unfold B; linarith [show 0 < 2/b by positivity]
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, B*s ≤ 1/4096 :=
    ((show Continuous (fun s : ℝ => B*s) by fun_prop).continuousAt.eventually
      (eventually_le_nhds (show B*0 < 1/4096 by norm_num))).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, 5*B*s ≤ t :=
    ((show Continuous (fun s : ℝ => 5*B*s) by fun_prop).continuousAt.eventually
      (eventually_le_nhds (show 5*B*0 < t by simpa using ht))).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, 2*C*s^5 ≤ t*(b/2)^2 :=
    ((show Continuous (fun s : ℝ => 2*C*s^5) by fun_prop).continuousAt.eventually
      (eventually_le_nhds (show 2*C*0^5 < t*(b/2)^2 by
        simpa using (show 0 < t*(b/2)^2 by positivity)))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,h₁,h₂,h₃] with s hs he hc' hr
  have hs' : s ≤ 1 := by nlinarith
  have h4 : s^4 ≤ 1 := pow_le_one₀ hs.le hs'
  have h5 : 0 < s^5 := by positivity
  have h₀ : B*s^5 ≤ s^4 / 4096 := by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ s^4 by positivity)]
  refine ⟨B*s^5,by positivity,hs,hs',by linarith,?_,by linarith,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ s^4 by positivity)]
  · linarith [pow_le_pow_of_le_one hs.le hs' (by decide : 5 ≤ 9),
      mul_le_mul_of_nonneg_right hB h5.le]
  · linarith [mul_le_mul_of_nonneg_right hB h5.le]
  · have hbb : 1 ≤ (b/2)*B := by unfold B; field_simp; linarith
    linarith [mul_le_mul_of_nonneg_right hbb h5.le]
  · intro X inst p f K a ha
    have hh : C*(2*s^9) ≤ t*s^4*(b/2)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ s^4 by positivity)]
    filter_upwards [hc a ha (t*s^4*(b/2)^2) (by positivity)] with q hq h x hz hx hf
    refine (hq h x _ hz hx hf).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+‖x‖ by positivity)]

#print axioms tuned
end Small


section Assembly
open Mixed Mixed.Frame Local.Escape.FilterData Global
variable {Δ b R s σ l δ t ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
  (c : Verified a p C)

/-- The same good level i, the same strong estimates, and the same
point in the original charts suffice to test either k = i+1 or k = i+2.
In particular no goodness assumption is made at i+1. -/
theorem gates (h : Tuned d b s t ε) (β θ ratio : Global.Diff → ℝ)
    {L U : Set Model} (hL : IsCompact L) (hU : IsCompact U)
    (hiL : L ⊆ inner (form a p) R 1) (hiU : U ⊆ inner (form a p) R 3)
    (hcL : Convex ℝ L) (hcQ : Convex ℝ ((form a p).step 3 '' U))
    (hP : ∀ x, Joint (fun g x => C.P g x) (nominal a p,x))
    (hQ : ∀ x, Joint (fun g x => (C.Q g).symm x) (nominal a p,x))
    {lam D : ℝ} (hl : a.r.lam < lam) (hu : lam ≤ 1) (hd : 0 ≤ D)
    (hr : lam ≤ (b/2)^2) (hb : D * lam ≤ s^9/3 * (b/2)^2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ W ∈ 𝓝 (0 : Model), ∀ᶠ g in 𝓝 (nominal a p),
    b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    C.Planes g L ((form a p).step 3 '' U) →
    ∀ (i n m : ℕ) (v : Switch.Tail) (P Q : ℕ → Model) (z : Model),
      c.toSolution.good β θ ratio g i v →
      stay (C.P g) g false L n P →
      stay (C.Q g) (reverseDiff g) true ((form a p).step 3 '' U) m Q →
      ‖(P 0).2‖ ≤ D → ‖(Q 0).1.2.2.2‖ ≤ D →
      z ∈ W → P n = prep z → Q m = C.read g z →
      mixedInput C g (s^4) z ∈ c.L → ‖(mixedInput C g (s^4) z,(P n).2)‖ ≤ ρ →
      ∀ (k : ℕ), i+1 ≤ k → k ≤ i+1+1 → k ≤ n → k ≤ m →
      ∀ (γ A B T V : ℝ), 0 < γ → γ ≤ 1/16 → ratio g = γ/β g →
      0 < A → 0 < B → Endpoints (β g) γ A B ε n m k (P n) (Q m) T V →
      GateData d t (s^4) (n,m) k (1-T/(β g/A)^k) (V/(β g/B)^k) := by
  obtain ⟨ρ,hρ,W,hW,hw⟩ := c.toSolution.all_depths β θ ratio hL hU hiL hiU hcL hcQ hP hQ
    hl hu hd hr hb
  refine ⟨ρ,hρ,W,hW,?_⟩
  filter_upwards [hw,h.residual c.recentered c.regular] with g hg hf
  intro hβ hβ' hratio hplanes i n m v P Q z hgood hp hq hp' hq' hz hn hm hK hρ'
    k hi hk hkn hkm γ A B T V hγ hγ' he hA hB hend
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb₂ : 0 < b/2 := by positivity
  have hβ₀ := hb₂.trans_le hβ
  have hε : 0 ≤ ε := le_trans (pow_nonneg h.pos.le 5) h.observed
  have ht : 0 ≤ t*s^4 := (by positivity : 0 ≤ 5*ε).trans h.clock
  obtain ⟨hrad,hshift⟩ := extend_shifts c.toSolution β θ ratio hβ₀ hratio h.size
    hgood hi hk h.radial h.observed (h.next.trans (mul_le_mul_of_nonneg_right hβ hε))
  rw [he] at hrad
  have hnz (j : ℕ) : (-β g)^j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ₀.ne')
  obtain ⟨x,hx⟩ := scaled_input (hnz k) (c.recentered.shift g) (mixedInput C g (s^4) z)
  have hphys : (C.replace g z).1 =
      Local.physical (s^4) (axis (c.recentered.shift g) + (-β g)^k • Sample.inputs x) := by
    rw [← hx]
    exact (Local.physical_inverse (by linarith [a.scale.shift]) _).symm
  obtain ⟨h₁,h₂,h₃⟩ := mixed_components hn hm hphys
  refine gate_of_switch hβ₀ hβ' hγ hγ' hA hB hkn hkm h.small h.clock h.scalar
    hrad hshift hend h₁ h₂ h₃ ?_
  let j := k - (i+1)
  let α := (-β g)^j
  have hj : j ≤ 1 := by unfold j; omega
  have hα : b/2 ≤ |α| ∧ |α| ≤ 1 := by
    unfold α
    rw [abs_pow,abs_neg,abs_of_pos hβ₀]
    rcases (show j = 0 ∨ j = 1 by omega) with h₀|h₀
    · rw [h₀,pow_zero]; constructor <;> linarith
    · rw [h₀,pow_one]; exact ⟨hβ,by linarith⟩
  apply move_scale ht hb₂ hα.1 hα.2
  have hinput : c.recentered.input g ((-β g)^(i+1)) (α • x) = mixedInput C g (s^4) z := by
    rw [hx,Center.Result.input]
    unfold α
    rw [← scaled_input_add, show i+1+j = k by unfold j; omega]
  refine hf _ _ (hnz (i+1)) (by rw [hinput]; exact hK) ?_
  apply hg hβ hplanes i n m (hi.trans hkn) (hi.trans hkm) v (α • x) P Q z hgood
    hp hq hp' hq' hz hn hm
  · rw [hinput,hx]
    exact hphys
  · rw [hinput]
    exact hρ'

#print axioms gates
end Assembly


section Passage
open Finset
variable {n m k : ℕ} {β γ ε η δ : ℝ}

/-- An arbitrary perturbed Euclidean rotation is allowed here. The
right side accounts for entrance error as well as accumulated drift. -/
theorem clock_end {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E) (Y : ℕ → E) (a : E) (w : Closing.Passage.Seq)
    (hb : 0 < β) (he : 0 ≤ η)
    (h₀ : ‖Y 0 - a‖ + η/β * (∑ j ∈ range n, w j) ≤ ε)
    (h : ∀ j < n, ‖Y (j+1) - (-β) • (O (Y j))‖ ≤ η*β^j*w j) :
    ‖((-β)^n)⁻¹ • Y n - O^[n] a‖ ≤ ε := by
  have hs := Closing.Passage.stable_clock O Y hb he h
  have hi (j : ℕ) : Isometry (O^[j]) := by
    induction j with
    | zero => exact isometry_id
    | succ j ih =>
      intro u v
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' O _ v,O.isometry.edist_eq]
      exact ih u v
  have hn : (-β)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  refine (norm_sub_le_norm_sub_add_norm_sub _ (O^[n] (Y 0)) _).trans ?_
  rw [← dist_eq_norm (O^[n] (Y 0)),(hi n).dist_eq,dist_eq_norm]
  have hh : ‖((-β)^n)⁻¹ • Y n - O^[n] (Y 0)‖ ≤ η/β * (∑ j ∈ range n, w j) := by
    rw [show ((-β)^n)⁻¹ • Y n - O^[n] (Y 0) =
          ((-β)^n)⁻¹ • (Y n - (-β)^n • O^[n] (Y 0)) by rw [smul_sub,inv_smul_smul₀ hn],
        norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_neg,abs_of_pos hb,
        inv_mul_le_iff₀ (by positivity),← mul_assoc]
    exact hs
  linarith

theorem phase (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) (n : ℕ) :
    ∃ z : Direction, zRead z.val = O^[n] (zRead Local.e) := by
  let Z := O^[n] (zRead Local.e)
  have hZ : ‖Z‖ = 1 := by
    unfold Z
    induction n with
    | zero => exact norm_e
    | succ n ih => rw [Function.iterate_succ_apply',O.norm_map,ih]
  have hz := EuclideanSpace.real_norm_sq_eq Z
  rw [Fin.sum_univ_two,hZ,one_pow] at hz
  exact ⟨⟨Z.ofLp,hz.symm⟩,rfl⟩

theorem endpoints_of_steps (P Q : ℕ → Model) (w u : Closing.Passage.Seq)
    (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) {A B : ℝ}
    (hb : 0 < β) (hg : 0 < γ) (he : 0 ≤ η) (hd : 0 ≤ δ)
    (hp : |(P 0).1.1-1| + η/β * (∑ j ∈ range n, w j) ≤ ε)
    (hq : ‖zRead (Q 0).1.2.1 - zRead Local.e‖ + δ/γ * (∑ j ∈ range m, u j) ≤ ε)
    (hp' : ∀ j < n, |(P (j+1)).1.1 - (-β)*(P j).1.1| ≤ η*β^j*w j)
    (hq' : ∀ j < m,
      ‖zRead (Q (j+1)).1.2.1 - (-γ) • O (zRead (Q j).1.2.1)‖ ≤ δ*γ^j*u j)
    (hs : n = k → m = k →
      |(-A)^k*(P 0).1.2.2.1-(P n).1.2.2.1| ≤ β^k*ε ∧
      |(-B)^k*(Q 0).1.2.2.1-(Q m).1.2.2.1| ≤ β^k*ε) :
    Endpoints β γ A B ε n m k (P n) (Q m) (P 0).1.2.2.1 (Q 0).1.2.2.1 := by
  have h₁ := clock_end (n := n) (ε := ε) (LinearIsometryEquiv.refl ℝ ℝ)
    (fun j => (P j).1.1) 1 w hb he hp hp'
  have h₂ := clock_end (n := m) (ε := ε) O (fun j => zRead (Q j).1.2.1)
    (zRead Local.e) u hg hd hq hq'
  obtain ⟨z,hz⟩ := phase O m
  rw [← hz] at h₂
  refine ⟨?_,⟨z,(EuclideanClock.sup_le _).trans h₂⟩,hs⟩
  change ‖((-β)^n)⁻¹ • (P n).1.1 - id^[n] (1 : ℝ)‖ ≤ ε at h₁
  rw [Function.iterate_id] at h₁
  exact h₁

#print axioms clock_end
#print axioms endpoints_of_steps
end Passage


section Scalar
open Finset
variable {n k : ℕ} {A β γ η σ R ε D : ℝ}

/-- For the longer visit the gamma power is truncated at k, where the
relative modulus is still controlled. The scalar estimate therefore
does not require gamma^n / beta^n to remain bounded. -/
theorem weak_passage (T : ℕ → ℝ) (w : Closing.Passage.Seq)
    (ha : 1 ≤ A) (he : 0 ≤ η) (hb : 0 < β) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hs : 0 ≤ σ) (hσ : A*σ < γ) (hR : 0 ≤ R)
    (hw : ∀ j < n, 0 ≤ w j) (hr : ∑ j ∈ range n, w j ≤ R)
    (ht : η*R ≤ 1/2)
    (h : ∀ j < n, |T (j+1) - (-A)*T j| ≤ η*(w j*|T j| + γ^j*σ^(n-j)))
    (hn : k ≤ n) (hq : (γ/β)^k ≤ 2) (hD : |T n| ≤ D*β^k)
    (hε : Real.exp (2*η*R) * (2*η*(R*D + 2*((A*σ/γ)/(1-A*σ/γ)))) ≤ ε) :
    |(-A)^n*T 0 - T n| ≤ β^k * ε := by
  have h₁ : γ^n ≤ 2*β^k := by
    rw [div_pow,div_le_iff₀ (by positivity)] at hq
    exact (pow_le_pow_of_le_one hg.le hg' hn).trans hq
  have hz : A*σ/γ < 1 := (div_lt_one hg).mpr hσ
  have h₂ : 0 ≤ (A*σ/γ)/(1-A*σ/γ) := div_nonneg (by positivity) (by linarith)
  have hy := Closing.Passage.weak_unscaled T ha he hg hs hσ hw hr ht h
  simp only [smul_eq_mul,Real.norm_eq_abs] at hy
  refine hy.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hD hR)
      (mul_le_mul_of_nonneg_right h₁ h₂)) (by positivity : 0 ≤ 2*η))
        (Real.exp_pos (2*η*R)).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hε (show 0 ≤ β^k by positivity)]

theorem deep_bound {T V : ℝ} (ha : 1 ≤ A) (hb : 0 < β) (hn : k+1 ≤ n)
    (hT : |(-A)^n*T - V| ≤ β^(k+1)*ε) (hV : |V| ≤ D*β^(k+1))
    (hs : (β/A)*(D+ε) ≤ 1/128) : |T| ≤ (β/A)^k/128 := by
  have hA : 0 < A := by linarith
  have h : |(-A)^n*T| ≤ β^(k+1)*ε + D*β^(k+1) := by
    linarith [abs_sub_abs_le_abs_sub ((-A)^n*T) V]
  rw [abs_mul,abs_pow,abs_neg,abs_of_pos hA] at h
  have hu := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hn) (abs_nonneg T)).trans h
  have hl : |T| ≤ (β/A)^(k+1)*(D+ε) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hu]
  rw [pow_succ,mul_assoc] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left hs (show 0 ≤ (β/A)^k by positivity)).trans_eq
    (by ring))

#print axioms weak_passage
#print axioms deep_bound
end Scalar

end Closing.StripGate
