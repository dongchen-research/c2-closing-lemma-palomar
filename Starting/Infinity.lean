module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Proposition 2.2(1). Control at infinity

For finite-dimensional real normed Z and U write x = (h,z,u). Two
homogeneous rows suffice. At zero clocks the first row excludes all
nonzero u. Modify the second row by adding L times the clock form.
The proof works at the limiting system obtained by dividing that row by L.
Its nonzero common zeros have h ≠ 0 and exact clock equality. Compactness
on the unit sphere gives strict bounds simultaneously for every sufficiently
large L and every parameter in a fixed neighborhood of the original rows.
-/

open Set Filter Topology

@[expose] public noncomputable section

namespace Starting.Infinity

abbrev Variables (Z U : Type) := ℝ × Z × U

variable {Z U P : Type} [NormedAddCommGroup Z] [NormedAddCommGroup U]
  [NormedSpace ℝ Z] [NormedSpace ℝ U] [TopologicalSpace P]

def clock (x : Variables Z U) : ℝ := x.1^2 - ‖x.2.1‖^2

def Strict (C : ℝ) (x : Variables Z U) : Prop :=
  ‖x.2.2‖ < C * |x.1| ∧ |clock x| < x.1^2 / 10

def Bound (C : ℝ) (x : Variables Z U) : Prop :=
  ‖x.2.2‖ ≤ C * |x.1| ∧ |‖x.2.1‖^2 - x.1^2| ≤ x.1^2 / 10

def Homogeneous (f : Variables Z U → ℝ) : Prop :=
  ∀ a : ℝ, ∀ x, f (a • x) = a^2 * f x

theorem homogeneous_clock : Homogeneous (clock (Z := Z) (U := U)) := by
  intro a x
  simp only [clock, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_sub]

omit [NormedSpace ℝ Z] [NormedSpace ℝ U] in
theorem clock_cont : Continuous (clock (Z := Z) (U := U)) :=
  (continuous_fst.pow 2).sub (continuous_snd.fst.norm.pow 2)

set_option maxHeartbeats 500000 in
omit [NormedSpace ℝ Z] [NormedSpace ℝ U] in
theorem strict_open (C : ℝ) : IsOpen {x : Variables Z U | Strict C x} := by
  have hu : IsOpen {x : Variables Z U | ‖x.2.2‖ < C * |x.1|} :=
    isOpen_lt continuous_snd.snd.norm (continuous_const.mul continuous_fst.abs)
  have hz : IsOpen {x : Variables Z U | |clock x| < x.1 ^ 2 / 10} :=
    isOpen_lt clock_cont.abs ((continuous_fst.pow 2).div_const 10)
  exact hu.inter hz

omit [NormedSpace ℝ Z] [NormedSpace ℝ U] in
theorem Strict.bound {C : ℝ} {x : Variables Z U} (h : Strict C x) : Bound C x := by
  refine ⟨h.1.le, ?_⟩
  rw [abs_sub_comm]
  exact h.2.le

theorem Strict.of_smul {C a : ℝ} {x : Variables Z U} (ha : 0 < a)
    (h : Strict C (a • x)) : Strict C x := by
  rcases h with ⟨hu,hz⟩
  rw [homogeneous_clock a x, abs_mul, abs_of_pos (sq_pos_of_pos ha),
    Prod.smul_fst, smul_eq_mul, mul_pow, mul_div_assoc] at hz
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_pos ha] at hu
  rw [mul_left_comm C] at hu
  exact ⟨(mul_lt_mul_iff_right₀ ha).mp hu, (mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)).mp hz⟩

omit [NormedSpace ℝ Z] [NormedSpace ℝ U] in
/-- At the limiting zeros on the unit sphere, the height cannot vanish. -/
theorem nonzero_height {F : Variables Z U → ℝ}
    (haxis : ∀ u, F (0,0,u) = 0 → u = 0)
    {x : Variables Z U} (hx : x ≠ 0) (hf : F x = 0) (hc : clock x = 0) : x.1 ≠ 0 := by
  rcases x with ⟨h,z,u⟩
  change h ≠ 0
  intro he
  subst h
  have hz : z = 0 := by simpa [clock] using hc
  subst z
  obtain rfl := haxis _ hf
  exact hx rfl

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U]

private theorem sphere_cover (F : Variables Z U → ℝ) (hf : Continuous F)
    (haxis : ∀ u, F (0,0,u) = 0 → u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.sphere (0 : Variables Z U) 1,
      F x ≠ 0 ∨ clock x ≠ 0 ∨ Strict C x := by
  let S (n : ℕ) := {x | F x ≠ 0 ∨ clock x ≠ 0 ∨ Strict (n:ℝ) x}
  have ho (n : ℕ) : IsOpen (S n) :=
    (isClosed_eq hf continuous_const).isOpen_compl.union
      ((isClosed_eq clock_cont continuous_const).isOpen_compl.union (strict_open _))
  have hcov : Metric.sphere (0 : Variables Z U) 1 ⊆ ⋃ n, S n := by
    intro x hx
    apply mem_iUnion.mpr
    by_cases he : F x = 0
    · by_cases hg : clock x = 0
      · have hne : x ≠ 0 := by
          intro h
          simpa [h] using mem_sphere_zero_iff_norm.mp hx
        have hh := nonzero_height haxis hne he hg
        obtain ⟨m,hm⟩ := exists_nat_gt (‖x.2.2‖ / |x.1|)
        refine ⟨m, Or.inr (Or.inr ⟨(div_lt_iff₀ (abs_pos.mpr hh)).mp hm,?_⟩)⟩
        rw [hg,abs_zero]
        exact div_pos (sq_pos_of_ne_zero hh) (by norm_num)
      · exact ⟨0,Or.inr (Or.inl hg)⟩
    · exact ⟨0,Or.inl he⟩
  have hm : Monotone S := by
    intro n m hnm x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1.trans_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hnm) (abs_nonneg _)), h.2⟩)
  obtain ⟨n,hn⟩ := (isCompact_sphere _ _).elim_directed_cover S ho hcov hm.directed_le
  exact ⟨((n+1:ℕ):ℝ), Nat.cast_pos.mpr (Nat.succ_pos _),
    fun _ hx => hm (Nat.le_succ n) (hn hx)⟩

/-- The original system and all sufficiently small changes of its rows obey
both inequalities. The neighborhood of p₀ is independent of L. -/
theorem control_at_infinity (p₀ : P) (F G K : P → Variables Z U → ℝ)
    (hf : Continuous (fun w : P × Variables Z U => F w.1 w.2))
    (hg : Continuous (fun w : P × Variables Z U => G w.1 w.2))
    (hk : Continuous (fun w : P × Variables Z U => K w.1 w.2))
    (hf2 : ∀ p, Homogeneous (F p)) (hg2 : ∀ p, Homogeneous (G p))
    (hk2 : ∀ p, Homogeneous (K p))
    (haxis : ∀ u, F p₀ (0,0,u) = 0 → u = 0)
    (hclock : ∀ x, K p₀ x = clock x) :
    ∃ C : ℝ, 0 < C ∧ ∃ V ∈ 𝓝 p₀, ∀ᶠ L : ℝ in atTop, ∀ p ∈ V, ∀ x,
      F p x = 0 → G p x + L * K p x = 0 →
        Bound C x ∧ (x ≠ 0 → Strict C x) := by
  have hbase : Continuous (F p₀) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC,hcov⟩ := sphere_cover (F p₀) hbase haxis
  have hev : ∀ᶠ q : ℝ × P in 𝓝 (0,p₀), ∀ x ∈ Metric.sphere (0 : Variables Z U) 1,
      F q.2 x = 0 → K q.2 x + q.1 * G q.2 x = 0 → Strict C x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hy : Continuous (fun w : (ℝ × P) × Variables Z U => (w.1.2,w.2)) :=
      continuous_fst.snd.prodMk continuous_snd
    rcases hcov x hx with h | h | h
    · have hne : ∀ᶠ w : (ℝ × P) × Variables Z U in 𝓝 ((0,p₀),x), F w.1.2 w.2 ≠ 0 :=
        (hf.comp hy).continuousAt.eventually_ne h
      exact hne.mono fun _ hn ha => (hn ha).elim
    · have hh : Continuous (fun w : (ℝ × P) × Variables Z U =>
          K w.1.2 w.2 + w.1.1 * G w.1.2 w.2) :=
        (hk.comp hy).add (continuous_fst.fst.mul (hg.comp hy))
      have hne : ∀ᶠ w : (ℝ × P) × Variables Z U in 𝓝 ((0,p₀),x),
          K w.1.2 w.2 + w.1.1 * G w.1.2 w.2 ≠ 0 :=
        hh.continuousAt.eventually_ne (by simp only [hclock, zero_mul, add_zero]; exact h)
      exact hne.mono fun _ hn _ ha => (hn ha).elim
    · have hs : ∀ᶠ w : (ℝ × P) × Variables Z U in 𝓝 ((0,p₀),x), Strict C w.2 :=
        continuous_snd.continuousAt.eventually_mem ((strict_open C).mem_nhds h)
      exact hs.mono fun _ hs _ _ => hs
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨T,hT,V,hV,h⟩ := hev
  refine ⟨C,hC,{p | V p},hV,?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually hT, eventually_gt_atTop (0:ℝ)]
    with L hL hLp p hp x hF hG
  by_cases hx : x = 0
  · subst x
    simp [Bound]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let a := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr hx'
  have hs : a • x ∈ Metric.sphere (0 : Variables Z U) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hx'.ne'
  have hscaled : K p x + L⁻¹ * G p x = 0 := by
    apply (mul_eq_zero.mp (show L * (K p x + L⁻¹ * G p x) = 0 by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul, add_comm, hG])).resolve_left hLp.ne'
  have hstrict : Strict C x := by
    apply Strict.of_smul ha
    apply h hL hp _ hs
    · rw [hf2 p a x, hF, mul_zero]
    · change K p (a • x) + L⁻¹ * G p (a • x) = 0
      rw [hk2 p a x,hg2 p a x,mul_left_comm L⁻¹,← mul_add,hscaled,mul_zero]
  exact ⟨hstrict.bound,fun _ => hstrict⟩

#print axioms control_at_infinity


/-- If f is nonnegative on a compact set and g is positive on the zero
set of f, adding a sufficiently large multiple of f to g gives positivity
on the compact set. Neither f nor g has to be nonnegative off that set. -/
theorem add_large {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ K, 0 ≤ f x) (hp : ∀ x ∈ K, f x = 0 → 0 < g x) :
    ∀ᶠ a : ℝ in atTop, ∀ x ∈ K, 0 < g x + a * f x := by
  let V (a : ℝ) := {x | 0 < g x + a * max (f x) 0}
  have ho (a : ℝ) : IsOpen (V a) :=
    isOpen_lt continuous_const (hg.add (continuous_const.mul (hf.max continuous_const)))
  have hcov : K ⊆ ⋃ a, V a := by
    intro x hx
    apply mem_iUnion.mpr
    rcases (hn x hx).eq_or_lt with h | h
    · refine ⟨0, ?_⟩
      show 0 < g x + 0 * max (f x) 0
      simpa using hp x hx h.symm
    · refine ⟨(1 - g x) / f x, ?_⟩
      show 0 < g x + (1 - g x) / f x * max (f x) 0
      rw [max_eq_left h.le, div_mul_cancel₀ _ h.ne']
      linarith
  have hm : Monotone V := by
    intro a b hab x hx
    exact lt_of_lt_of_le hx (add_le_add_right
      (mul_le_mul_of_nonneg_right hab (le_max_right _ _)) _)
  obtain ⟨a,ha⟩ := hK.elim_directed_cover V ho hcov hm.directed_le
  filter_upwards [eventually_ge_atTop a] with b hb x hx
  have h : 0 < g x + b * max (f x) 0 := hm hb (ha hx)
  rwa [max_eq_left (hn x hx)] at h

/-- Combine the rows on the vertical axis. B and D stand for the sums
of the binary and digit equations, Q and A for the two final sums.
The small coefficient is 1/t. Every sign test is confined to the common
kernel of the preceding rows, as in the construction. -/
theorem combine_vertical (B D Q A : U → ℝ)
    (hB : Continuous B) (hD : Continuous D) (hQ : Continuous Q) (hA : Continuous A)
    (b2 : ∀ a : ℝ, ∀ x, B (a • x) = a^2 * B x)
    (d2 : ∀ a : ℝ, ∀ x, D (a • x) = a^2 * D x)
    (q2 : ∀ a : ℝ, ∀ x, Q (a • x) = a^2 * Q x)
    (a2 : ∀ a : ℝ, ∀ x, A (a • x) = a^2 * A x)
    (bpos : ∀ x, 0 ≤ B x) (dpos : ∀ x, B x = 0 → 0 ≤ D x)
    (qpos : ∀ x, B x = 0 → D x = 0 → 0 ≤ Q x)
    (apos : ∀ x, B x = 0 → D x = 0 → Q x = 0 → x ≠ 0 → 0 < A x) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ a : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ x : U,
      x ≠ 0 → 0 < Q x + t⁻¹ * A x + a * D x + b * B x := by
  let S := Metric.sphere (0 : U) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hsb := hs.inter_right (isClosed_eq hB (continuous_const (y := (0:ℝ))))
  have hsbd := hsb.inter_right (isClosed_eq hD (continuous_const (y := (0:ℝ))))
  have first := add_large hsbd Q A hQ hA (fun x hx => qpos x hx.1.2 hx.2)
    (fun x hx hq => apos x hx.1.2 hx.2 hq (by
      intro hz
      simpa [hz] using mem_sphere_zero_iff_norm.mp hx.1.1))
  filter_upwards [first,eventually_gt_atTop (0:ℝ)] with t ht htpos
  let f := fun x => Q x + t⁻¹ * A x
  have hf : Continuous f := hQ.add (continuous_const.mul hA)
  have second := add_large hsb D f hD hf (fun x hx => dpos x hx.2)
    (fun x hx hd => by
      have h := mul_pos (inv_pos.mpr htpos) (ht x ⟨hx, hd⟩)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul, add_comm] at h
      exact h)
  filter_upwards [second] with a ha
  have third := add_large hs B (fun x => f x + a * D x) hB
    (hf.add (continuous_const.mul hD)) (fun x _ => bpos x) (fun x hx he => ha x ⟨hx,he⟩)
  filter_upwards [third] with b hb x hx
  let r := ‖x‖⁻¹
  have hp := norm_pos_iff.mpr hx
  have hr : 0 < r := inv_pos.mpr hp
  have hu : r • x ∈ S := by
    rw [show S = Metric.sphere (0:U) 1 from rfl, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ hp.ne'
  have h := hb (r • x) hu
  dsimp only [f] at h
  rw [q2,a2,d2,b2] at h
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  rw [mul_zero]
  convert h using 1
  ring

#print axioms combine_vertical

end Starting.Infinity
