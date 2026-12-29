module

public import ClosingVerification.CarryTaylor

@[expose] public section
/-! Bootstrap from the signed, global quartic estimates into the fixed
regular arcs. The scale threshold has no dependence on the period,
the depth, the observed heights, or the link functions. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal Filter Topology
noncomputable section

/-- E denotes the offset of the observed point from its digit.
Y denotes the height times the positive round weight. The Taylor
expansion is required only inside the fixed chart of radius ρ. -/
structure Observed (B ρ θ : ℝ) (d : V) (b shift : Three) where
  P : Three
  G : Three
  a : ℝ
  E : Fin 3 → V
  Y : Fin 3 → V
  hb : ∀ i, |b i| ≤ B * θ
  hs : ∀ i, |shift i| ≤ B * θ
  hp : ∀ i, |P i - 1| ≤ B * θ^3
  hg : ∀ i, 1 ≤ B * G i
  hk : ∀ i e, |G i * kappa e| ≤ B
  slope_bound : |a| ≤ B * θ^2
  equation : ∀ e, |intercept d b P + a * digit e + ∑ i, Y i e| ≤ B * θ^4
  neg : ∀ i, Y i 0 ≤ 0
  pos : ∀ i, 0 ≤ Y i 3
  same_sign : ∀ e, (∀ i, Y i e ≤ 0) ∨ (∀ i, 0 ≤ Y i e)
  quartic : ∀ i e, |E i e|^4 ≤ B * |Y i e|
  coord : ∀ i e, |E i e - offset d b shift i| ≤ B * (θ^2 + ∑ j, |Y j e|)
  taylor : ∀ i e, |E i e| ≤ ρ → |Y i e| ≤ ρ → |Y i e - (G i * kappa e) * (E i e)^4| ≤ B*|E i e|^5

def coordConstant (B : ℝ) := 20*B^2
def roundConstant (B : ℝ) := 64*B*(coordConstant B)^5

variable {B ρ θ : ℝ} {d : V} {b shift : Three}

private theorem sum_abs_of_sign {f : Three} (hs : (∀ i, f i ≤ 0) ∨ (∀ i, 0 ≤ f i)) :
    ∑ i, |f i| = |∑ i, f i| := by
  rcases hs with hs|hs
  · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => hs i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonpos (hs i)
  · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hs i)]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hs i)

theorem initial_heights (h : Observed B ρ θ d b shift) (hB : 1 ≤ B)
    (ht : 0 < θ) (ht' : θ ≤ 1) (e : Fin 4) :
    (∑ i, |h.Y i e|) ≤ 5*B*θ^2 := by
  have hb : 0 < B := by linarith
  have hs := abs_le.mp h.slope_bound
  have h0 := abs_le.mp (h.equation 0)
  have h3 := abs_le.mp (h.equation 3)
  norm_num [digit] at h0 h3
  have h0' : (∑ i, h.Y i 0) ≤ 0 := Finset.sum_nonpos fun i _ => h.neg i
  have h3' : 0 ≤ (∑ i, h.Y i 3) := Finset.sum_nonneg fun i _ => h.pos i
  have ht4 : θ^4 ≤ θ^2 := pow_le_pow_of_le_one ht.le ht' (by decide)
  have ht4' := mul_le_mul_of_nonneg_left ht4 hb.le
  have ha : |intercept d b h.P| ≤ 2*B*θ^2 := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ B*θ^2 by positivity]
  have he : |digit e| ≤ 1 := digit_abs e
  have hse : |h.a * digit e| ≤ B*θ^2 := by
    rw [abs_mul]
    simpa using mul_le_mul h.slope_bound he (abs_nonneg _) (by positivity)
  rw [sum_abs_of_sign (f := fun i => h.Y i e) (h.same_sign e),abs_le]
  constructor <;> linarith [abs_le.mp ha, abs_le.mp hse, abs_le.mp (h.equation e),
    show 0 ≤ B*θ^2 by positivity]

theorem initial_offsets (h : Observed B ρ θ d b shift) (hB : 1 ≤ B)
    (ht : 0 < θ) (ht' : θ ≤ 1) (i : Fin 3) (e : Fin 4) :
    |h.E i e|^4 ≤ 5*B^2*θ^2 ∧
    |h.E i e - offset d b shift i| ≤ coordConstant B*θ^2 := by
  have hb : 0 < B := by linarith
  have hall := initial_heights h hB ht ht' e
  have hy : |h.Y i e| ≤ 5*B*θ^2 := le_trans
    (Finset.single_le_sum (f := fun j => |h.Y j e|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)) hall
  constructor
  · linarith [h.quartic i e, mul_le_mul_of_nonneg_left hy hb.le]
  · unfold coordConstant
    have hB' : B ≤ B^2 := by nlinarith
    linarith [h.coord i e,mul_le_mul_of_nonneg_left hall hb.le,
      mul_le_mul_of_nonneg_right hB' (show 0 ≤ θ^2 by positivity),
      show 0 ≤ B^2*θ^2 by positivity]

theorem constants (hB : 1 ≤ B) : 1 ≤ coordConstant B ∧ B ≤ roundConstant B := by
  have hk : 1 ≤ coordConstant B := by unfold coordConstant; nlinarith
  have hh := one_le_pow₀ hk (n := 5)
  unfold roundConstant
  exact ⟨hk,by linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith)]⟩

theorem regular_rounds (h : Observed B ρ θ d b shift) (hB : 1 ≤ B) (hr : 0 < ρ)
    (ht : 0 < θ) (ht' : θ ≤ 1)
    (h1 : 100*(roundConstant B)^2*θ ≤ 1)
    (h2 : 5*B^2*θ^2 ≤ ρ^4)
    (h3 : 5*B^2*θ^2 ≤ (1/(200*(roundConstant B)^2))^4)
    (h4 : coordConstant B*θ^2 ≤ 1/(200*(roundConstant B)^2))
    (h5 : 5*B*θ^2 ≤ ρ) :
    Rounds (roundConstant B) θ d b shift := by
  obtain ⟨hk,hc⟩ := constants hB
  have hC : 0 < roundConstant B := by linarith
  have hb : 0 < B := by linarith
  refine ⟨hB.trans hc,ht,h1,?_,?_,?_,h.P,h.G,h.Y,h.a,?_,?_,?_,?_⟩
  · intro i
    exact (h.hb i).trans (mul_le_mul_of_nonneg_right hc ht.le)
  · intro i
    exact (h.hs i).trans (mul_le_mul_of_nonneg_right hc ht.le)
  · intro i
    obtain ⟨he,hf⟩ := initial_offsets h hB ht ht' i 0
    have hE : |h.E i 0| ≤ 1/(200*(roundConstant B)^2) :=
      le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) (he.trans h3)
    have hr' : |offset d b shift i| ≤ 2 * (1/(200*(roundConstant B)^2)) := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hE,abs_le.mp hf]
    calc
      _ ≤ 100*(roundConstant B)^2*(2 * (1/(200*(roundConstant B)^2))) :=
        mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = 1 := by field_simp; ring
  · intro i
    exact (h.hp i).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro i
    have hg : 0 ≤ h.G i := by
      by_contra! hi
      linarith [h.hg i,mul_neg_of_pos_of_neg hb hi]
    exact (h.hg i).trans (mul_le_mul_of_nonneg_right hc hg)
  · intro e
    exact (h.equation e).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro i e
    obtain ⟨he,hf⟩ := initial_offsets h hB ht ht' i e
    have hE : |h.E i e| ≤ ρ :=
      le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hr.le (he.trans h2)
    rw [mul_right_comm (h.G i) ((offset d b shift i)^4) (kappa e)]
    have hY : |h.Y i e| ≤ ρ := le_trans
      (Finset.single_le_sum (f := fun j => |h.Y j e|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)) ((initial_heights h hB ht ht' e).trans h5)
    exact shifted_taylor hk ht ht' hf (h.hk i e) (h.taylor i e hE hY)

theorem uniform_rounds (hB : 1 ≤ B) (hr : 0 < ρ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ (d : V) (b shift : Three),
      Observed B ρ θ d b shift → Rounds (roundConstant B) θ d b shift := by
  have hC : 0 < roundConstant B := by linarith [(constants hB).2]
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have he (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : f 0 < c) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ c :=
    ((hf.tendsto 0).eventually (eventually_le_nhds hc)).filter_mono nhdsWithin_le_nhds
  have h1 := he (fun t => 100*(roundConstant B)^2*t) (by fun_prop) 1 (by simp)
  have h2 := he (fun t => 5*B^2*t^2) (by fun_prop) (ρ^4) (by simp; positivity)
  have h3 := he (fun t => 5*B^2*t^2) (by fun_prop) ((1/(200*(roundConstant B)^2))^4)
    (by simp; positivity)
  have h4 := he (fun t => coordConstant B*t^2) (by fun_prop) (1/(200*(roundConstant B)^2))
    (by simp; positivity)
  have h5 := he (fun t => 5*B*t^2) (by fun_prop) ρ (by simpa)
  filter_upwards [hpos,ht,h1,h2,h3,h4,h5] with t hp ht' h1' h2' h3' h4' h5' d b s h
  exact regular_rounds h hB hr hp ht' h1' h2' h3' h4' h5'

#print axioms initial_heights
#print axioms uniform_rounds
end
end Closing.CarryImprovement

