module

public import ClosingVerification.MixedResidual

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Section 7 at one scale. A good jet and a bound on the two
unscaled strong tails give the residual estimate in the gate. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology Set
namespace Closing.Mixed.Solution
open Center Local Global Angular
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
  (c : Solution a p C) (β θ ratio : Global.Diff → ℝ)

def good (g : Global.Diff) (i : ℕ) (v : Switch.Tail) :=
  Window.mass (Switch.atLevel s (c.recentered.seed (s^4) β θ ratio g) i v) ≤ 1

theorem coefficients {g : Global.Diff} {i : ℕ} {v : Switch.Tail} (h : c.good β θ ratio g i v) :
    let t := (-β g)^(i+1)
    ‖(t^2)⁻¹ • c.recentered.μ g‖ ≤ s^9 ∧ ‖t⁻¹ • c.recentered.J g‖ ≤ s^9 := by
  let w := Switch.atLevel s (c.recentered.seed (s^4) β θ ratio g) i v
  let j := Window.jet w
  have hj : ‖j.1‖ + ‖j.2.1‖ + |j.2.2| ≤ 1 := (le_max_left _ _).trans
    (show Window.mass w ≤ 1 from h)
  have hs := a.scale.pos
  have he := c.recentered.jet_depth (s^4) β θ ratio g s hs.ne' i v
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun x => x.2.1) he
  dsimp only [Prod.smul_fst,Prod.smul_snd] at h₁ h₂ ⊢
  rw [← h₁,← h₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s^9)]
  exact ⟨mul_le_of_le_one_right (by positivity)
    (show ‖j.1‖ ≤ 1 by linarith [norm_nonneg j.2.1,abs_nonneg j.2.2]),
    mul_le_of_le_one_right (by positivity)
    (show ‖j.2.1‖ ≤ 1 by linarith [norm_nonneg j.1,abs_nonneg j.2.2])⟩

/-- The factor at the shortest visit controls all longer visits. -/
theorem strong_power {α lam D η : ℝ} {k n : ℕ}
    (hl : 0 ≤ lam) (hu : lam ≤ 1) (ha : lam ≤ α^2) (hd : 0 ≤ D)
    (hh : D*lam ≤ η*α^2) (hn : k+1 ≤ n) :
    D * lam^n ≤ η * ((-α)^(k+1))^2 := by
  have he : ((-α)^(k+1))^2 = (α^2)^(k+1) := by rw [←pow_mul,mul_comm,pow_mul,neg_sq]
  rw [he,pow_succ',← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl hu hn) hd).trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul hh (pow_le_pow_left₀ hl ha k) (by positivity) ((mul_nonneg hd hl).trans hh)

theorem fits :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ g in 𝓝 (nominal a p),
      ∀ (i : ℕ) (v : Switch.Tail) (x : Concrete.V) (y : Y),
        let t := (-β g)^(i+1)
        let A := c.recentered.input g t x
        c.good β θ ratio g i v → ‖(A,y)‖ ≤ ρ →
        ‖c.full g (A,y)‖ + 2*‖y‖ ≤ s^9*t^2 → c.recentered.Fits g t x (2*s^9) := by
  obtain ⟨ρ,hρ,hr⟩ := c.residual
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with g hg
  intro i v x y t A hj hc he
  obtain ⟨hm,hJ⟩ := c.coefficients β θ ratio hj
  have hs := a.scale.pos
  have h : ‖(t^2)⁻¹ • measure C (s^4) c.u g A‖ ≤ s^9 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
    by_cases ht : t = 0
    · simp only [ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,inv_zero,zero_mul]
      positivity
    · rw [inv_mul_le_iff₀ (by positivity),mul_comm (t^2)]
      exact (hg A y hc).trans he
  change ‖(t^2)⁻¹ • c.recentered.μ g‖ ≤ s^9 at hm
  change ‖t⁻¹ • c.recentered.J g‖ ≤ s^9 at hJ
  exact ⟨(add_le_add h hm).trans_eq (by ring),hJ.trans (by linarith [show 0 < s^9 by positivity])⟩

theorem fits_from_decay :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ g in 𝓝 (nominal a p), ∀ (i n m : ℕ) (v : Switch.Tail)
      (x : Concrete.V) (y : Y) (D lam : ℝ),
      let t := (-β g)^(i+1)
      let A := c.recentered.input g t x
      c.good β θ ratio g i v → ‖(A,y)‖ ≤ ρ →
      0 ≤ lam → lam ≤ 1 → lam ≤ (β g)^2 → 0 ≤ D → D*lam ≤ s^9/3*(β g)^2 →
      i+1 ≤ n → i+1 ≤ m → ‖y‖ ≤ D*lam^n → ‖c.full g (A,y)‖ ≤ D*lam^m →
      c.recentered.Fits g t x (2*s^9) := by
  obtain ⟨ρ,hρ,h⟩ := c.fits β θ ratio
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with g hg
  intro i n m v x y D lam t A hj hb hl hu ha hd hh hn hm hy hw
  apply hg i v x y hj hb
  have h₁ : ‖y‖ ≤ s^9/3*t^2 := hy.trans (strong_power hl hu ha hd hh hn)
  have h₂ : ‖c.full g (A,y)‖ ≤ s^9/3*t^2 := hw.trans (strong_power hl hu ha hd hh hm)
  change ‖c.full g (A,y)‖ + 2*‖y‖ ≤ s^9*t^2
  linarith
#print axioms coefficients
#print axioms strong_power
#print axioms fits_from_decay
end Closing.Mixed.Solution
