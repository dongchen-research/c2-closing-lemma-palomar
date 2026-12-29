module

public import ClosingVerification.ExponentLimits

@[expose] public section
/-! Exact maximal dimensions of uniformly expanding planes along the
marked times, from the two cone estimates and a single slow unit vector. -/
noncomputable section
open Function Filter Set
namespace Closing.Fold.Exponent
open Global
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

def Expanding (H : ℕ → Prop) (L : ℕ → Ends →L[ℝ] Ends) (U : Submodule ℝ Ends) : Prop :=
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n in atTop, H n → ∀ x ∈ U, q^n * ‖x‖ ≤ ‖L n x‖

def Index (H : ℕ → Prop) (L : ℕ → Ends →L[ℝ] Ends) (d : ℕ) : Prop :=
  (∃ U, Expanding H L U ∧ Module.finrank ℝ U = d) ∧
  ∀ U, Expanding H L U → Module.finrank ℝ U ≤ d

private theorem compare_pow {a q : ℝ} (ha : 0 < a) (hq : a < q) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * a^n < q^n := by
  have h : 1 < q/a := (one_lt_div ha).mpr hq
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C h
  filter_upwards [eventually_ge_atTop N] with n hn
  have h' := hN.trans_le (pow_le_pow_right₀ h.le hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha n)] at h'
  exact h'

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup D] [Module ℝ D] [Module.Finite ℝ D]
  {v : Ends}

private theorem transversality (s : Ends →ₗ[ℝ] E) (hs : ∀ x, ‖s x‖ ≤ ‖x‖)
    (hv : ‖v‖ = 1) (hv' : ‖s v‖ < 1) {x : Ends} {t : ℝ}
    (hx : ‖x - t • v‖ ≤ ‖s (x - t • v)‖) :
    ‖t‖ ≤ (2 / (1 - ‖s v‖)) * ‖x‖ := by
  have hl := norm_sub_norm_le (t • v) x
  rw [norm_sub_rev,norm_smul,hv,mul_one] at hl
  rw [map_sub,map_smul] at hx
  have hu := hx.trans (norm_sub_le _ _)
  rw [norm_smul] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hv')]
  linarith [hs x]

/-- Project after subtracting a multiple of the slow vector. For sufficiently
large marked times the resulting map on U × ℝ has trivial kernel. -/
private theorem projection_count {H : ℕ → Prop} {L : ℕ → Ends →L[ℝ] Ends}
    (s : Ends →ₗ[ℝ] E) (π : Ends →ₗ[ℝ] D) (hs : ∀ x, ‖s x‖ ≤ ‖x‖)
    (hv : ‖v‖ = 1) (hv' : ‖s v‖ < 1)
    (hslow : ∀ α : ℝ, 1 < α → ∃ B : ℝ, ∀ n, H n → ‖L n v‖ ≤ B * α^n)
    (hk : ∀ n, H n → ∀ z, π (L n z) = 0 → ‖z‖ ≤ ‖s z‖ ∧ ‖L n z‖ ≤ ‖z‖)
    (hf : ∃ᶠ n in atTop, H n) {U : Submodule ℝ Ends} (hu : Expanding H L U) :
    Module.finrank ℝ U + 1 ≤ Module.finrank ℝ D := by
  obtain ⟨q,hq,hU⟩ := hu
  obtain ⟨α,hα,hαq⟩ := exists_between hq
  obtain ⟨B,hB⟩ := hslow α hα
  let C := 2 / (1 - ‖s v‖)
  have hc : 0 ≤ C := div_nonneg (by norm_num) (sub_nonneg.mpr hv'.le)
  obtain ⟨n,hn,hu',hpow⟩ := (hf.and_eventually (hU.and
    (compare_pow (by linarith : 0 < α) hαq (1+C+C*B)))).exists
  have hcoeff : 1 + C + C * ‖L n v‖ < q^n := by
    apply lt_of_le_of_lt _ hpow
    rw [add_mul (1+C),mul_assoc C B]
    exact add_le_add (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hα.le))
      (mul_le_mul_of_nonneg_left (hB n hn) hc)
  let A : (↥U × ℝ) →ₗ[ℝ] Ends :=
    U.subtype.comp (LinearMap.fst ℝ U ℝ) -
      (LinearMap.toSpanSingleton ℝ Ends v).comp (LinearMap.snd ℝ U ℝ)
  let P := π.comp ((L n).toLinearMap.comp A)
  have inj : Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨x,hx⟩,t⟩ hker
    change π (L n (x - t • v)) = 0 at hker
    obtain ⟨h1,h2⟩ := hk n hn _ hker
    have ht : ‖t‖ ≤ C * ‖x‖ := transversality s hs hv hv' h1
    have he : x = 0 := by
      by_contra hne
      apply (mul_lt_mul_of_pos_right hcoeff (norm_pos_iff.mpr hne)).not_ge
      have h3 := norm_le_norm_sub_add (L n x) (L n (t • v))
      rw [← map_sub,map_smul,norm_smul] at h3
      have h4 := norm_sub_le x (t • v)
      rw [norm_smul,hv,mul_one] at h4
      calc
        q^n * ‖x‖ ≤ ‖L n x‖ := hu' hn x hx
        _ ≤ ‖x‖ + ‖t‖ + ‖t‖ * ‖L n v‖ :=
          h3.trans (add_le_add (h2.trans h4) le_rfl)
        _ ≤ ‖x‖ + C * ‖x‖ + C * ‖x‖ * ‖L n v‖ :=
          add_le_add (add_le_add le_rfl ht) (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        _ = (1 + C + C * ‖L n v‖) * ‖x‖ := by ring
    have he' : t = 0 := by
      rw [he,norm_zero,mul_zero] at ht
      exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
    exact Prod.ext (Subtype.ext he) he'
  have hr := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_self] at hr
  exact hr

variable {g : M ≃ₜ M} {K : Set Ends} {enc : Ends → M} {dec : M → Ends}
  {F R : Derivs} {B : ℝ → ℝ} {p : Tagged}

private theorem side_count {H J : ℕ → Prop} {P Q : Ends → Prop} {x : M}
    (G : Coordinates g K enc dec F R) (hx : x ∈ enc '' K)
    (hv : ‖v‖ = 1)
    (h : ∀ n, H n → Passage (enc '' K) dec B P Q F R n x (g^[n] x) v)
    (h' : ∀ n, J n → Passage (enc '' K) dec B Q P R F n x (g.symm^[n] x) v)
    (hf : ∃ᶠ n in atTop, H n) (hb : ∃ᶠ n in atTop, J n)
    (s : Ends →ₗ[ℝ] E) (π : Ends →ₗ[ℝ] D) (hs : ∀ z, ‖s z‖ ≤ ‖z‖)
    (hQ : ∀ z, Q z ↔ ‖z‖ ≤ ‖s z‖) (hk : ∀ z, π z = 0 → Q z)
    {U : Submodule ℝ Ends} (hu : Expanding H (fun n => F n (dec x)) U) :
    Module.finrank ℝ U + 1 ≤ Module.finrank ℝ D := by
  have hv' : ‖s v‖ < 1 := by
    by_contra! hn
    have hq := (hQ v).mpr (hv.trans_le hn)
    obtain ⟨n,hn,hb'⟩ := (hb.and_eventually (compare_pow (by norm_num : (0:ℝ) < 3/2)
      (by norm_num : (3:ℝ)/2 < 2) (B (3/2)))).exists
    have h1 := ((h' n hn).2.1 v hq).2
    have h2 := ((h' n hn).2.2.2 (3/2) (by norm_num)).2
    rw [hv,mul_one] at h1 h2
    exact hb'.not_ge (h1.trans h2)
  apply projection_count s π hs hv hv' _ _ hf hu
  · intro α hα
    refine ⟨B α,fun n hn => ?_⟩
    simpa only [hv,mul_one] using ((h n hn).2.2.2 α hα).2
  · intro n hn z hz
    have hleft : LeftInverse (R n (dec (g^[n] x))) (F n (dec x)) := by
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,he⟩ := (h n hn).1
      rw [← he,G.decode a ha,G.decode b hb]
      exact G.left ha hb he.symm
    obtain ⟨hq,he⟩ := (h n hn).2.2.1 _ (hk _ hz)
    rw [hleft z] at hq he
    exact ⟨(hQ z).mp hq,(le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans he⟩

/-- Along the same labelled returns the maximal forward and backward
expansion dimensions are 14 and 13, respectively. -/
theorem Central.index (hc : Central g (enc '' K) dec F R B p v)
    (hp : Frequent p) (H : Coordinates g K enc dec F R) :
    Index (fun n : ℕ => p.2 n = true) (fun n => F n (dec p.1)) 14 ∧
    Index (fun n : ℕ => p.2 (-(n : ℤ)) = true) (fun n => R n (dec p.1)) 13 := by
  obtain ⟨U,S,hU,hS,hu,hs⟩ := hc.plane_counts
  let a := LinearMap.fst ℝ ℝ (Left × Right)
  let b := LinearMap.snd ℝ ℝ (Left × Right)
  let l := (LinearMap.fst ℝ Left Right).comp b
  let r := (LinearMap.snd ℝ Left Right).comp b
  refine ⟨⟨⟨U,⟨2,by norm_num,Eventually.of_forall hu⟩,hU⟩,?_⟩,
    ⟨⟨S,⟨2,by norm_num,Eventually.of_forall hs⟩,hS⟩,?_⟩⟩
  · intro W hw
    have hd := side_count H hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hp.1 hp.2
      l (a.prod r) (fun z => (norm_fst_le z.2).trans (norm_snd_le z)) (fun z => Iff.rfl)
      (by
        intro z hz
        change (z.1,z.2.2) = ((0 : ℝ),(0 : Right)) at hz
        obtain ⟨h1,h2⟩ := Prod.mk.inj hz
        simp [Minus,Prod.norm_def,h1,h2]) hw
    simp [Right,Angular.Y,Angular.Clock,Module.finrank_prod] at hd
    omega
  · intro W hw
    have hd := side_count H.symm hc.2.1 hc.2.2.1 hc.2.2.2.2 hc.2.2.2.1 hp.2 hp.1
      r (a.prod l) (fun z => (norm_snd_le z.2).trans (norm_snd_le z)) (fun z => Iff.rfl)
      (by
        intro z hz
        change (z.1,z.2.1) = ((0 : ℝ),(0 : Left)) at hz
        obtain ⟨h1,h2⟩ := Prod.mk.inj hz
        simp [Plus,Prod.norm_def,h1,h2]) hw
    simp [Left,Angular.Y,Module.finrank_prod] at hd
    omega

#print axioms Central.index
end Closing.Fold.Exponent

