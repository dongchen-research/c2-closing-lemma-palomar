module

public import ClosingVerification.ExponentContract

@[expose] public section
/-! Forward Lyapunov filtration with an actual limit on the middle layer.
The outer inequalities apply to all sufficiently large times. -/
noncomputable section
open Filter Set Topology Module
namespace Closing.Fold.Exponent
open Global
set_option maxHeartbeats 1800000

def Decays (w : ℕ → ℝ) : Prop :=
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n in atTop, q^n * w n ≤ 1

def Grows (w : ℕ → ℝ) : Prop :=
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n in atTop, q^n ≤ w n

def Neutral (w : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < w n) ∧ Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 0)

/-- The middle quotient has dimension 1. Its nonzero classes are
precisely the classes represented by vectors of zero forward rate. -/
def ForwardFlag (w : Ends → ℕ → ℝ) : Prop :=
  ∃ S N : Submodule ℝ Ends, S ≤ N ∧ finrank ℝ S = 13 ∧ finrank ℝ N = 14 ∧
    finrank ℝ (↥N ⧸ S.submoduleOf N) = 1 ∧ finrank ℝ (Ends ⧸ N) = 14 ∧
    (∀ v, Decays (w v) ↔ v ∈ S) ∧
    (∀ v, Neutral (w v) ↔ v ∈ N ∧ v ∉ S) ∧
    (∀ v, Grows (w v) ↔ v ∉ N)

private theorem gap_powers {q a : ℝ} (ha : 0 < a) (hq : a < q) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * a^n < q^n := by
  have h := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hq)
  filter_upwards [h.eventually (eventually_gt_atTop C)] with n hn
  rwa [div_pow,lt_div_iff₀ (pow_pos ha n)] at hn

private theorem small_large {w : ℕ → ℝ} (hw : Neutral w) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n in atTop, 1 ≤ a^n * w n ∧ w n ≤ a^n := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [hw.1,hw.2.eventually (Ioo_mem_nhds (neg_neg_of_pos
    (Real.log_pos ha)) (Real.log_pos ha)), eventually_gt_atTop (0:ℕ)] with n hn h hn'
  have hn0 : 0 < (n : ℝ) := by positivity
  have h₁ := (lt_div_iff₀ hn0).mp h.1
  have h₂ := (div_lt_iff₀ hn0).mp h.2
  constructor
  · apply (Real.log_le_log_iff one_pos (mul_pos (pow_pos ha' n) hn)).mp
    rw [Real.log_mul (pow_pos ha' n).ne' hn.ne',Real.log_pow,Real.log_one]; linarith
  · apply (Real.log_le_log_iff hn (pow_pos ha' n)).mp
    rw [Real.log_pow]; linarith


private theorem negligible {a b : ℕ → ℝ} (ha : Decays a) (hb : Neutral b) :
    ∀ᶠ n : ℕ in atTop, 2 * a n < b n := by
  obtain ⟨q,hq,h⟩ := ha
  obtain ⟨p,hp,hp'⟩ := exists_between hq
  have hp0 := zero_lt_one.trans hp
  filter_upwards [h,small_large hb hp,gap_powers hp0 hp' 2,hb.1] with n hn h1 h2 h3
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (zero_le_one.trans hq.le) n)
  have ht := mul_lt_mul_of_pos_right h2 h3
  linarith only [hn,h1.1,ht]

private theorem dominates {a b : ℕ → ℝ} (ha : Grows a)
    (hb : ∀ q : ℝ, 1 < q → ∀ᶠ n in atTop, b n ≤ q^n) : ∃ q : ℝ, 1 < q ∧
      ∀ᶠ n in atTop, q^n + b n < a n := by
  obtain ⟨p,hp,h⟩ := ha
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  refine ⟨q,hq,?_⟩
  filter_upwards [h,hb q hq,gap_powers (zero_lt_one.trans hq) hq' 2] with n hn h1 h2
  linarith only [hn,h1,h2]

private theorem classify {w : Ends → ℕ → ℝ} {S N : Submodule ℝ Ends}
    (hle : S ≤ N) (hs : finrank ℝ S = 13) (hn : finrank ℝ N = 14)
    (hd : ∀ v ∈ S, Decays (w v))
    (hz : ∀ v ∈ N, v ∉ S → Neutral (w v))
    (hg : ∀ v, v ∉ N → Grows (w v)) : ForwardFlag w := by
  have hdim : finrank ℝ Ends = 28 := by
    simp [Ends,LinkRound.Triple,Right,Left,Angular.Y,Angular.Clock,Module.finrank_prod]
  have hzero : finrank ℝ (↥N ⧸ S.submoduleOf N) = 1 := by
    rw [Submodule.finrank_quotient, (Submodule.submoduleOfEquivOfLe hle).finrank_eq, hs, hn]
  have hpos : finrank ℝ (Ends ⧸ N) = 14 := by
    rw [Submodule.finrank_quotient, hdim, hn]
  have dz (v : Ends) (d : Decays (w v)) (z : Neutral (w v)) : False := by
    obtain ⟨n,hn',hp⟩ := ((negligible d z).and z.1).exists
    linarith
  have dg (v : Ends) (d : Decays (w v)) (g : Grows (w v)) : False := by
    obtain ⟨p,hp,h⟩ := d
    obtain ⟨q,hq,k⟩ := g
    obtain ⟨n,⟨hd',hg'⟩,hn'⟩ := ((h.and k).and (eventually_gt_atTop (0:ℕ))).exists
    have ha := (one_lt_pow₀ hq hn'.ne').trans_le hg'
    exact (ha.trans_le (le_mul_of_one_le_left (zero_lt_one.trans ha).le
      (one_le_pow₀ hp.le))).not_ge hd'
  have zg (v : Ends) (z : Neutral (w v)) (g : Grows (w v)) : False := by
    obtain ⟨q,hq,h⟩ := dominates g (fun a ha => (small_large z ha).mono fun _ he => he.2)
    obtain ⟨n,hn'⟩ := h.exists
    linarith [pow_pos (zero_lt_one.trans hq) n]
  refine ⟨S,N,hle,hs,hn,hzero,hpos,fun v => ⟨?_,hd v⟩,
    fun v => ⟨?_,fun h => hz v h.1 h.2⟩,fun v => ⟨?_,hg v⟩⟩
  · intro d
    by_contra h
    by_cases k : v ∈ N
    · exact dz v d (hz v k h)
    · exact dg v d (hg v k)
  · intro z
    exact ⟨Classical.byContradiction fun h => zg v z (hg v h), fun h => dz v (hd v h) z⟩
  · intro g k
    by_cases h : v ∈ S
    · exact dg v (hd v h) g
    · exact zg v (hz v k h) g

variable {g : Global.Diff} {z : Ends} {e : Ends → M} {x y : Ends}

private theorem add_neutral (hx : Decays (lengths e g z x))
    (hy : ZeroRate (lengths e g z y)) : Neutral (lengths e g z (x+y)) := by
  have he : ∀ᶠ n in atTop, (1/2)*lengths e g z y n ≤ lengths e g z (x+y) n ∧
      lengths e g z (x+y) n ≤ 2 * lengths e g z y n := by
    filter_upwards [negligible hx ⟨Eventually.of_forall hy.1,hy.2⟩] with n hn
    let A := fderiv ℝ (embed ∘ g^[n] ∘ e) z
    change 2 * ‖A x‖ < ‖A y‖ at hn
    change (1/2)*‖A y‖ ≤ ‖A (x+y)‖ ∧ ‖A (x+y)‖ ≤ 2 * ‖A y‖
    rw [map_add]
    constructor <;> linarith [norm_add_le (A x) (A y),show ‖A y‖ ≤ ‖A x + A y‖ + ‖A x‖ by simpa using norm_sub_le (A x + A y) (A x)]
  have hp : ∀ᶠ n in atTop, 0 < lengths e g z (x+y) n :=
    he.mono fun n hn => (mul_pos (by norm_num : (0:ℝ) < 1/2) (hy.1 n)).trans_le hn.1
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hy.scale (by norm_num : (0:ℝ) < 1/2)).2 (hy.scale (by norm_num : (0:ℝ) < 2)).2 ?_ ?_⟩
  · filter_upwards [he] with n hn
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos (by norm_num) (hy.1 n)) hn.1) (Nat.cast_nonneg _)
  · filter_upwards [he,hp] with n hn hp'
    exact div_le_div_of_nonneg_right (Real.log_le_log hp' hn.2) (Nat.cast_nonneg _)


theorem forward_filtration (hs : Signature e g z) {S : Submodule ℝ Ends}
    (hS : finrank ℝ S = 13) (hc : ContractsOn (lengths e g z) S) :
    ForwardFlag (lengths e g z) := by
  let w := lengths e g z
  have hnon (x n) : 0 ≤ w x n := norm_nonneg _
  obtain ⟨⟨⟨U,⟨p,hp,hp'⟩,hr⟩,_⟩,_,v,hv,h⟩ := hs
  obtain ⟨q,hq,hq'⟩ := hc
  let T := Submodule.span ℝ {v}
  let N := S ⊔ T
  have hz (x : Ends) (hx : x ∈ T) (hx' : x ≠ 0) : ZeroRate (w x) := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ((h x).mpr ⟨hx',c,hc.symm⟩).1
  have hd (x : Ends) (hx : x ∈ S) : Decays (w x) := by
    obtain ⟨a,ha,ha'⟩ := exists_between hq
    refine ⟨a,ha,?_⟩
    filter_upwards [hq',gap_powers (zero_lt_one.trans ha) ha' ‖x‖] with n hn he
    apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans hq) n)
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hn x hx) (pow_nonneg (zero_le_one.trans ha.le) n)).trans
      (by rw [mul_comm]; exact he.le)
  have hst : Disjoint S T := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    by_contra hne
    have h0 := hz x hy hne
    obtain ⟨n,hn⟩ := (negligible (hd x hx) ⟨Eventually.of_forall h0.1,h0.2⟩).exists
    linarith [hnon x n]
  have hN : finrank ℝ N = 14 := by
    have ht : finrank ℝ T = 1 := finrank_span_singleton hv
    have he := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hst.eq_bot,finrank_bot,hS,ht,add_zero] at he
    exact he
  have hn (x : Ends) (hx : x ∈ N) (hxs : x ∉ S) : Neutral (w x) := by
    obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have hne : b ≠ 0 := fun h0 => hxs (by rw [h0,add_zero]; exact hy)
    exact add_neutral (hd y hy) (hz b hb hne)
  have hslow (x : Ends) (hx : x ∈ N) (a : ℝ) (ha : 1 < a) :
      ∀ᶠ n in atTop, w x n ≤ a^n := by
    by_cases hxs : x ∈ S
    · obtain ⟨b,hb,hb'⟩ := hd x hxs
      filter_upwards [hb'] with n hn'
      exact (le_mul_of_one_le_left (hnon x n) (one_le_pow₀ hb.le)).trans
        (hn'.trans (one_le_pow₀ ha.le))
    exact (small_large (hn x hx hxs) ha).mono fun _ h0 => h0.2
  have hfast (x : Ends) (hx : x ∈ U) (hx' : x ≠ 0) : Grows (w x) := by
    obtain ⟨a,ha,ha'⟩ := exists_between hp
    have h0 := norm_pos_iff.mpr hx'
    refine ⟨a,ha,?_⟩
    filter_upwards [hp',gap_powers (zero_lt_one.trans ha) ha' ‖x‖⁻¹] with n h1 h2
    rw [inv_mul_lt_iff₀ h0,mul_comm ‖x‖] at h2
    exact h2.le.trans (h1 _ hx)
  have hnu : Disjoint N U := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    by_contra hne
    obtain ⟨a,ha',ha⟩ := dominates (hfast x hy hne) (hslow x hx)
    obtain ⟨n,hn'⟩ := ha.exists
    have hn0 := pow_pos (zero_lt_one.trans ha') n
    linarith
  have htop : N ⊔ U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have he := Submodule.finrank_sup_add_finrank_inf_eq N U
    rw [hnu.eq_bot,finrank_bot,hN,hr,add_zero] at he
    rw [he]
    simp [Ends,LinkRound.Triple,Right,Left,Angular.Y,Angular.Clock,Module.finrank_prod]
  refine classify (S := S) (N := N) le_sup_left hS hN hd hn ?_
  intro x hx
  have hall : x ∈ N ⊔ U := by rw [htop]; trivial
  obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp hall
  have hne : b ≠ 0 := fun h0 => hx (by rw [h0,add_zero]; exact hy)
  obtain ⟨a,ha,he⟩ := dominates (hfast b hb hne) (hslow y hy)
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with n hn'
  let A := fderiv ℝ (embed ∘ g^[n] ∘ e) z
  change a^n + ‖A y‖ < ‖A b‖ at hn'
  change a^n ≤ ‖A (y+b)‖
  rw [map_add]
  have ht : ‖A b‖ ≤ ‖A y + A b‖ + ‖A y‖ := by simpa using norm_sub_le (A y + A b) (A y)
  linarith

#print axioms forward_filtration
end Closing.Fold.Exponent

