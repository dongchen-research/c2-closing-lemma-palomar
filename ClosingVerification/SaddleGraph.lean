module

public import ClosingVerification.SaddlePassage
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! The forward growth graph by contraction of rescaled sequences.
The weight is arbitrary positive. It can be smaller or larger than 1.
One-step equations replace the two geometric series, so no summation
or choice of a terminal value at infinity is needed. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal BoundedContinuousFunction

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]

abbrev Seq (S U : Type*) [NormedAddCommGroup S] [NormedAddCommGroup U] := ℕ →ᵇ (S × U)

structure Gap (s : ℝ) (K : ℝ≥0) (g : S × U → S) (h : (S × U) × U → U) : Prop where
  pos : 0 < s
  lt : K < 1
  g0 : g 0 = 0
  h0 : h 0 = 0
  stable : ∀ x y, dist (g x) (g y) ≤ (K:ℝ) * s * dist x y
  unstable : ∀ x y u v, dist (h (x,u)) (h (y,v)) ≤
    (K:ℝ) * max (dist x y) (dist u v / s)

variable {s : ℝ} {K : ℝ≥0} {g : S × U → S} {h : (S × U) × U → U}

def up (s : ℝ) (X : Seq S U) (i : ℕ) := s^i • (X i)

def st (s : ℝ) (g : S × U → S) (z : S) (X : Seq S U) : ℕ → S
  | 0 => z
  | i+1 => (s^(i+1))⁻¹ • g (up s X i)

def un (s : ℝ) (h : (S × U) × U → U) (X : Seq S U) (i : ℕ) :=
  (s^i)⁻¹ • h (up s X i, (up s X (i+1)).2)

def newSeq (s : ℝ) (g : S × U → S) (h : (S × U) × U → U) (z : S) (X : Seq S U)
    (i : ℕ) := (st s g z X i,un s h X i)

private theorem dist_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (x y : E) : dist (t • x) (t • y) = t * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm]

private theorem up_dist (hs : 0 < s) (X Y : Seq S U) (i : ℕ) :
    dist (up s X i) (up s Y i) ≤ s^i * dist X Y := by
  rw [up,up,dist_smul_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist i) (by positivity)

theorem Gap.un_dist (a : Gap s K g h) (X Y : Seq S U) (i : ℕ) :
    dist (un s h X i) (un s h Y i) ≤ K * dist X Y := by
  have hs := a.pos
  have hz : dist (up s X (i+1)).2 (up s Y (i+1)).2 / s ≤ s^i * dist X Y := by
    rw [div_le_iff₀ hs]
    have h' := up_dist hs X Y (i+1)
    rw [Prod.dist_eq,max_le_iff,pow_succ] at h'
    exact h'.2.trans_eq (by ring)
  unfold un
  rw [dist_smul_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (a.unstable _ _ _ _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (max_le (up_dist hs X Y i) hz) K.coe_nonneg).trans_eq
    (by ring)

theorem Gap.step_dist (a : Gap s K g h) (z t : S) (X Y : Seq S U) (i : ℕ) :
    dist (newSeq s g h z X i) (newSeq s g h t Y i) ≤ max (dist z t) (K * dist X Y) := by
  have hs := a.pos
  unfold newSeq
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨?_,(a.un_dist _ _ _).trans (le_max_right _ _)⟩
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    apply le_max_of_le_right
    simp only [st]
    rw [dist_smul_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (a.stable _ _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (up_dist hs X Y i) (by positivity : 0 ≤ (K:ℝ)*s)).trans_eq
      (by ring)

def bundle {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) {c : ℝ}
    (h : ∀ i, ‖f i‖ ≤ c) : ℕ →ᵇ E :=
  BoundedContinuousFunction.mkOfDiscrete f (c+c) fun i j => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (h i) (h j))

theorem Gap.zero (a : Gap s K g h) (i : ℕ) : newSeq s g h 0 0 i = 0 := by
  have hu : h (0,0) = 0 := a.h0
  cases i <;> simp [newSeq,st,un,up,hu,a.g0]

def Gap.op (a : Gap s K g h) (z : S) (X : Seq S U) : Seq S U :=
  bundle (newSeq s g h z X) (c := max (dist z 0) (K * dist X 0)) fun i => by
    have ht := a.step_dist z 0 X 0 i
    rw [a.zero i,dist_zero_right] at ht
    exact ht

theorem Gap.contract (a : Gap s K g h) (z : S) : ContractingWith K (a.op z) := by
  refine ⟨a.lt,lipschitzWith_iff_dist_le_mul.mpr fun X Y =>
    BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun i => ?_⟩
  have ht := a.step_dist z z X Y i
  rw [dist_self,max_eq_right (by positivity)] at ht
  exact ht

def Growth (s : ℝ) (P : ℕ → S × U) : Prop :=
  ∃ c : ℝ, ∀ i : ℕ, ‖P i‖ ≤ s^i * c

def Orbit (g : S × U → S) (h : (S × U) × U → U) (P : ℕ → S × U) : Prop :=
  ∀ i, (P (i+1)).1 = g (P i) ∧ (P i).2 = h (P i,(P (i+1)).2)

theorem growth_iff (hs : 0 < s) (P : ℕ → S × U) :
    Growth s P ↔ ∃ X : Seq S U, up s X = P := by
  constructor
  · rintro ⟨c,hc⟩
    have h (i : ℕ) : ‖(s^i)⁻¹ • P i‖ ≤ c := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
      exact hc i
    refine ⟨bundle _ h, ?_⟩
    funext i
    change s^i • ((s^i)⁻¹ • P i) = P i
    rw [smul_inv_smul₀ (by positivity)]
  · rintro ⟨X,rfl⟩
    refine ⟨‖X‖,fun i => ?_⟩
    rw [up,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ _) (by positivity)

theorem Gap.fixed_iff (a : Gap s K g h) (z : S) (X : Seq S U) :
    a.op z X = X ↔ (up s X 0).1 = z ∧ Orbit g h (up s X) := by
  have hs := a.pos
  have hzero : up s X 0 = X 0 := by simp [up]
  have hst (i : ℕ) : (up s X i).1 = s^i • (X i).1 := rfl
  have hun (i : ℕ) : (up s X i).2 = s^i • (X i).2 := rfl
  constructor
  · intro hfx
    have he (i : ℕ) : X i = (st s g z X i,un s h X i) :=
      (DFunLike.congr_fun hfx i).symm
    refine ⟨hzero ▸ ?_, fun i => ⟨?_,?_⟩⟩
    · exact congrArg Prod.fst (he 0)
    · rw [hst,he (i+1)]
      exact smul_inv_smul₀ (by positivity : s^(i+1) ≠ 0) _
    · rw [hun,he i]
      exact smul_inv_smul₀ (by positivity : s^i ≠ 0) _
  · rintro ⟨hz,hstep⟩
    apply DFunLike.ext
    intro i
    change (st s g z X i,un s h X i) = X i
    refine Prod.ext ?_ ?_
    · cases i with
      | zero => simpa [st,hzero] using hz.symm
      | succ i =>
        change (s^(i+1))⁻¹ • g (up s X i) = (X (i+1)).1
        rw [← (hstep i).1,hst,inv_smul_smul₀ (by positivity)]
    · change (s^i)⁻¹ • h (up s X i,(up s X (i+1)).2) = (X i).2
      rw [← (hstep i).2,hun,inv_smul_smul₀ (by positivity)]

variable [CompleteSpace S] [CompleteSpace U]

def Gap.trajectory (a : Gap s K g h) (z : S) : Seq S U :=
  ContractingWith.fixedPoint _ (a.contract z)

theorem Gap.spec (a : Gap s K g h) (z : S) (P : ℕ → S × U) :
    up s (a.trajectory z) = P ↔ (P 0).1 = z ∧ Orbit g h P ∧ Growth s P := by
  constructor
  · rintro rfl
    have hh := (a.fixed_iff z (a.trajectory z)).mp (a.contract z).fixedPoint_isFixedPt
    exact ⟨hh.1,hh.2,(growth_iff a.pos _).mpr ⟨_,rfl⟩⟩
  · rintro ⟨hz,ho,hg⟩
    obtain ⟨X,rfl⟩ := (growth_iff a.pos P).mp hg
    have he := (a.fixed_iff z X).mpr ⟨hz,ho⟩
    exact congrArg (up s) ((a.contract z).fixedPoint_unique he).symm

def Gap.graph (a : Gap s K g h) (z : S) : U := (a.trajectory z 0).2

theorem Gap.on_graph (a : Gap s K g h) (p : S × U) :
    p.2 = a.graph p.1 ↔ ∃ P : ℕ → S × U, P 0 = p ∧ Orbit g h P ∧ Growth s P := by
  constructor
  · intro he
    let P := up s (a.trajectory p.1)
    have hp := (a.spec p.1 P).mp rfl
    refine ⟨P,Prod.ext hp.1 ?_,hp.2⟩
    simpa [P,up,graph] using he.symm
  · rintro ⟨P,rfl,hP⟩
    have he := (a.spec (P 0).1 P).mpr ⟨rfl,hP⟩
    simpa [up,graph] using congrArg Prod.snd (congrFun he 0).symm

theorem Gap.graph_lipschitz (a : Gap s K g h) : LipschitzWith K a.graph := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z t
  let X := a.trajectory z
  let Y := a.trajectory t
  have hz : a.op z X = X := (a.contract z).fixedPoint_isFixedPt
  have ht : a.op t Y = Y := (a.contract t).fixedPoint_isFixedPt
  have hb : dist X Y ≤ max (dist z t) (K * dist X Y) := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro i
    calc
      _ = dist (a.op z X i) (a.op t Y i) := by rw [hz,ht]
      _ ≤ _ := a.step_dist z t X Y i
  have hxy : dist X Y ≤ dist z t := by
    rcases le_max_iff.mp hb with h'|h'
    · exact h'
    · by_contra! hgt
      exact (mul_lt_of_lt_one_left (dist_nonneg.trans_lt hgt)
        (show (K:ℝ) < 1 from a.lt)).not_ge h'
  change dist (X 0).2 (Y 0).2 ≤ _
  calc
    _ = dist (a.op z X 0).2 (a.op t Y 0).2 := by rw [hz,ht]
    _ ≤ K * dist X Y := a.un_dist X Y 0
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy K.coe_nonneg

#print axioms Gap.contract
#print axioms Gap.on_graph
#print axioms Gap.graph_lipschitz
end Closing.Saddle

