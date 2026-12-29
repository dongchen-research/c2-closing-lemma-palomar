module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import ObsWeights
public import Eliminate
public import Ground
public import TupleRank
public import RealDirections

@[expose] public section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar Matrix
noncomputable section
variable (p : Tuple) (hp : AlgebraicIndependent ℚ p) (obs : ContactId → Fin 11 → ground p)
def bigObs (d : ContactId) (i : Fin 11) := algebraMap (ground p) ℂ (obs d i)

theorem family_eq : (small p obs).extend ℂ = actualFamily p (bigObs p obs) :=
  small_large p obs

include hp in
theorem independentP :
    AlgebraicIndependent (ground p) (fun i : Fin 12 × Fin 22 => matrixP p i.1 i.2) :=
  (ground_independent p hp).comp (testEquiv.symm.prodCongr formEquiv.symm)
    (testEquiv.symm.prodCongr formEquiv.symm).injective

include hp in
theorem small_common : Common (small p obs) := by
  constructor
  · intro e
    apply (hp.transcendental .del).ne_zero
    rw [← val_eq p .del (by trivial)]
    change valued p .del = 0 at e
    rw [e,map_zero]
  · intro i; rfl
  · intro i; rfl
  · intro i; rfl
  · intro i; rfl
  · rintro ⟨l,e⟩; cases l <;> simp [small,BaseForm.Lab]
  · rintro ⟨l,e⟩; cases l <;> simp [small,BaseForm.Lab]

include hp in
theorem section10 (ho : ∀ d, obs d ≠ 0) (w : ContactId → ℂ) (hw : ∀ d, w d ≠ 0)
    (J : Test → Vec) (s : ℂ)
    (H : {t | (actualFamily p (bigObs p obs)).Represents w (signal3 p J) s t (matrixP p)}.Infinite) :
    ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2 := by
  have he := family_eq p obs
  let R : ((small p obs).extend ℂ).RankData (tauField p) := he.symm ▸ actualRank p hp (bigObs p obs)
  have S : ((small p obs).extend ℂ).Labels := he.symm ▸ actualLabels p hp (bigObs p obs)
  have rank := Family.ranks_of_lift (small p obs) R S ho
  have tang := Family.tangent_of_rank_data _ R
  rw [←he] at H
  have ne : mass ((small p obs).extend ℂ) (.o,.b) ≠ mass ((small p obs).extend ℂ) (.o,.a) := by
    rw [he]
    exact fun h => (by decide : Digit.b ≠ Digit.a) (tuple_M_injective p hp h)
  have q := conic_to_rows (small p obs) (matrixP p) (independentP p hp)
    (small_common p hp obs) w hw rank tang (signal3 p J) s H ne (signalV₀ J) (signalV₁ J)
    (fun d => by rw [he]; exact signal3_v p J d)
  rw [he] at q
  obtain ⟨x,a,z,hx,hj⟩ := q
  apply translation_of_rows hp J x a z (fun l e => hx (l,e))
  intro l e r h u v
  have eq := congrFun (hj (l,e) h u v) (testEquiv r)
  rw [signal3_at,Equiv.symm_apply_apply] at eq
  rw [project_eq]
  exact eq
#print axioms section10
end
end C2.Transfer
