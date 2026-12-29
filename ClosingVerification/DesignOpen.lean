module

public import ClosingVerification.DigitsReal
public import Parameters

@[expose] public section
namespace Closing.Design
open Module Filter Topology Analytic.Digits
set_option Elab.async false
theorem center_cont (i : Fin 4) : ContinuousAt (fun x => center x i) nominal := by
  have h (j : Fin 4) : ContinuousAt (fun x : V => x j) nominal :=
    (continuous_apply j).continuousAt
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact ((h 0).neg.sub (h 1)).sub (h 2)

theorem scale_pos : 0 < scale nominal := by norm_num [scale,center,nominal]

theorem scale_cont : ContinuousAt scale nominal := (center_cont 3).sub (center_cont 0)

theorem digit_cont (i : Fin 4) : ContinuousAt (fun x => digit x i) nominal :=
  ((center_cont 0).neg.div scale_cont scale_pos.ne').add ((center_cont i).div scale_cont scale_pos.ne')

theorem kappa_cont (i : Fin 4) : ContinuousAt (fun x => kappa x i) nominal := by
  have hc := center_cont i
  have h1 : ContinuousAt (fun _ : V => (1:ℝ)) nominal := continuousAt_const
  have hc0 : center nominal i ≠ 0 := by
    fin_cases i <;> norm_num [nominal,center]
  have hp : 0 < 1 + center nominal i ^ 2 := by positivity
  have hm : ContinuousAt (fun x => center x i * (1 + center x i ^ 2)^2) nominal :=
    hc.mul ((h1.add (hc.pow 2)).pow 2)
  exact hm.inv₀ (mul_ne_zero hc0 (pow_ne_zero 2 hp.ne'))

theorem lam_cont : ContinuousAt (fun x : V => (x 3)⁻¹) nominal := by
  have h : ContinuousAt (fun x : V => x 3) nominal := (continuous_apply 3).continuousAt
  have hn : nominal 3 ≠ 0 := by norm_num [nominal]
  exact h.inv₀ hn

theorem nearby_eventually : ∀ᶠ x in 𝓝 nominal, Nearby x := by
  have box {f : V → ℝ} (hf : ContinuousAt f nominal) (a b : ℝ)
      (h : a < f nominal ∧ f nominal < b) :
      ∀ᶠ x in 𝓝 nominal, a < f x ∧ f x < b :=
    (tendsto_const_nhds.eventually_lt hf.tendsto h.1).and (hf.tendsto.eventually_lt tendsto_const_nhds h.2)
  have hl₁ := box (digit_cont 1) (124/1000) (126/1000)
    (by norm_num [digit,mid,scale,center,nominal])
  have hl₂ := box (digit_cont 2) (499/1000) (501/1000)
    (by norm_num [digit,mid,scale,center,nominal])
  have hl₃ := box lam_cont 1 (253/250) (by norm_num [nominal])
  have hk₀ := box (kappa_cont 0) (-2) (-1) (by norm_num [kappa,center,nominal])
  have hk₁ := box (kappa_cont 1) (-4) (-2) (by norm_num [kappa,center,nominal])
  have hk₂ := box (kappa_cont 2) 8 12 (by norm_num [kappa,center,nominal])
  have hk₃ := box (kappa_cont 3) 0 2 (by norm_num [kappa,center,nominal])
  have hp : ∀ᶠ x in 𝓝 nominal, 0 < scale x := tendsto_const_nhds.eventually_lt scale_cont.tendsto scale_pos
  apply (((hl₁.and hl₂).and (hl₃.and hp)).and ((hk₀.and hk₁).and (hk₂.and hk₃))).mono
  rintro x ⟨⟨⟨a,b⟩,⟨c,h⟩⟩,⟨⟨d,e⟩,⟨f,g⟩⟩⟩
  exact Nearby.mk a b c d e f g h

open Analytic.Parameters

/-- Any neighborhood of the nominal data allows all subsequent choices.
The complex version of algebraic independence is retained. -/
theorem choose_design {U : Set V} (hu : U ∈ 𝓝 nominal) :
    ∃ d : Design, d.params ∈ U ∧ AlgebraicIndependent ℚ (embed d.params) := by
  have h := inter_mem hu nearby_eventually
  obtain ⟨A,hA,ho,hm⟩ := mem_nhds_iff.mp h
  obtain ⟨x,hx,hi,_⟩ := choose_open ℚ ho ⟨nominal,hm⟩
  obtain ⟨hx₁,hx₂⟩ := hA hx
  let d := ofTuple x (independence_transfer hi).1 hx₂
  have hd : d.params = x := by
    funext i
    fin_cases i <;> rfl
  exact ⟨d,hd.symm ▸ hx₁,by rw [hd]; exact hi⟩

theorem exists_design : Nonempty Design := by
  obtain ⟨d,_⟩ := choose_design (U := Set.univ) univ_mem
  exact ⟨d⟩

#print axioms nearby_eventually
#print axioms choose_design
#print axioms exists_design
end Closing.Design
