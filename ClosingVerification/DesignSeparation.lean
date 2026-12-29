module

public import ClosingVerification.AnchorDigits
public import ClosingVerification.DesignOpen
public import ClosingVerification.CarryDigits

@[expose] public section
/-! The same digit tolerance works on a neighborhood of the nominal
parameters, although the annihilating row may have any normalization. -/
noncomputable section
namespace Closing.Design
open Filter Topology Analytic.Digits

private def residual (c : V) (i : Fin 4) : V →ₗ[ℝ] ℝ where
  toFun v := v i - v 0 - (v 3 - v 0) * c i
  map_add' v w := by simp; ring
  map_smul' a v := by simp; ring

private def probe (c k : V) : V →ₗ[ℝ] ℝ :=
  residual c 2 k • residual c 1 - residual c 1 k • residual c 2

private theorem probe_apply (c k v : V) :
    probe c k v = residual c 2 k * residual c 1 v - residual c 1 k * residual c 2 v := by
  simp [probe]

private theorem probe_zero {x v : V} (hx : AlgebraicIndependent ℚ x) (hv : v ∈ N₀ x) :
    probe (digit x) (kappa x) v = 0 := by
  suffices hk : N₀ x ≤ LinearMap.ker (probe (digit x) (kappa x)) from hk hv
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change probe (digit x) (kappa x) (![fun _ => (1:ℝ),digit x,kappa x] j) = 0
  rw [probe_apply]
  fin_cases j <;> simp [residual,digit_zero,digit_three hx,mul_comm]

private theorem anchor_mem {v : V}
    (h : probe AnchorDigits.digit AnchorDigits.kappa v = 0) :
    v ∈ AnchorDigits.N₀ := by
  let c := AnchorDigits.digit
  let k := AnchorDigits.kappa
  let t := residual c 2 v / residual c 2 k
  have hn : residual c 2 k ≠ 0 := by
    norm_num [residual,k,c,AnchorDigits.kappa,AnchorDigits.centered,AnchorDigits.digit]
  have hv₂ : residual c 2 v = t * residual c 2 k := (div_mul_cancel₀ _ hn).symm
  have hv₁ : residual c 1 v = t * residual c 1 k := by
    rw [probe_apply] at h
    apply mul_left_cancel₀ hn
    change residual c 2 k * residual c 1 v - residual c 1 k * residual c 2 v = 0 at h
    linear_combination h + residual c 1 k * hv₂
  let a := v 0 - t*k 0
  let b := (v 3-v 0) - t*(k 3-k 0)
  have he : v = a • AnchorDigits.columns 0 + b • AnchorDigits.columns 1 +
      t • AnchorDigits.columns 2 := by
    funext i
    change v i = a*1 + b*c i + t*k i
    unfold a b
    fin_cases i
    · change v 0 = _ * 1 + _ * 0 + t * k 0
      ring
    · change v 1 = _ * 1 + _ * c 1 + t * k 1
      change v 1 - v 0 - (v 3-v 0)*c 1 = t * (k 1-k 0-(k 3-k 0)*c 1) at hv₁
      linear_combination hv₁
    · change v 2 = _ * 1 + _ * c 2 + t * k 2
      change v 2 - v 0 - (v 3-v 0)*c 2 = t * (k 2-k 0-(k 3-k 0)*c 2) at hv₂
      linear_combination hv₂
    · change v 3 = _ * 1 + _ * 1 + t * k 3
      ring
  have hm (i : Fin 3) : AnchorDigits.columns i ∈ AnchorDigits.N₀ :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [he]
  exact AnchorDigits.N₀.add_mem (AnchorDigits.N₀.add_mem
    (AnchorDigits.N₀.smul_mem a (hm 0)) (AnchorDigits.N₀.smul_mem b (hm 1)))
    (AnchorDigits.N₀.smul_mem t (hm 2))

private theorem digit_nominal : digit nominal = AnchorDigits.digit := by
  funext i
  fin_cases i <;> norm_num [digit,mid,scale,center,nominal,AnchorDigits.digit]

private theorem kappa_nominal : kappa nominal = AnchorDigits.kappa := by
  funext i
  fin_cases i <;>
    norm_num [kappa,center,nominal,AnchorDigits.kappa,AnchorDigits.centered,AnchorDigits.digit]

private theorem width_nominal : width nominal = AnchorDigits.width := by
  funext i
  fin_cases i <;> norm_num [width,nominal,AnchorDigits.width]

private def weighted (i j : Fin 4 → Fin 4) (x : V) : V :=
  fun e => width x e * (digit x (i e) - digit x (j e))

private theorem anchor_ne (i j : Fin 4 → Fin 4) (h : i ≠ j) :
    probe (digit nominal) (kappa nominal) (weighted i j nominal) ≠ 0 := by
  unfold weighted
  rw [digit_nominal,kappa_nominal,width_nominal]
  intro he
  have hz := AnchorDigits.separation i j (anchor_mem he)
  have hin : Function.Injective AnchorDigits.digit := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num [AnchorDigits.digit] at *
  exact h (funext fun e => hin (sub_eq_zero.mp (hz e)))

private theorem weighted_cont (i j : Fin 4 → Fin 4) :
    ContinuousAt (weighted i j) nominal := by
  apply continuousAt_pi.mpr
  intro e
  have hw : ContinuousAt (fun x => width x e) nominal := by
    fin_cases e
    · exact continuousAt_const
    · exact lam_cont
    · exact lam_cont
    · exact continuousAt_const
  exact hw.mul ((digit_cont (i e)).sub (digit_cont (j e)))

private theorem joint (v : V) :
    ContinuousAt (fun z : V × V => probe (digit z.1) (kappa z.1) z.2) (nominal,v) := by
  have hc (i : Fin 4) : ContinuousAt (fun z : V × V => digit z.1 i) (nominal,v) :=
    (digit_cont i).comp (f:=Prod.fst) (x:=(nominal,v)) continuousAt_fst
  have hk (i : Fin 4) : ContinuousAt (fun z : V × V => kappa z.1 i) (nominal,v) :=
    (kappa_cont i).comp (f:=Prod.fst) (x:=(nominal,v)) continuousAt_fst
  have hw (i : Fin 4) : ContinuousAt (fun z : V × V => z.2 i) (nominal,v) :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  simp only [probe_apply,residual,LinearMap.coe_mk,AddHom.coe_mk]
  exact (((hk 2).sub (hk 0)).sub (((hk 3).sub (hk 0)).mul (hc 2))).mul
    (((hw 1).sub (hw 0)).sub (((hw 3).sub (hw 0)).mul (hc 1))) |>.sub
    ((((hk 1).sub (hk 0)).sub (((hk 3).sub (hk 0)).mul (hc 1))).mul
      (((hw 2).sub (hw 0)).sub (((hw 3).sub (hw 0)).mul (hc 2))))

private theorem stable (i j : Fin 4 → Fin 4) (h : i ≠ j) :
    ∀ᶠ Δ : ℝ in 𝓝[>] 0, ∀ᶠ x in 𝓝 nominal, ∀ W : V,
      dist W (weighted i j x) ≤ 12*Δ → probe (digit x) (kappa x) W ≠ 0 := by
  let v := weighted i j nominal
  have he : ∀ᶠ z : V × V in 𝓝 (nominal,v), probe (digit z.1) (kappa z.1) z.2 ≠ 0 :=
    (joint v).eventually_ne (anchor_ne i j h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  have hs : ∀ᶠ Δ : ℝ in 𝓝[>] 0, Δ < ε/24 :=
    (eventually_lt_nhds (by linarith : (0:ℝ) < ε/24)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs] with Δ hΔ
  have hc : ∀ᶠ x in 𝓝 nominal, dist (weighted i j x) v < ε / 2 :=
    Metric.tendsto_nhds.mp (weighted_cont i j).tendsto _ (by positivity)
  have hx : ∀ᶠ x in 𝓝 nominal, dist x nominal < ε := Metric.ball_mem_nhds _ hε
  filter_upwards [hx,hc] with x h₁ h₂ W hW
  apply hball (a := (x,W))
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt h₁ ((dist_triangle _ _ _).trans_lt (show dist W (weighted i j x) +
    dist (weighted i j x) v < ε by linarith))

private theorem stable_all :
    ∀ᶠ Δ : ℝ in 𝓝[>] 0, ∀ᶠ x in 𝓝 nominal, ∀ i j : Fin 4 → Fin 4, i ≠ j → ∀ W : V,
      dist W (weighted i j x) ≤ 12*Δ → probe (digit x) (kappa x) W ≠ 0 := by
  simp only [eventually_all]
  exact fun i j h => stable i j h

theorem uniform_delta :
    ∃ Δ : ℝ, 0 < Δ ∧ 100*Δ < 1/10000 ∧
      ∀ᶠ x in 𝓝 nominal, ∀ hx : AlgebraicIndependent ℚ x, ∀ hn : Nearby x,
        @CarryImprovement.Separated (ofTuple x hx hn) Δ := by
  have hs : ∀ᶠ Δ : ℝ in 𝓝[>] 0, Δ < 1/1000000 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/1000000)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ Δ : ℝ in 𝓝[>] 0, 0 < Δ := self_mem_nhdsWithin
  obtain ⟨Δ,hΔ,hlt,hu⟩ := (hp.and (hs.and stable_all)).exists
  refine ⟨Δ,hΔ,by linarith,?_⟩
  filter_upwards [hu] with x h hx hn
  let des := ofTuple x hx hn
  have he : des.params = x := by
    funext e
    fin_cases e <;> rfl
  change CarryImprovement.Separated Δ
  unfold CarryImprovement.Separated
  rw [DigitsReal.N₀_param,DigitsReal.digit_param,he]
  intro i j W hW hdist
  by_cases hij : i = j
  · subst j
    exact fun e => sub_self _
  · exfalso
    refine h i j hij W ?_ (probe_zero hx hW)
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 12*Δ)).mpr
    intro e
    rw [Real.norm_eq_abs]
    exact hdist e

#print axioms uniform_delta
end Closing.Design
