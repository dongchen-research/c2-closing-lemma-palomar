module

public import Starting.Geometry
public import Starting.QuadricsRank

@[expose] public section
/-! One tuple for both the bounds and rank. The third recovery row
includes the clock form. The last equation is written before the row
operations used to estimate the real zeros. -/
open Filter Topology
noncomputable section
namespace Starting.Homogeneous
open Concrete Quadrics Infinity

abbrev Out := Rank.B × Rank.T

local notation "u" => z 0
local notation "v" => z 1
local notation "x" => coord 0
local notation "y" => coord 1
local notation "X" => coord 2
local notation "Y" => coord 3
local notation "a" => coord 4
local notation "b" => coord 5
local notation "R" => coord 6
local notation "Z₀" => coord 7
local notation "C'" => coord 8
local notation "D'" => coord 9
local notation "a'" => coord 10
local notation "b'" => coord 11
local notation "P'" => coord 12



def first (L : ℝ) (s : Concrete.V) : Rank.B :=
  (((x*x-h*x).eval s, (y*y-h*y).eval s, G.eval s + L * clock s),
   ((h*C' - (u*X + (1/2:ℝ) • xi)).eval s, (h*D' - (u*Y - (1/2:ℝ) • xi)).eval s, (h*a' - u*a).eval s),
   ((h*b' - u*b).eval s, (X*X + x*C' - (1/4:ℝ) • xi - (h*Y - (1/2:ℝ) • (u*x))).eval s, (Y*Y - x*D' - (1/4:ℝ) • xi - ((-6669/1048576:ℝ) • (h*h) +
    (165/4096:ℝ) • (h*X + (1/2:ℝ) • (u*x)) +
    (155/512:ℝ) • (h*Y - (1/2:ℝ) • (u*x)))).eval s))

def system (ρ τ c N L : ℝ) (s : Concrete.V) : Out :=
  (first L s, (L₁ ρ (tab₁ τ)).eval s, (K₁ ρ (tab₁ τ)).eval s,
   ρ * ((L₂ ρ τ (tab₂ τ)).eval s + N * (x*y).eval s + Concrete.J.eval s) +
   c * (K₂ ρ τ (tab₁ τ) (tab₂ τ)).eval s)

theorem first_zero (L : ℝ) (s : Concrete.V) :
    first L s = 0 ↔ G.eval s + L * clock s = 0 ∧ eight s := by
  simp only [first, Prod.mk_eq_zero, eight]
  tauto

theorem equivalent (ρ τ N t d e L : ℝ) (hρ : 0 < ρ) (s : Concrete.V) :
    system ρ τ (ρ*t⁻¹) N L s = 0 ↔ modified ρ τ N t d e L s := by
  simp only [system, Prod.mk_eq_zero,first_zero,modified]
  apply and_congr_right
  rintro ⟨_,h₈⟩
  obtain ⟨h₁,h₂,_,_,_,_,h₇,h₉⟩ := h₈
  have hb : B.eval s = 0 := by rw [B,Form.add,h₁,h₂,add_zero]
  have hd : D.eval s = 0 := by rw [D,Form.add,h₇,h₉,add_zero]
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro hk
  simp only [row,Q,A,Form.add,Form.smul,hb,hd,hl,hk,mul_zero,add_zero,zero_add]
  rw [mul_assoc ρ, ← mul_add, mul_eq_zero, or_iff_right hρ.ne']

def reorder : Concrete.U →ₗ[ℝ] Rank.U where
  toFun w := Rank.encode (entries 0 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reorder_onto : Function.Surjective reorder := by
  intro w
  refine ⟨Geometry.pack (Rank.decode 0 0 w), ?_⟩
  rfl

set_option maxHeartbeats 800000 in
theorem chart (ρ τ c N L : ℝ) (q : Z) (hq : ‖q‖ = 1) :
    (fun w : Concrete.U => system ρ τ c N L (1,q,w)) =
      Rank.rows ρ τ c N (q 0) (q 1) ∘ reorder := by
  funext w
  have hc : clock (1,q,w) = 0 := by simp [clock,hq]
  have he : Rank.decode (q 0) (q 1) (reorder w) = entries q w := rfl
  simp only [Function.comp_apply,Rank.rows,he,Rank.bottom,system,L₁_chart,L₂_chart,
    K₁_chart,K₂_chart,J_chart]
  congr 1
  · simp [first,hc,Rank.top,G,xi,h,z,coord,entries,Xi,interp]
    ring_nf
    simp
  · simp [coord,entries,mul_assoc]

theorem rank (ρ τ c N L : ℝ) (q : Z) (w : Concrete.U) (hq : ‖q‖ = 1)
    (hτ : 0 < τ) (ht : τ ≤ 1/1073741824) (hρ : 0 < ρ)
    (hr : ρ ≤ 1/128) (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N)
    (hz : system ρ τ c N L (1,q,w) = 0) :
    Function.Surjective (fderiv ℝ (fun W : Concrete.U => system ρ τ c N L (1,q,W)) w) := by
  have hu : q 0 ^2 + q 1 ^2 = 1 := by
    simpa [Fin.sum_univ_two,hq] using (EuclideanSpace.real_norm_sq_eq q).symm
  have hzero : Rank.rows ρ τ c N (q 0) (q 1) (reorder w) = 0 :=
    (congrFun (chart ρ τ c N L q hq) w).symm.trans hz
  have hsur := Rank.rank ρ τ c N (q 0) (q 1) (reorder w) hu hτ ht hρ hr hs hs' hN hzero
  let R₁ := LinearMap.toContinuousLinearMap reorder
  rw [chart ρ τ c N L q hq]
  change Function.Surjective (fderiv ℝ (Rank.rows ρ τ c N (q 0) (q 1) ∘ R₁) w)
  rw [fderiv_comp w (Rank.smooth_rows _ _ _ _ _ _ _) (R₁.differentiable w),R₁.fderiv]
  exact hsur.comp reorder_onto

theorem scale (ρ τ c N L r : ℝ) (s : Concrete.V) :
    system ρ τ c N L (r • s) = r^2 • system ρ τ c N L s := by
  simp only [system,first,Form.scale,homogeneous_clock r s,Prod.smul_mk,smul_eq_mul,
    Prod.mk.injEq]
  constructor <;> simp <;> ring_nf

#print axioms equivalent
#print axioms rank
end Starting.Homogeneous
