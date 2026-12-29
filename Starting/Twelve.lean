module

public import Starting.Oval
public import Starting.DigitsReal

@[expose] public section
/-! The normalized real fibers of the initial twelve equations. The ambient
Jacobian and the later coefficient perturbations are separate questions. -/
open Filter Topology Asymptotics
open scoped ContDiff
noncomputable section
namespace Starting.Oval
open Quadrics DigitsReal

abbrev Label := Fin 3 × Fin 4
def kind : Fin 3 → Kind := ![.left,.middle,.right]

theorem center (e : Fin 4) : Center (centered e) := by
  fin_cases e <;> norm_num [Center, centered, digit]

theorem centers (C : ℝ) (hc : Center C) : ∃ e : Fin 4, centered e = C := by
  rcases hc with h|h|h|h
  · exact ⟨0, by norm_num [centered, digit, h]⟩
  · exact ⟨1, by norm_num [centered, digit, h]⟩
  · exact ⟨2, by norm_num [centered, digit, h]⟩
  · exact ⟨3, by norm_num [centered, digit, h]⟩

theorem labels (i : Fin 3) :
    (X₀ (kind i) : ℝ) = digit i.castSucc ∧ (Y₀ (kind i) : ℝ) = digit i.succ ∧
    (q (kind i) : ℝ) = width i.castSucc ∧ (p (kind i) : ℝ) = width i.succ := by
  fin_cases i <;> norm_num [X₀,Y₀,kind,digit,width,typeX,typeY,q,p, Fin.succ]

def point (τ ρ u v : ℝ) (i : Label) (y : Plane) :=
  planeLift (kind i.1) (centered i.2) τ ρ u v y.1 y.2

def component (τ : ℝ) (i : Label) := fiber (kind i.1) (centered i.2) τ

theorem component_iff {ρ τ c N : ℝ} (l : Lift ℝ) (hu : l.u^2 + l.v^2 = 1)
    (hτ : 0 < τ) (ht : τ ≤ 1/1073741824) (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N) :
    Twelve ρ τ c N l ↔ ∃ i : Label, ∃ y ∈ component τ i, l = point τ ρ l.u l.v i y := by
  rw [plane_classification l ρ τ c N hu hτ.le (by linarith) hρ hr hs hs' hN]
  constructor
  · rintro ⟨d,C,t,H,hc,hz,he⟩
    obtain ⟨e,rfl⟩ := centers C hc
    have hi : ∃ i : Fin 3, kind i = d := by
      cases d
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨i,rfl⟩ := hi
    exact ⟨(i,e),(t,H),hz,he⟩
  · rintro ⟨i,y,hy,he⟩
    exact ⟨kind i.1,centered i.2,y.1,y.2,center i.2,hy,he⟩

private theorem read_C (τ ρ u v : ℝ) (i : Label) (y : Plane) :
    (point τ ρ u v i y).C = centered i.2 := by
  simp [point,planeLift,lift,Lift.C]

private theorem read_tH (τ ρ u v : ℝ) (i : Label) (y : Plane) :
    let l := point τ ρ u v i y
    let t := M₁ l.a l.b / q (kind i.1) - centered i.2
    (t, M₂ l.a l.b - p (kind i.1)*(centered i.2+t)) = y := by
  obtain ⟨ht,hH⟩ := read_plane (kind i.1) (centered i.2) y.1 y.2
  dsimp only [point,planeLift,lift]
  rw [ht,hH]

theorem disjoint_lifts (τ ρ u v : ℝ) {i j : Label} {y z : Plane}
    (he : point τ ρ u v i y = point τ ρ u v j z) : i = j ∧ y = z := by
  have hC := congrArg Lift.C he
  rw [read_C, read_C] at hC
  have hx : (typeX (kind i.1) : ℝ) = typeX (kind j.1) := congrArg Lift.x he
  have hy : (typeY (kind i.1) : ℝ) = typeY (kind j.1) := congrArg Lift.y he
  have hij : i = j := by
    apply Prod.ext
    · generalize i.1 = s, j.1 = t at hx hy ⊢
      revert hx hy
      fin_cases s <;> fin_cases t <;> norm_num [typeX,typeY,kind]
    · generalize i.2 = s, j.2 = t at hC ⊢
      revert hC
      fin_cases s <;> fin_cases t <;> norm_num [centered,digit]
  subst j
  have h := read_tH τ ρ u v i y
  rw [he] at h
  exact ⟨rfl,h.symm.trans (read_tH τ ρ u v i z)⟩

/-- The four observations on a lifted component, with E = cₑ + t. -/
theorem observations (τ ρ u v : ℝ) (i : Label) (y : Plane) :
    let l := point τ ρ u v i y
    let E := digit i.2 + y.1
    l.x/8 + l.y/2 = digit i.1.castSucc ∧
    (1+3*l.x+7*l.y)/8 = digit i.1.succ ∧
    M₁ l.a l.b + 13/32 * width i.1.castSucc = width i.1.castSucc * E ∧
    M₂ l.a l.b + 13/32 * width i.1.succ = width i.1.succ * E + y.2 := by
  obtain ⟨hx,hy,hq,hp⟩ := labels i.1
  refine ⟨hx,hy,?_⟩
  rw [← hq, ← hp]
  have he := (second_labels (kind i.1) (centered i.2) y.1 y.2
    (point τ ρ u v i y).a (point τ ρ u v i y).b).mp ⟨rfl,rfl⟩
  rw [show 13/32 + centered i.2 + y.1 = digit i.2 + y.1 by unfold centered; ring] at he
  exact he

structure Properties (Δ τ : ℝ) (i : Label) : Prop where
  circle : Nonempty (Circle ≃ₜ component τ i)
  smooth : ContDiff ℝ ∞ (curve (kind i.1) (centered i.2) τ)
  regular : ∀ y ∈ component τ i, fderiv ℝ (curve (kind i.1) (centered i.2) τ) y ≠ 0
  near : ∀ y ∈ component τ i, |y.1| + |y.2| < Δ
  sign : ∀ y ∈ component τ i, y = 0 ∨ 0 < centered i.2 * y.2
  only_zero : ∀ t, (t,0) ∈ component τ i ↔ t = 0
  bound : ∀ y ∈ component τ i, |y.1|^4 ≤ 4 * |y.2|
  contact : 0 < Contact.gamma (kind i.1) ∧
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ y : Plane in 𝓝 (0,0), y ∈ component τ i ↔ h y.1 = y.2) ∧
      (fun t => h t - Contact.gamma (kind i.1) * (kappa i.2 / τ) * t^4) =O[𝓝 0] (fun t => t^5)

theorem twelve_ovals {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ)
    (ht : τ ≤ 1/1073741824) (ht' : τ ≤ Δ^2/8388608) (i : Label) :
    Properties Δ τ i := by
  let d := kind i.1
  let C := centered i.2
  have hc : Center C := center i.2
  have hs (y : Plane) (hy : y ∈ fiber d C τ) : |y.1| + |y.2| < Δ := by
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := shrink_to_digit d (t := y.1) (H := y.2) hc hτ hΔ ht' hy
    have hu : |y.1| ≤ Δ/4 := abs_le.mpr ⟨by linarith,h2⟩
    have hv : |y.2| ≤ Δ/4 := abs_le.mpr ⟨by linarith,h4⟩
    linarith
  have hh (y : Plane) (hy : y ∈ fiber d C τ) : y = 0 ∨ 0 < C*y.2 := by
    exact (plane_sign d (t := y.1) (H := y.2) hc hτ ht hy).imp_left
      (fun h => Prod.ext h.1 h.2)
  refine ⟨circle d hc hτ hs hh, smooth_curve d C τ,
    fun y hy => regular d hc hτ y hy (hh y hy), hs, hh, unique_contact d C τ, ?_,
    Contact.quartic_contact d hc hτ⟩
  intro y hy
  rw [Even.pow_abs (by decide : Even 4)]
  exact quartic_bound d (t := y.1) (H := y.2) hc hτ ht hy ⟨neg_abs_le _,le_abs_self _⟩

theorem common_parameter {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i : Label, Properties Δ τ i := by
  have h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1/1073741824 := gt_mem_nhds (by norm_num)
  have h₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < Δ^2/8388608 := gt_mem_nhds (by positivity)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with τ ht ht' hτ
  exact twelve_ovals hΔ hτ ht.le ht'.le

#print axioms common_parameter
#print axioms component_iff
#print axioms disjoint_lifts
#print axioms observations
end Starting.Oval
