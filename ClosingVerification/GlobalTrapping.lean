module

public import ClosingVerification.BaseParameters
public import ClosingVerification.FiberMark

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The global trapping construction on S³ × S²⁵. For fixed rates the
whole rectangle uses the same base, collars, radii and tolerances. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set
namespace Closing.Fold
open Local Global Filtration
variable {Δ b s σ l R δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}

structure Family (d : Switch.Data Δ) (b R s σ l δ : ℝ) (K : Set Concrete.V) where
  scale : Scale b R s K
  radius : 1 ≤ R
  r : Rates
  expansion : r.a = b/s^4
  rate : r.b = b
  transverse : r.σ = σ
  contraction : r.lam = l
  small : Small r
  fast : Escape.Fast r
  H : Base ≃ₘ[ℝ] Base
  C : Fin 4 → Collar
  base : Built r H C
  member : ∀ p : Rect s, Escape.FilterData box (model d r scale p) H C R d.e K δ

theorem global_trapping (d : Switch.Data Δ) (hb : 0 < b) (hsmall : b < 1/100) :
    ∀ᶠ R : ℝ in atTop, ∃ K : Set Concrete.V, IsCompact K ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ l ∈ Ioo 0 σ, Nonempty (Family d b R s σ l δ K) := by
  obtain ⟨L,hL⟩ := clock
  obtain ⟨m,hm⟩ := Escape.read_bound box
  obtain ⟨R₀,h₀,buildFilter⟩ := Escape.filtered d.geom box L
  filter_upwards [eventually_ge_atTop R₀] with R hR
  obtain ⟨K,hK,hs⟩ := small_scales hb R
  refine ⟨K,hK,fun δ hδ => ?_⟩
  filter_upwards [hs] with s a
  filter_upwards [small_rates d m R hδ] with σ hσ
  intro l hl
  obtain ⟨r,ha,hb',he,hl',hr,hf,ht⟩ := choose_rates hb hsmall a hδ (hσ l hl)
  obtain ⟨H,C,A⟩ := base_exists hr
  refine ⟨⟨a,h₀.trans hR,r,ha,hb',he,hl',hr,hf,H,C,A,fun p => ?_⟩⟩
  have hi : s^4 ∈ Icc (0:ℝ) (1/2) := ⟨by positivity,by linarith [a.shift]⟩
  exact Classical.choice (buildFilter R hR (model d r a p) rfl hi hf H C A.support
    A.traps (Built.inverse (s := model d r a p) A) A.separated (hL _ hr _ _ A 2)
    m δ K hm (ht p) a.switch)

namespace Family
variable (a : Family d b R s σ l δ K) (p : Rect s)

theorem smooth : Smooth (a.member p).stage.map := (a.member p).stage.smooth

theorem periods (tol : Tolerance (equations d) K δ) :
    ∀ᶠ g : Global.Diff in 𝓝 (a.member p).stage.map, ∀ x ∈ (a.member p).regions.O,
      ∀ N, 0 < N → Function.IsPeriodicPt (g : Global.M → Global.M) N x →
        ∃ vs, elapsed vs = N ∧ OrbitList (g : Global.M → Global.M) (a.member p).regions x vs :=
  (a.member p).periods tol

theorem collar_of_row (i : Fin 4) (x : Model)
    (hp : basePos (target i) ((model d a.r a.scale p).step i x) ∈ core a.r i) :
    basePos (source i) x ∈ (a.C i).K := by
  let u := model d a.r a.scale p
  rw [a.base.dom]
  refine ⟨basePos (target i) (u.step i x),hp,?_⟩
  rw [(a.base.equations i _ hp).self_of_nhds]
  change pack3 (rows u.rates _ _ _ i) = _
  rw [← coords u i (basePos (target i) (u.step i x)),physical,basePos,base_inverse]
  exact u.compatibility i x

theorem arrow (i : Fin 4) (x : Model) (hx : Escape.Bounded box R (source i) x)
    (hp : basePos (target i) ((model d a.r a.scale p).step i x) ∈ core a.r i) :
    (a.member p).stage.arrow (chart (source i) x)
      (chart (target i) ((model d a.r a.scale p).step i x)) :=
  (a.member p).arrow i x hx (a.collar_of_row p i x hp)

end Family
#print axioms global_trapping
#print axioms Family.periods
#print axioms Family.arrow
end Closing.Fold
