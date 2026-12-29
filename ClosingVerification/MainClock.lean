module

public import ClosingVerification.MainStrip
public import ClosingVerification.NominalRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The nominal parameter selection and full recurrent orbit are supplied
by the construction. The only remaining premise of the main implication
concerns nearby maps on the marked trapping family. -/
noncomputable section
open Filter Topology Set
namespace Closing.Fold
open Local Global Filtration Nominal Nominal.Rows
set_option maxHeartbeats 1400000

variable {Δ b R s σ l δ t A : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

def Nearby (t A : ℝ) : Prop :=
  ∀ p : Rect s, ∃ C : Mixed.Frame (Mixed.nominal a p),
    ∀ c : Mixed.Verified a p C, ClockBounds a p t A c

theorem estimates_of_nearby (u : Plan a) (h : Nearby a t A) :
    Nonempty (StripEstimates a t A) := by
  refine ⟨⟨u.scalar,fun _ _ => True,fun p _ => ⟨u.initial p,trivial⟩,u.cont,
    fun _ _ hp => ⟨u.localStep hp,trivial⟩,?_⟩⟩
  intro p hp
  exact ⟨⟨u.system (p := p) (fun n => (hp n).1)⟩,h p⟩

def NearbyInputs (d : Switch.Data Δ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧
    ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
    ∀ δ : ℝ, Tolerance (equations d) K δ →
    ∀ᶠ A in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ a : Family d b R s σ l δ K, Nearby a t A

theorem strip_of_nearby (h : NearbyInputs d) : StripInputs d := by
  intro t ht
  obtain ⟨b,hb,hb',hr⟩ := h t ht
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hr] with R hR K hK δ hδ
  filter_upwards [hR K hK δ hδ] with A hA
  filter_upwards [hA,plans (K := K) (R := R) (δ := δ) d (canonicalArcs d) hb] with s hs hp
  filter_upwards [hs,hp] with σ hσ hp'
  obtain ⟨l,hl,ha⟩ := hσ
  refine ⟨l,hl,fun a => ?_⟩
  obtain ⟨u⟩ := hp' l hl a
  exact estimates_of_nearby a u (ha a)

end Closing.Fold
