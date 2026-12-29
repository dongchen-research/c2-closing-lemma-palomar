module

public import ClosingVerification.BaseBox

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Four disjoint inverse branches and strict trapping on the base. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold
open Local Speed
variable {r : Rates} {f : ℝ → ℝ} {H : Base ≃ₘ[ℝ] Base}
def band : Fin 4 → Set ℝ := ![Ioo (1/2) (3/2), Ioo (3/2) 3, Ioo 5 10, Ioo 13 15]

theorem bands (i j : Fin 4) (h : i ≠ j) : Disjoint (band i) (band j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (norm_num [band] at hx hy; linarith)

theorem band_sub (h : Small r) (i : Fin 4) : zone r.b r.σ i ⊆ band i := by
  intro x hx
  fin_cases i <;> norm_num [zone,band] at hx ⊢ <;> constructor <;> linarith [h.b,h.σ]

theorem band_strip (i : Fin 4) : band i ⊆ strip (target i) := by
  intro x hx
  fin_cases i <;> norm_num [band,target,strip,P,Q] at hx ⊢ <;> constructor <;> linarith

def core (r : Rates) (i : Fin 4) := tube (zone r.b r.σ i)

def collar (h : Small r) (H : Base ≃ₘ[ℝ] Base) (i : Fin 4) : Collar where
  U := H '' {p | p 0 ∈ band i}
  K := H '' core r i
  opened := by
    apply H.toHomeomorph.isOpenMap
    have ho : IsOpen (band i) := by fin_cases i <;> exact isOpen_Ioo
    exact ho.preimage (show Continuous (fun p : Base => p 0) by fun_prop)
  compact := (tube_comp (by fin_cases i <;> exact isCompact_Icc)).image H.continuous
  inside := image_mono fun _ a => band_sub h i a.1

theorem disjoint (h : Small r) (H : Base ≃ₘ[ℝ] Base) (i j : Fin 4) (e : i ≠ j) :
    Disjoint (collar h H i).U (collar h H j).U := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain rfl := H.injective he
  exact Set.disjoint_left.mp (bands i j e) hx hy

theorem strip_sub (j : Bool) : box.strip j ⊆ box.D := by
  rintro p ⟨hx,hp⟩
  refine ⟨?_,hp⟩
  cases j <;> norm_num [strip,P,Q,full] at hx ⊢ <;> constructor <;> linarith

def Realizes (r : Rates) (f : ℝ → ℝ) (H : Base ≃ₘ[ℝ] Base) :=
  ∀ p ∈ box.D, H p = pack3 (mapping r f (unpack3 p))

theorem conditions (h : Small r) (hf : Schedule r.b r.σ f) (he : Realizes r f H) :
    Escape.BaseConditions box H (collar h H) := by
  constructor
  · intro p hp
    obtain ⟨a,b⟩ := small_disk h (p 0) hp.2.1 hp.2.2
    rw [he p hp]
    exact tube_open (full_trap hf hp.1 a) (height_bound _ a) (lt_of_le_of_lt b (by norm_num))
  · intro p hp
    obtain ⟨a,b⟩ := small_disk h (p 0) hp.2.1 hp.2.2
    rw [he p ⟨gaps_full hp.1,hp.2⟩]
    exact tube_open (gaps_trap hf hp.1 a) (height_bound _ a) (lt_of_le_of_lt b (by norm_num))
  · intro q j p hp hy
    have hz : fold f (p 0) ∈ strip q := by
      have ha := (small_disk h (p 0) hp.2.1 hp.2.2).1
      have hb : (H p) 0 ∈ strip q := hy.1
      rw [he _ (strip_sub j hp)] at hb
      change out (f (p 0)) (v r (p 0) (p 1) (p 2)) ∈ strip q at hb
      unfold fold
      cases j
      · have hl : f (p 0) ≤ -3/4 := by linarith [hf.mono.monotone (show p 0 ≤ 3 from hp.1.2),hf.three]
        rwa [(upper hl ha).1,← abs_of_neg (by linarith : f (p 0) < 0)] at hb
      · have hl : 3/4 ≤ f (p 0) := by linarith [hf.mono.monotone (show 4 ≤ p 0 from hp.1.1),hf.four]
        rw [abs_of_pos (by linarith : 0 < f (p 0))]
        rwa [(lower hl ha).1] at hb
    cases j <;> cases q
    · exact ⟨1,⟨p,⟨hf.PP _ hp.1 hz,hp.2⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨0,⟨p,⟨hf.PQ _ hp.1 hz,hp.2⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨2,⟨p,⟨hf.QP _ hp.1 hz,hp.2⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨3,⟨p,⟨hf.QQ _ hp.1 hz,hp.2⟩,rfl⟩,rfl,rfl⟩

#print axioms conditions
end Closing.Fold
