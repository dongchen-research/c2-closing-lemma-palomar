module

public import ClosingVerification.FiveGraphs

@[expose] public section
/-! The five growth conditions for one saddle, in the original coordinates.
The two inclusions needed by the chart and the parametrization of the
strong unstable set follow from the order of the growth rates. -/
noncomputable section
namespace Closing.Saddle

section Growth
variable {S U A B : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    {s t : ℝ} {f : S × U → S × U} {x : S × U}

def OrbitGrowth (s : ℝ) (f : S × U → S × U) (x : S × U) : Prop :=
  Growth s (fun n => f^[n] x)

theorem OrbitGrowth.mono (h : OrbitGrowth s f x) (hs : 0 < s) (hst : s ≤ t) :
    OrbitGrowth t f x := by
  obtain ⟨c,hc⟩ := h
  have h₀ := hc 0
  rw [pow_zero,one_mul] at h₀
  have hn : 0 ≤ c := (norm_nonneg _).trans h₀
  exact ⟨c,fun n => (hc n).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hst n) hn)⟩

theorem orbitGrowth_step (hs : 0 < s) (f : S × U → S × U) (x : S × U) :
    OrbitGrowth s f (f x) ↔ OrbitGrowth s f x := by
  exact growth_succ hs (fun n => f^[n] x)

theorem orbitGrowth_inverse (hs : 0 < s) (f : S × U ≃ S × U) (x : S × U) :
    OrbitGrowth s f.symm (f x) ↔ OrbitGrowth s f.symm x := by
  have h := orbitGrowth_step hs f.symm (f x)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- A regrouping of the coordinates needs only to preserve the norm
and intertwine the two maps to transport a single growth criterion. -/
theorem orbitGrowth_transport (p : S × U → A × B) (hp : ∀ x, ‖p x‖ = ‖x‖)
    {g : A × B → A × B} (h : Function.Semiconj p f g) (x : S × U) :
    OrbitGrowth s g (p x) ↔ OrbitGrowth s f x := by
  have hn (n : ℕ) : ‖g^[n] (p x)‖ = ‖f^[n] x‖ := by
    rw [← h.iterate_right n x, hp]
  simp only [OrbitGrowth,Growth,hn]

end Growth

namespace GraphGrowth

section Blocks
open scoped NNReal
variable {E F S U : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]

def HasSheet (p : E × F → S × U) (s : ℝ) (g : E × F → E × F) : Prop :=
  ∃ a : Sheet S U, ∀ x, (p x).2 = a.fn (p x).1 ↔ OrbitGrowth s g x

/-- Apply the two-block theorem in any of the five groupings. The
last inequality reserves a common Lipschitz bound for straightening. -/
theorem HasSheet.of_block [CompleteSpace S] [CompleteSpace U]
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
    {s : ℝ} {a b ε : ℝ≥0} {G : E × F → E × F} {p : E × F → S × U}
    (hp : ∀ x, ‖p x‖ = ‖x‖) (hm : Function.Semiconj p G (step A B f g))
    (hs : 0 < s) (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b)
    (h₁ : (a:ℝ) + ε < s) (h₂ : (b:ℝ) * (max s (s^2) + ε) < 1)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (dg₀ : fderiv ℝ g 0 = 0)
    (df : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (dg : ∀ x, ‖fderiv ℝ g x‖ ≤ ε)
    (ddf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (ddg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε)
    (hl : (b:ℝ)*ε/(1-b*s) ≤ 1/2) : HasSheet p s G := by
  obtain ⟨φ,hc,h₀,_,_,hφ,hx,_⟩ :=
    block_graph hs ha hb h₁ h₂ hf hg f₀ g₀ dg₀ df dg ddf ddg
  exact ⟨⟨φ,hc,h₀,fun x y => (hφ x y).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)⟩,
    fun x => (hx (p x)).trans (orbitGrowth_transport p hp hm x)⟩

end Blocks

/-- Only three comparisons of weights are used to nest the five graphs. -/
structure Weights where
  st : ℝ
  un : ℝ
  noL : ℝ
  noZ : ℝ
  fast : ℝ
  posSt : 0 < st
  posFast : 0 < fast
  st_noZ : st ≤ noZ
  fast_un : fast ≤ un
  un_noL : un ≤ noL

theorem Weights.posUn (w : Weights) : 0 < w.un := w.posFast.trans_le w.fast_un

variable {Y L T Z : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- These are separate single-graph conclusions. In particular the
last one specifies all three complementary coordinates of a point on
the fast graph. No containment in another graph is assumed. -/
structure Data (w : Weights) (f : Space Y L T Z ≃ Space Y L T Z) where
  st : Sheet (Y × L) (T × Z)
  un : Sheet (T × Z) (Y × L)
  noL : Sheet (Y × T × Z) L
  noZ : Sheet ((Y × L) × T) Z
  fast : Sheet Z ((Y × L) × T)
  st_iff : ∀ x, x.2 = st.fn x.1 ↔ OrbitGrowth w.st f x
  un_iff : ∀ x, x.1 = un.fn x.2 ↔ OrbitGrowth w.un f.symm x
  noL_iff : ∀ x, x.1.2 = noL.fn (x.1.1,x.2) ↔ OrbitGrowth w.noL f.symm x
  noZ_iff : ∀ x, x.2.2 = noZ.fn (x.1,x.2.1) ↔ OrbitGrowth w.noZ f x
  fast_iff : ∀ x, (x.1,x.2.1) = fast.fn x.2.2 ↔ OrbitGrowth w.fast f.symm x

variable {w : Weights} {f e : Space Y L T Z ≃ Space Y L T Z}

/-- Package the five independent applications of the growth theorem.
Each coordinate map is just a permutation and regrouping of blocks. -/
theorem data_of_sheets
    (st : HasSheet id w.st f)
    (un : HasSheet (fun x => (x.2,x.1)) w.un f.symm)
    (noL : HasSheet (fun x => ((x.1.1,x.2),x.1.2)) w.noL f.symm)
    (noZ : HasSheet (fun x => ((x.1,x.2.1),x.2.2)) w.noZ f)
    (fast : HasSheet (fun x => (x.2.2,x.1,x.2.1)) w.fast f.symm) :
    Nonempty (Data w f) := by
  obtain ⟨a,ha⟩ := st
  obtain ⟨b,hb⟩ := un
  obtain ⟨c,hc⟩ := noL
  obtain ⟨d,hd⟩ := noZ
  obtain ⟨e,he⟩ := fast
  exact ⟨⟨a,b,c,d,e,ha,hb,hc,hd,he⟩⟩

namespace Data
variable (d : Data w f)

theorem stSub (s : Y × L) : (d.st.fn s).2 = d.noZ.fn (s,(d.st.fn s).1) :=
  (d.noZ_iff (s,d.st.fn s)).mpr
    (((d.st_iff (s,d.st.fn s)).mp rfl).mono w.posSt w.st_noZ)

theorem unSub (u : T × Z) : (d.un.fn u).2 = d.noL.fn ((d.un.fn u).1,u) :=
  (d.noL_iff (d.un.fn u,u)).mpr
    (((d.un_iff (d.un.fn u,u)).mp rfl).mono w.posUn w.un_noL)

theorem fastSub (z : Z) : (d.fast.fn z).1 = d.un.fn ((d.fast.fn z).2,z) := by
  let x : Space Y L T Z := ((d.fast.fn z).1,(d.fast.fn z).2,z)
  exact (d.un_iff x).mpr (((d.fast_iff x).mp rfl).mono w.posFast w.fast_un)

def five : Five Y L T Z where
  st := d.st
  un := d.un
  noL := d.noL
  noZ := d.noZ
  fast := ⟨fun z => (d.fast.fn z).2,d.fast.smooth.snd,congrArg Prod.snd d.fast.zero,
    fun x y => (le_max_right _ _).trans (d.fast.small x y)⟩
  stSub := d.stSub
  unSub := d.unSub

theorem ray_eq (z : Z) : d.five.ray z = ((d.fast.fn z).1,(d.fast.fn z).2,z) :=
  Prod.ext (d.fastSub z).symm rfl

theorem ray_iff (x : Space Y L T Z) :
    (∃ z, x = d.five.ray z) ↔ OrbitGrowth w.fast f.symm x := by
  rw [← d.fast_iff]
  constructor
  · rintro ⟨z,rfl⟩
    rw [d.ray_eq]
  · intro hx
    refine ⟨x.2.2,?_⟩
    rw [d.ray_eq,← hx]

end Data

/-- The new coordinates detect each of the five growth classes. -/
def Aligned (w : Weights) (f e : Space Y L T Z ≃ Space Y L T Z) : Prop :=
  ∀ x, ((e x).1 = 0 ↔ OrbitGrowth w.un f.symm x) ∧
    ((e x).2 = 0 ↔ OrbitGrowth w.st f x) ∧
    ((e x).1.2 = 0 ↔ OrbitGrowth w.noL f.symm x) ∧
    ((e x).2.2 = 0 ↔ OrbitGrowth w.noZ f x) ∧
    ((e x).1 = 0 ∧ (e x).2.1 = 0 ↔ OrbitGrowth w.fast f.symm x)

def conjugate (f e : Space Y L T Z ≃ Space Y L T Z) : Space Y L T Z ≃ Space Y L T Z :=
  (e.symm.trans f).trans e

def Invariant (g : Space Y L T Z → Space Y L T Z) : Prop :=
  ∀ x, ((g x).1 = 0 ↔ x.1 = 0) ∧ ((g x).2 = 0 ↔ x.2 = 0) ∧
    ((g x).1.2 = 0 ↔ x.1.2 = 0) ∧ ((g x).2.2 = 0 ↔ x.2.2 = 0) ∧
    ((g x).1 = 0 ∧ (g x).2.1 = 0 ↔ x.1 = 0 ∧ x.2.1 = 0)

omit [NormedSpace ℝ Y] [NormedSpace ℝ L] [NormedSpace ℝ T] [NormedSpace ℝ Z] in
theorem Aligned.invariant (h : Aligned w f e) : Invariant (conjugate f e) := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have he : conjugate f e (e x) = e (f x) := by
    change e (f (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  rw [he]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h x
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := h (f x)
  exact ⟨k₁.trans ((orbitGrowth_inverse w.posUn f x).trans h₁.symm),
    k₂.trans ((orbitGrowth_step w.posSt f x).trans h₂.symm),
    k₃.trans ((orbitGrowth_inverse (w.posUn.trans_le w.un_noL) f x).trans h₃.symm),
    k₄.trans ((orbitGrowth_step (w.posSt.trans_le w.st_noZ) f x).trans h₄.symm),
    k₅.trans ((orbitGrowth_inverse w.posFast f x).trans h₅.symm)⟩

omit [NormedSpace ℝ Y] [NormedSpace ℝ L] [NormedSpace ℝ T] [NormedSpace ℝ Z] in
theorem Invariant.symm (h : Invariant f) : Invariant f.symm := by
  intro x
  have hh := h (f.symm x)
  rw [f.apply_symm_apply] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  exact ⟨h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm⟩

omit [NormedSpace ℝ Y] [NormedSpace ℝ L] [NormedSpace ℝ T] [NormedSpace ℝ Z] in
theorem Invariant.zero {g : Space Y L T Z → Space Y L T Z} (h : Invariant g) : g 0 = 0 :=
  Prod.ext ((h 0).1.mpr rfl) ((h 0).2.1.mpr rfl)

variable [CompleteSpace Y] [CompleteSpace L] [CompleteSpace T] [CompleteSpace Z]

theorem Data.straighten (d : Data w f) :
    ∃ e : Space Y L T Z ≃ Space Y L T Z, ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      e 0 = 0 ∧ Aligned w f e ∧ Invariant (conjugate f e) := by
  obtain ⟨e,hc,hi,h₀,he⟩ := d.five.straighten
  have h : Aligned w f e := by
    intro x
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he x
    exact ⟨h₁.trans (d.un_iff x),h₂.trans (d.st_iff x),h₃.trans (d.noL_iff x),
      h₄.trans (d.noZ_iff x),h₅.trans (d.ray_iff x)⟩
  exact ⟨e,hc,hi,h₀,h,h.invariant⟩

theorem Data.conjugacy (d : Data w f) (hc : ContDiff ℝ 2 f) (hi : ContDiff ℝ 2 f.symm) :
    ∃ e g : Space Y L T Z ≃ Space Y L T Z, ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      e 0 = 0 ∧ Aligned w f e ∧ Function.Semiconj e f g ∧
      ContDiff ℝ 2 g ∧ ContDiff ℝ 2 g.symm ∧ Invariant g := by
  obtain ⟨e,he,hj,h₀,ha,hg⟩ := d.straighten
  refine ⟨e,conjugate f e,he,hj,h₀,ha,?_,he.comp (hc.comp hj),he.comp (hi.comp hj),hg⟩
  intro x
  change e (f x) = e (f (e.symm (e x)))
  rw [e.symm_apply_apply]

#print axioms HasSheet.of_block
#print axioms data_of_sheets
#print axioms Data.straighten
#print axioms Data.conjugacy
end GraphGrowth
end Closing.Saddle
