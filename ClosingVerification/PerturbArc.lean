module

public import ClosingVerification.NominalRound

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A smooth desingularization of the perturbed regular arc.
s is the fourth root of the scalar quotient. The correction to the
nominal point has size s^9. Its U block is taken in a fixed complement
to the contact tangent, chosen separately in each clock chart. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

abbrev Param := Clock × Switch.Params
abbrev Input := Param × ℝ × ℝ
abbrev Unknown := ℝ × Y
abbrev Right := Y →L[ℝ] Angular.U

variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}

def nominal (a : Arc d i j) (z : Clock) (t : ℝ) : Angular.V :=
  (1,z,Sample.pack (Oval.point d.τ d.ρ (z 0) (z 1) (i,j) (t,a.h t)))

theorem nominal_zero (a : Arc d i j) (z : Direction) :
    nominal a z.val 0 = d.system.A i j z := by
  unfold nominal
  rw [a.zero]
  rfl

theorem nominal_smooth (a : Arc d i j) (z : Clock) :
    ContDiffAt ℝ ∞ (fun q : Clock × ℝ => nominal a q.1 q.2) (z,0) := by
  have ht : ContDiffAt ℝ ∞ (fun q : Clock × ℝ => a.h q.2) (z,0) :=
    a.smooth_zero.comp (f := Prod.snd) (z,0) contDiffAt_snd
  refine ContDiffAt.prodMk contDiffAt_const (ContDiffAt.prodMk contDiffAt_fst ?_)
  exact (fig.regular d.τ d.ρ (i,j)).contDiffAt.comp
    (f := fun q : Clock × ℝ => (q.1,q.2,a.h q.2)) (z,0)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ht))

def linear (d : Switch.Data Δ) : Switch.Lin →L[ℝ] Angular.V →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Angular.V) (F' := Y)).toLinearMap.comp d.ι)

def correction (R : Right) (p : Param) (w : Y) : Angular.V :=
  (0,p.2.2.2 • p.1,R w)

def equation (d : Switch.Data Δ) (p : Param) (s : ℝ) (x y : Angular.V) : Y :=
  d.system.polarCLM x y + s^9 • ((2:ℝ)⁻¹ • d.system.polarCLM y y) +
    p.2.1 + linear d p.2.2.1 (x + s^9 • y)

def dx (i : Fin 3) (s : ℝ) (y : Angular.V) : ℝ :=
  (Local.X₀ y + s^4 * Local.X₁ y) / width i.castSucc

def dy (i : Fin 3) (s : ℝ) (y : Angular.V) : ℝ :=
  (Local.Y₀ y + s^4 * Local.Y₁ y) / width i.succ

def residual (a : Arc d i j) (R : Right) (q : Input × Unknown) : Unknown :=
  let p := q.1.1
  let s := q.1.2.1
  let w := q.1.2.2
  let t := q.2.1
  let y := correction R p q.2.2
  (t-w-s^4*(digit j+t)+(1-s^4)*s^5*dx i s y,
    equation d p s (nominal a p.1 t) y)

def source (p : Param) : Input := (p,0,0)
def start (d : Switch.Data Δ) (i : Fin 3) (j : Fin 4) (z : Direction)
    (φ : Switch.Params) : Unknown :=
  (0,-Switch.error d.system d.ι φ (d.system.A i j z))

theorem residual_smooth (a : Arc d i j) (R : Right) (p : Param) (w : Y) :
    ContDiffAt ℝ ∞ (residual a R) (source p,0,w) := by
  have hn : ContDiffAt ℝ ∞ (fun q : Input × Unknown => nominal a q.1.1.1 q.2.1)
      (source p,0,w) :=
    (nominal_smooth a p.1).comp (f := fun q : Input × Unknown => (q.1.1.1,q.2.1)) (source p,0,w) (show ContDiffAt ℝ ∞
      (fun q : Input × Unknown => (q.1.1.1,q.2.1)) (source p,0,w) by fun_prop)
  have hc : ContDiffAt ℝ ∞ (fun q : Input × Unknown => correction R q.1.1 q.2.2)
      (source p,0,w) := by unfold correction; fun_prop
  unfold residual
  dsimp only
  refine ContDiffAt.prodMk ?_ ?_
  · unfold dx Local.X₀ Local.X₁ Quadrics.M₁
    fun_prop
  · unfold equation
    fun_prop

def SectionAt (d : Switch.Data Δ) (i : Fin 3) (j : Fin 4) (z : Direction) (R : Right) :=
  ∀ y, d.B (d.system.A i j z) (uAxis (R y)) = y

theorem section_exists (d : Switch.Data Δ) (i : Fin 3) (j : Fin 4) (z : Direction) :
    ∃ R, SectionAt d i j z R := by
  let J := LinearMap.toContinuousLinearMap ((Sample.data d.τ d.ρ d.B).jac i j z)
  have hJ : J.HasRightInverse :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (Sample.contact_rank d.geom d.symm i j z)
  exact hJ

theorem center_fiber (a : Arc d i j) {R : Right} {z : Direction}
    (hr : SectionAt d i j z R) (φ : Switch.Params) (w : Y) :
    residual a R (source (z.val,φ),0,w) =
      (0,w + Switch.error d.system d.ι φ (d.system.A i j z)) := by
  let x := d.system.A i j z
  have he : correction R (z.val,φ) w =
      φ.2.2 • ((0,z.val,0) : Angular.V) + uAxis (R w) := by
    change ((0,φ.2.2 • z.val,R w) : Angular.V) = _ + (0,0,R w)
    simp
  simp only [residual,source,nominal_zero,he,equation,show (0:ℝ)^4 = 0 by norm_num,
    show (0:ℝ)^5 = 0 by norm_num,show (0:ℝ)^9 = 0 by norm_num,
    zero_mul,mul_zero,sub_zero,add_zero,zero_smul]
  apply Prod.ext
  · rfl
  change d.B x (φ.2.2 • ((0,z.val,0) : Angular.V) + uAxis (R w)) + φ.1 +
      d.ι φ.2.1 x = w + (φ.1 + d.ι φ.2.1 x + φ.2.2 • d.B x (0,z.val,0))
  have hw : d.B x (uAxis (R w)) = w := hr w
  rw [map_add,map_smul,hw]
  abel

theorem triangular {F : Input × Unknown → Unknown} {v : Input} {w c : Y}
    (hd : DifferentiableAt ℝ F (v,0,w))
    (h₁ : ∀ u : Unknown, (F (v,u)).1 = u.1)
    (h₂ : ∀ u : Y, F (v,0,u) = (0,u+c)) :
    (fderiv ℝ F (v,0,w) ∘L ContinuousLinearMap.inr ℝ Input Unknown).IsInvertible := by
  let L := fderiv ℝ F (v,0,w) ∘L ContinuousLinearMap.inr ℝ Input Unknown
  let g : Unknown → Unknown := fun u => F (v,u)
  have hg : HasFDerivAt g L (0,w) :=
    hd.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right v (0,w))
  let π := ContinuousLinearMap.fst ℝ ℝ Y
  let ι := ContinuousLinearMap.inr ℝ ℝ Y
  have hf : π.comp L = π := by
    have he : π ∘ g = π := funext h₁
    have h := π.hasFDerivAt.comp _ hg
    rw [he] at h
    exact h.unique π.hasFDerivAt
  have hh : L.comp ι = ι := by
    have he : g ∘ ι = (fun u => ι (u+c)) := funext h₂
    have h : HasFDerivAt (g ∘ ι) (L.comp ι) w := hg.comp w (show HasFDerivAt ι ι w from ι.hasFDerivAt)
    rw [he] at h
    have hu : HasFDerivAt (fun u => ι (u+c)) ι w :=
      ι.hasFDerivAt.comp w ((hasFDerivAt_id w).add_const c)
    exact h.unique hu
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    change L u = 0 at hu
    have hz : u.1 = 0 := by
      change π u = 0
      rw [← hf,ContinuousLinearMap.comp_apply,hu,map_zero]
    have he : ι u.2 = u := Prod.ext hz.symm rfl
    have hw : L (ι u.2) = ι u.2 := congrArg (fun M : Y →L[ℝ] Unknown => M u.2) hh
    rw [he,hu] at hw
    exact hw.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,rfl⟩

theorem local_solve (a : Arc d i j) (z : Direction) (φ : Switch.Params) :
    ∃ (R : Right) (f : Input → Unknown), SectionAt d i j z R ∧
      f (source (z.val,φ)) = start d i j z φ ∧ ContDiffAt ℝ ∞ f (source (z.val,φ)) ∧
      (∀ᶠ v in 𝓝 (source (z.val,φ)), residual a R (v,f v) = 0) ∧
      (∀ᶠ v in 𝓝 (source (z.val,φ),start d i j z φ),
        residual a R v = 0 ↔ f v.1 = v.2) := by
  obtain ⟨R,hR⟩ := section_exists d i j z
  let v := source (z.val,φ)
  let b := start d i j z φ
  have hd : ContDiffAt ℝ ∞ (residual a R) (v,b) :=
    residual_smooth a R (z.val,φ) b.2
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hf : ∀ u : Unknown, (residual a R (v,u)).1 = u.1 := by
    intro u
    simp [v,residual,source]
  have h0 : residual a R (v,b) = 0 := by
    unfold v b start
    rw [center_fiber a hR,neg_add_cancel]
    rfl
  have hi := triangular (hd.differentiableAt hn) hf (center_fiber a hR φ)
  let f := hd.implicitFunction hn hi
  refine ⟨R,f,hR,hd.implicitFunction_apply_self hn hi,hd.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · exact (hd.eventually_apply_implicitFunction hn hi).mono fun q hq => hq.trans h0
  · filter_upwards [hd.eventually_apply_eq_iff_implicitFunction hn hi] with q hq
    rw [h0] at hq
    exact hq

#print axioms local_solve
end Closing.PerturbArc

