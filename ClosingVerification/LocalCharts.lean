module

public import ClosingVerification.LocalRealization

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Two charts in the common trivialization. The first coordinate of
the homogeneous sphere vector is the hemisphere coordinate. The
reflection in the Q chart negates its scalar fiber variable. -/
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace Closing.Local
open Global Angular

def base (q : Bool) (y : ℝ) (z : Clock) : Base :=
  WithLp.toLp 2 (if q then cons (y+14) ((2:ℝ)⁻¹ • z)
    else cons (2-y) ((32:ℝ)⁻¹ • flip z))

def baseRead (q : Bool) (p : Base) : ℝ × Clock :=
  if q then (p 0 - 14,(2:ℝ) • tail p.ofLp) else
    (2-p 0,flip ((32:ℝ) • tail p.ofLp))

theorem base_inverse (q : Bool) (y : ℝ) (z : Clock) : baseRead q (base q y z) = (y,z) := by
  cases q <;> simp [baseRead,base,smul_inv_smul₀]

def basePos (q : Bool) (x : Model) := base q x.1.1 x.1.2.1

def raw (q : Bool) (x : Model) : E 26 :=
  WithLp.toLp 2 (cons (n := 25) 1 (cons (n := 24) (if q then -x.1.2.2.1 else x.1.2.2.1)
    (Fin.append x.1.2.2.2 x.2)))

theorem raw_first (q : Bool) (x : Model) : raw q x 0 = 1 := rfl

theorem raw_ne (q : Bool) (x : Model) : raw q x ≠ 0 := by
  intro h
  have h₀ := raw_first q x
  rw [h] at h₀
  exact one_ne_zero h₀.symm

def fiberPos (q : Bool) (x : Model) : Fiber := Global.unit 25 (raw q x)

theorem fiber_val (q : Bool) (x : Model) :
    (fiberPos q x).val = ‖raw q x‖⁻¹ • raw q x := by
  simp only [fiberPos,Global.unit,dite_eq_right (raw_ne q x)]

theorem fiber_same (q : Bool) {x y : Model} (h : fiberPos q x = fiberPos q y) :
    raw q x = raw q y := by
  have he := congrArg Subtype.val h
  rw [fiber_val,fiber_val] at he
  have hp := congrArg (fun z : E 26 => z 0) he
  change ‖raw q x‖⁻¹ * raw q x 0 = ‖raw q y‖⁻¹ * raw q y 0 at hp
  rw [raw_first,raw_first,mul_one,mul_one] at hp
  rw [hp] at he
  exact smul_right_injective (E 26) (inv_ne_zero (norm_ne_zero_iff.mpr (raw_ne q y))) he

def chart (q : Bool) (x : Model) : M := intoM (basePos q x,fiberPos q x)

theorem chart_injective (q : Bool) : Function.Injective (chart q) := by
  rintro ⟨⟨y,z,t,w⟩,l⟩ ⟨⟨y',z',t',w'⟩,l'⟩ h
  have he := congrArg intoCore h
  simp only [chart,intoCore_M,Prod.mk.injEq] at he
  have hb := congrArg (baseRead q) he.1
  simp only [basePos,base_inverse,Prod.mk.injEq] at hb
  obtain ⟨rfl,rfl⟩ := hb
  have hf := fiber_same q he.2
  unfold raw at hf
  have ht := congrFun (congrArg tail (WithLp.toLp_injective 2 hf)) 0
  have hv := congrArg tail (congrArg tail (WithLp.toLp_injective 2 hf))
  simp only [tail_cons] at hv
  have hw : w = w' := by
    funext i
    simpa only [Fin.append_left] using congrFun hv (Fin.castAdd 12 i)
  have hl : l = l' := by
    funext i
    simpa only [Fin.append_right] using congrFun hv (Fin.natAdd 12 i)
  have hs : t = t' := by cases q <;> simpa [tail_cons] using ht
  rw [hs,hw,hl]

theorem chart_smooth (q : Bool) : ContDiff ℝ ∞ (Global.embed ∘ chart q) := by
  have hbase : ContDiff ℝ ∞ (basePos q) := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
      (f := fun x : Model => if q then cons (x.1.1+14) ((2:ℝ)⁻¹ • x.1.2.1)
        else cons (2-x.1.1) ((32:ℝ)⁻¹ • flip x.1.2.1))
    cases q
    · exact smooth_cons (by fun_prop)
        (by
          have hs : ContDiff ℝ ∞ (fun x : Model => flip x.1.2.1) :=
            smooth_flip.comp (f := fun x : Model => x.1.2.1) (by fun_prop)
          exact ContDiff.smul (f := fun _ : Model => (32:ℝ)⁻¹) contDiff_const hs)
    · exact smooth_cons (by fun_prop) (by fun_prop)
  have hraw : ContDiff ℝ ∞ (raw q) := by
    suffices hv : ContDiff ℝ ∞ (fun x : Model => (raw q x).ofLp) from
      (EuclideanSpace.equiv (Fin 26) ℝ).symm.contDiff.comp hv
    unfold raw
    dsimp only
    refine smooth_cons contDiff_const (smooth_cons ?_ ?_)
    · cases q <;> simp <;> fun_prop
    · apply contDiff_pi.mpr
      intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> fun_prop
  have hf : ContDiff ℝ ∞ (fun x => (fiberPos q x).val) := by
    simp only [fiber_val]
    exact ((hraw.norm ℝ (raw_ne q)).inv (fun x => norm_ne_zero_iff.mpr (raw_ne q x))).smul hraw
  exact (fromPlane_smooth.comp hbase).prodMk hf

#print axioms chart_injective
#print axioms chart_smooth
end Closing.Local

