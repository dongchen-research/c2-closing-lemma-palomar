module

public import ClosingVerification.FiberBox
public import ClosingVerification.FilterNominal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Readings in the two affine charts. The residual norms are measured
after applying the same output isomorphism as the switch equation. -/
noncomputable section
namespace Closing.Local.Escape
open Angular Global Filtration

def zRead (z : Clock) : Concrete.Z := WithLp.toLp 2 z
def uRead (r : ℝ) (x y : Model) : Concrete.U :=
  WithLp.toLp 2 (inverse r (x.1.1,y.1.2.1,x.1.2.2)).2.2

def Bounded (b : Box) (R : ℝ) (q : Bool) (x : Model) : Prop :=
  basePos q x ∈ b.strip q ∧ ‖(x.1.2.2,x.2)‖ ≤ R

structure Realizes (b : Box) (R r : ℝ) (E : Sample.OutputEquiv) (c : Charts M) : Prop where
  y : ∀ q x, Bounded b R q x → c.y (chart q x) = x.1.1
  z : ∀ q x, Bounded b R q x → c.z (chart q x) = zRead x.1.2.1
  l : ∀ q x, Bounded b R q x → c.l (chart q x) = ‖E x.2‖
  w : ∀ q x, Bounded b R q x → c.w (chart q x) = ‖E x.1.2.2.2‖
  t : ∀ q x, Bounded b R q x → c.t (chart q x) = x.1.2.2.1
  v : ∀ q x, Bounded b R q x → c.v (chart q x) = x.1.2.2.1
  u : ∀ x y, Bounded b R false x → Bounded b R true y →
    c.u (chart false x,chart true y) = uRead r x y

theorem base_read_all (q : Bool) (x : Base) : base q (baseRead q x).1 (baseRead q x).2 = x := by
  cases q <;> simp [base,baseRead,inv_smul_smul₀]

theorem cont_read (q : Bool) : Continuous (baseRead q) := by
  cases q
  · exact Cutoff.smooth_read.continuous
  · change Continuous (fun p : Base => (p 0 - 14,(2:ℝ) • tail p.ofLp))
    unfold tail
    fun_prop

end Closing.Local.Escape
