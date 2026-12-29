module

public import ClosingVerification.PerturbArcComparison

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal CarryImprovement
set_option maxHeartbeats 1300000
variable {Δ : ℝ} {d : Switch.Data Δ} {s τ C H W P : ℝ}

section Matching
open StripStep Window

variable {A : Arcs d} {E J : Fold.Perturb.Arcs} {x : Entry} {v D : DigitsReal.V}

def lows (A : Arcs d) (s : ℝ) (E J : Fold.Perturb.Arcs) (u : Fin 4 → Three) :
    Fin 4 → Three := fun e i => increment (A i e) s (E i e) (J i e) (u e i)

/-- Only the affine-link steps and the locations of their scalar outputs
are required from the comparison orbit. -/
structure LinkData (A : Arcs d) (E J : Fold.Perturb.Arcs) (P s W H : ℝ)
    (x : Entry) (v D : DigitsReal.V) where
  g : DigitsReal.V
  start : DigitsReal.V
  linkError : Fin 4 → DigitsReal.V
  u : Fin 4 → Three
  hp : ∀ i, |weights g i| ≤ 2
  hp' : ∀ i, |weights g i - 1| ≤ P*s^3
  link : ∀ e i, |linkError e i| ≤ P*s^4*s^2
  norm : ‖normalized s x v‖ ≤ W
  place : ∀ e i, |u e i-digit e| ≤ H*s
  center : ∀ e i, |u e i-digit e-Window.shift s x i-s*normalized s x v i.castSucc| ≤ W*s^3
  slope_err : ∀ e, |slope g * (start e - (1-s^4)*digit e)| ≤ P*s^4*s^2
  terminal : ∀ e, |s^4 * D e -
    (CarryImprovement.round v g (linkError e) (inc s x) (lows A s E J u e) (start e) - start e)| ≤
      P*s^4*s^2

def Central.comparison (h : Central A s (Window.U x) (Window.W x) τ C H W P (Window.z x)
    (Window.jet x) E J) (l : LinkData A E J P s W H x v D) :
    StripStep.Comparison d.response P s x v D where
  g := l.g
  G := G d s
  first e i := response d i e (System.angles (Window.z x)) (Window.jet x)
  start := l.start
  linkError := l.linkError
  low := lows A s E J l.u
  hp := l.hp
  hp' := l.hp'
  hg := h.hg
  upper := h.upper
  response e := response_sum d e _ _
  bound := h.bound
  link := l.link
  low_size e i := (h.error i e _ _ _ (l.place e i) (l.center e i)
    (norm_le_pi_norm (normalized s x v) i.castSucc) l.norm).1
  low_taylor e i := (h.error i e _ _ _ (l.place e i) (l.center e i)
    (norm_le_pi_norm (normalized s x v) i.castSucc) l.norm).2
  slope_err := l.slope_err
  terminal := l.terminal

#print axioms Central.comparison
end Matching
end Closing.PerturbArc

