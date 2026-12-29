module

public import System

@[expose] public section
/-! Every entry in the augmented matrix is a simultaneous evaluation of
the same rational function at the generic and specialized tuples. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar

def rRow (x : Tuple) (a b : Row ℂ) : Prop :=
  represents x spec a.i b.i ∧
  represents x spec a.j b.j ∧
  represents x spec a.w b.w ∧
  represents x spec a.α b.α ∧
  represents x spec a.β b.β ∧
  represents x spec a.γ b.γ

def rBase (x : Tuple) (a b : Base ℂ) : Prop :=
  represents x spec a.α b.α ∧
  represents x spec a.β b.β ∧
  represents x spec a.γ b.γ ∧
  represents x spec a.ax b.ax ∧
  represents x spec a.bx b.bx ∧
  represents x spec a.cx b.cx

def rContact (x : Tuple) (a b : Contact ℂ) : Prop :=
  represents x spec a.δ b.δ ∧
  represents x spec a.ν b.ν ∧
  represents x spec a.x b.x ∧
  represents x spec a.y b.y ∧
  represents x spec a.c b.c ∧
  represents x spec a.d b.d ∧
  represents x spec a.a b.a ∧
  represents x spec a.b b.b ∧
  represents x spec a.P b.P

def rLift (x : Tuple) (a b : Lift ℂ) : Prop :=
  represents x spec a.x b.x ∧
  represents x spec a.y b.y ∧
  represents x spec a.X b.X ∧
  represents x spec a.Y b.Y ∧
  represents x spec a.a b.a ∧
  represents x spec a.b b.b ∧
  represents x spec a.R b.R ∧
  represents x spec a.Z b.Z ∧
  represents x spec a.C b.C ∧
  represents x spec a.D b.D ∧
  represents x spec a.l b.l ∧
  represents x spec a.n b.n ∧
  represents x spec a.T b.T


variable {x : Tuple}
open Lean Elab Tactic Meta in
elab "pair_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let args := target.getAppArgs
  unless target.isAppOf ``represents do throwError "not a relation {target}"
  let a := args[args.size-2]!.consumeMData
  match a.getAppFn.constName? with
  | some ``HAdd.hAdd => evalTactic (← `(tactic| apply represents.add))
  | some ``HSub.hSub => evalTactic (← `(tactic| apply represents.sub))
  | some ``HMul.hMul => evalTactic (← `(tactic| apply represents.mul))
  | some ``Neg.neg => evalTactic (← `(tactic| apply represents.neg))
  | some ``HPow.hPow => evalTactic (← `(tactic| apply represents.pow))
  | some ``OfNat.ofNat => evalTactic (← `(tactic| first | exact rep0 | exact rep1 | exact rep2))
  | _ =>
    for d in (← getLCtx) do
      if d.type == target then
        (← getMainGoal).assign d.toExpr
        replaceMainGoal []
        return
    evalTactic (← `(tactic| assumption))

macro "rep_arith" : tactic => `(tactic| repeat' pair_step)

theorem line_rep {p q : Contact ℂ} {h u v t : ℂ} {a b : Lift ℂ}
    (hp : rContact x p q) (ha : rLift x a b)
    (hh : represents x spec h h) (hu : represents x spec u u)
    (hv : represents x spec v v) (ht : represents x spec t t) :
    rLift x (line p h u v a t) (line q h u v b t) := by
  obtain ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8⟩ := hp
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10,ha11,ha12⟩ := ha
  dsimp only [rLift,line]
  repeat' apply And.intro
  all_goals rep_arith

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem forms_rep {p q : Contact ℂ} {h u v : ℂ} {a b : Lift ℂ}
    {g g' f f' : Row ℂ} {j j' k k' : Base ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℂ}
    (hp : rContact x p q) (ha : rLift x a b)
    (hg : rRow x g g') (hf : rRow x f f') (hj : rBase x j j') (hk : rBase x k k')
    (h0 : represents x spec a₀ b₀) (h1 : represents x spec a₁ b₁)
    (h2 : represents x spec a₂ b₂) (hδ : represents x spec p.δ⁻¹ q.δ⁻¹)
    (hh : represents x spec h h) (hu : represents x spec u u)
    (hv : represents x spec v v) (i : Form) :
    represents x spec (entry (forms p g f j k a₀ a₁ a₂ h u v a) i)
      (entry (forms q g' f' j' k' b₀ b₁ b₂ h u v b) i) := by
  obtain ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8⟩ := hp
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10,ha11,ha12⟩ := ha
  obtain ⟨hg0,hg1,hg2,hg3,hg4,hg5⟩ := hg
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩ := hf
  obtain ⟨hj0,hj1,hj2,hj3,hj4,hj5⟩ := hj
  obtain ⟨hk0,hk1,hk2,hk3,hk4,hk5⟩ := hk
  cases i <;> simp only [entry,forms,output,aux,Wa,V,Closing.Analytic.Polar.Xi,fullL₁,fullL₂,
    fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,div_eq_mul_inv]
  all_goals rep_arith

def repVec (x : Tuple) (a : Vec) : Prop := ∀ i, represents x spec (a i) (a i)

theorem lift_rep {a : Vec} (ha : repVec x a) : rLift x (liftD a) (liftD a) := by
  dsimp only [rLift,liftD]
  repeat' apply And.intro
  all_goals apply ha

theorem digit_rep (e : Digit) : represents x spec (digit x e) (digit spec e) := by
  have hc0 := variable_rep x spec .c₀
  have hc1 := variable_rep x spec .c₁
  have hc2 := variable_rep x spec .c₂
  cases e <;> dsimp only [digit] <;> pair_step <;> rep_arith

theorem a₀_rep : represents x spec (a₀ x) (a₀ spec) := by
  have hc0 := variable_rep x spec .c₀
  have hc1 := variable_rep x spec .c₁
  have hc2 := variable_rep x spec .c₂
  have hc3 := digit_rep (x:=x) .d
  unfold a₀
  rep_arith
theorem a₁_rep : represents x spec (a₁ x) (a₁ spec) := by
  have hc0 := variable_rep x spec .c₀
  have hc1 := variable_rep x spec .c₁
  have hc2 := variable_rep x spec .c₂
  have hc3 := digit_rep (x:=x) .d
  unfold a₁
  rep_arith
theorem a₂_rep : represents x spec (a₂ x) (a₂ spec) := by
  have hc0 := variable_rep x spec .c₀
  have hc1 := variable_rep x spec .c₁
  have hc2 := variable_rep x spec .c₂
  have hc3 := digit_rep (x:=x) .d
  unfold a₂
  rep_arith
variable (hx : AlgebraicIndependent ℚ x)
include hx

theorem half_rep : represents x spec (2:ℂ)⁻¹ (2:ℂ)⁻¹ :=
  represents.inv rep2 (by norm_num) hx

theorem center_rep : represents x spec (center x) (center spec) :=
  (rep1.add (variable_rep x spec .lam)).inv (by simp [spec]) hx

theorem pi_rep (l : Label) : represents x spec (piD x l) (piD spec l) := by
  cases l with
  | o => exact (half_rep hx).neg
  | y => exact rep0
  | x => exact ((rep2.mul (rep1.add (variable_rep x spec .g))).inv (by norm_num [spec]) hx).neg

theorem contact_rep (l : Label) (e : Digit) :
    rContact x (contact x l e) (contact spec l e) := by
  have ha : represents x spec (dirA x l) (dirA spec l) := by
    cases l <;> first | exact rep0 | exact rep1 | exact center_rep hx
  have hb : represents x spec (dirB x l) (dirB spec l) := by
    cases l <;> first | exact rep0 | exact rep1 | exact center_rep hx
  have hl : represents x spec (Lab l).1 (Lab l).1 := by cases l <;> first | exact rep0 | exact rep1
  have hl' : represents x spec (Lab l).2.1 (Lab l).2.1 := by cases l <;> first | exact rep0 | exact rep1
  dsimp only [rContact,contact]
  exact ⟨variable_rep _ _ _,variable_rep _ _ _,hl,hl',digit_rep e,(digit_rep e).pow 2,
    (digit_rep e).mul ha,(digit_rep e).mul hb,((variable_rep _ _ _).mul (pi_rep hx l)).mul
      (rep1.add ((digit_rep e).pow 2))⟩

theorem gRow_rep : rRow x (gRow x) (gRow spec) := by
  dsimp only [rRow,gRow,yrow]
  repeat' apply And.intro
  all_goals
    have hg := variable_rep x spec .g
    have hl := variable_rep x spec .lam
    have ht := variable_rep x spec .tau
    have hl0 := a₀_rep (x:=x)
    have hl1 := a₁_rep (x:=x)
    have hl2 := a₂_rep (x:=x)
    have hc := center_rep hx
    have hh := half_rep hx
    have hp0 := pi_rep hx .o
    have hp1 := pi_rep hx .x
    have hp2 := pi_rep hx .y
    rep_arith
theorem fRow_rep : rRow x (fRow x) (fRow spec) := by
  dsimp only [rRow,fRow,yrow]
  repeat' apply And.intro
  all_goals
    have hg := variable_rep x spec .g
    have hl := variable_rep x spec .lam
    have ht := variable_rep x spec .tau
    have hl0 := a₀_rep (x:=x)
    have hl1 := a₁_rep (x:=x)
    have hl2 := a₂_rep (x:=x)
    have hc := center_rep hx
    have hh := half_rep hx
    have hp0 := pi_rep hx .o
    have hp1 := pi_rep hx .x
    have hp2 := pi_rep hx .y
    rep_arith
theorem gBase_rep : rBase x (gBase x) (gBase spec) := by
  dsimp only [rBase,gBase,baseRow]
  repeat' apply And.intro
  all_goals
    have hg := variable_rep x spec .g
    have hl := variable_rep x spec .lam
    have ht := variable_rep x spec .tau
    have hl0 := a₀_rep (x:=x)
    have hl1 := a₁_rep (x:=x)
    have hl2 := a₂_rep (x:=x)
    have hc := center_rep hx
    have hh := half_rep hx
    have hp0 := pi_rep hx .o
    have hp1 := pi_rep hx .x
    have hp2 := pi_rep hx .y
    rep_arith
theorem fBase_rep : rBase x (fBase x) (fBase spec) := by
  dsimp only [rBase,fBase,baseRow]
  repeat' apply And.intro
  all_goals
    have hg := variable_rep x spec .g
    have hl := variable_rep x spec .lam
    have ht := variable_rep x spec .tau
    have hl0 := a₀_rep (x:=x)
    have hl1 := a₁_rep (x:=x)
    have hl2 := a₂_rep (x:=x)
    have hc := center_rep hx
    have hh := half_rep hx
    have hp0 := pi_rep hx .o
    have hp1 := pi_rep hx .x
    have hp2 := pi_rep hx .y
    rep_arith
#print axioms forms_rep
#print axioms gBase_rep
end C2.Transfer

