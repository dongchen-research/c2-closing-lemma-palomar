module

public import RealDescent

@[expose] public section
/-! The homogeneous quadrics on all 16 variables, and their actual first
variation. The input velocity may have nonzero clock components. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

def inputQuadrics (p : Tuple) (a : Vec) := forms (contact p .o .a) (gRow p) (fRow p)
  (gBase p) (fBase p) (a₀ p) (a₁ p) (a₂ p) (a .h) (a .u) (a .v) (liftD a)

def quadG (p : Tuple) (a : Vec) (r : Test) := project p r (inputQuadrics p a)

def diffG (p : Tuple) (a b : Vec) : Test → ℂ := quadG p (a+b) - quadG p a - quadG p b

theorem input_mix (p : Tuple) (a b : Vec) (t : ℂ) :
    inputQuadrics p (a+t • b) = inputQuadrics p a +
      t • (inputQuadrics p (a+b) - inputQuadrics p a - inputQuadrics p b) +
      t^2 • inputQuadrics p b := by
  have eq : mix (liftD a) (liftD b) 1 = liftD (a+b) := by simp [mix,liftD]
  have he := global_quadrics (contact p .o .a) (gRow p) (fRow p)
    (gBase p) (fBase p) (a₀ p) (a₁ p) (a₂ p) (a .h) (a .u) (a .v) (b .h) (b .u) (b .v)
    t (liftD a) (liftD b)
  dsimp only at he
  rw [eq] at he
  exact he

theorem quadG_mix (p : Tuple) (a b : Vec) (t : ℂ) (r : Test) :
    quadG p (a+t • b) r = quadG p a r + t * diffG p a b r + t^2 * quadG p b r := by
  simp only [diffG,Pi.sub_apply,quadG,input_mix,project_eq,map_add,map_sub,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]

theorem quadG_zero (p : Tuple) (r : Test) : quadG p 0 r = 0 := by
  have h := quadG_mix p 0 0 2 r
  simp only [smul_zero,zero_add,diffG,Pi.sub_apply] at h
  linear_combination -h/2

theorem quadG_scale (p : Tuple) (a : Vec) (t : ℂ) (r : Test) :
    quadG p (t • a) r = t^2 * quadG p a r := by
  simpa [diffG,quadG_zero] using quadG_mix p 0 a t r

theorem diffG_comm (p : Tuple) (a b : Vec) : diffG p a b = diffG p b a := by
  unfold diffG; rw [add_comm a b,sub_right_comm]

theorem diffG_scale (p : Tuple) (a b : Vec) (t : ℂ) (r : Test) :
    diffG p a (t • b) r = t * diffG p a b r := by
  change quadG p (a+t • b) r - quadG p a r - quadG p (t • b) r = _
  rw [quadG_mix,quadG_scale]; ring

theorem diffG_double (p : Tuple) (a : Vec) (r : Test) : diffG p a a r = 2 * quadG p a r := by
  simp only [diffG,Pi.sub_apply,←two_smul ℂ a,quadG_scale]
  ring

theorem quadG_parallelogram (p : Tuple) (a b : Vec) (r : Test) :
    quadG p (a+b) r + quadG p (a-b) r = 2*quadG p a r + 2*quadG p b r := by
  have e := quadG_mix p a b (-1) r
  rw [neg_smul,one_smul,←sub_eq_add_neg] at e
  simp only [diffG,Pi.sub_apply] at e
  linear_combination e

theorem diffG_step (p : Tuple) (a b c : Vec) (r : Test) :
    diffG p a (b+c) r + diffG p a (b-c) r = 2*diffG p a b r := by
  simp only [diffG,Pi.sub_apply,←add_assoc,←add_sub_assoc]
  linear_combination quadG_parallelogram p (a+b) c r - quadG_parallelogram p b c r

theorem diffG_add (p : Tuple) (a b c : Vec) :
    diffG p a (b+c) = diffG p a b + diffG p a c := by
  funext r
  have e := diffG_step p a c b r
  have h := diffG_scale p a (b-c) (-1) r
  rw [neg_smul,one_smul,neg_sub] at h
  rw [add_comm c b,h] at e
  simp only [Pi.add_apply]
  linear_combination (diffG_step p a b c r + e)/2

theorem diffG_vert (p : Tuple) (a z : Vec) (hz : ∀ c, z (clk c) = 0) (r : Test) :
    diffG p a z r = project p r (allD p z a)/2 := by
  have eq : allD p z a = inputQuadrics p (a+(1:ℂ) • z) - inputQuadrics p (a+(-1:ℂ) • z) := by
    have h (c : Clock) (t : ℂ) : (a+t • z) (clk c) = a (clk c) := by simp [hz]
    have e (t : ℂ) : inputQuadrics p (a+t • z) =
        forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p) (a₀ p) (a₁ p)
        (a₂ p) (a .h) (a .u) (a .v) (mix (liftD a) (liftD z) t) := by
      unfold inputQuadrics
      have hh := h .h t
      have hu := h .u t
      have hv := h .v t
      simp only [clk] at hh hu hv
      rw [hh,hu,hv]
      rfl
    rw [e,e]; rfl
  rw [eq,project_eq,map_sub,Pi.sub_apply,←project_eq,←project_eq]
  change _ = (quadG p (a+(1:ℂ) • z) r - quadG p (a+(-1:ℂ) • z) r)/2
  rw [quadG_mix,quadG_mix]
  ring

#print axioms diffG_vert
#print axioms diffG_add
#print axioms diffG_double
end C2.Transfer
