module

public import ClosingVerification.PerturbArc

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The desingularized implicit equation gives the exact perturbed
comparison equations in the original scalar coordinates. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}

def response (d : Switch.Data Δ) (i : Fin 3) (j : Fin 4) (z : Direction) (φ : Switch.Params) :=
  -d.system.L i j z (Switch.error d.system d.ι φ (d.system.A i j z))

theorem response_sum (d : Switch.Data Δ) (j : Fin 4) (ang : Switch.Ang) (φ : Switch.Params) :
    ∑ i, response d i j (System.angles ang) φ = d.response.output ang φ j := by
  unfold response
  rw [Finset.sum_neg_distrib]
  rfl

def displacement (i : Fin 3) (R : Right) (f : Input → Unknown) (q : Input) : ℝ :=
  let s := q.2.1
  let y := correction R q.1 (f q).2
  (1-s^4) * (dy i s y - dx i s y)

def offset (i : Fin 3) (j : Fin 4) (R : Right) (f : Input → Unknown) (q : Input) : ℝ :=
  let s := q.2.1
  (digit j + (f q).1) - (1-s^4)*s*dx i s (correction R q.1 (f q).2)

theorem displacement_zero (i : Fin 3) (R : Right) (f : Input → Unknown) (p : Param) :
    displacement i R f (source p) = Sample.target i (R (f (source p)).2) := by
  simp [displacement,dx,dy,source,correction,Local.X₀,Local.Y₀,Sample.target]

theorem response_eq (a : Arc d i j) {R : Right} {f : Input → Unknown}
    (z : Direction) (φ : Switch.Params)
    (he : residual a R (source (z.val,φ), f (source (z.val,φ))) = 0) :
    displacement i R f (source (z.val,φ)) = response d i j z φ := by
  let q := source (z.val,φ)
  have ht : (f q).1 = 0 := by
    have h := congrArg Prod.fst he
    simpa [residual,source,q] using h
  have hh := congrArg Prod.snd he
  let w := (f q).2
  let x := d.system.A i j z
  have hy : correction R (z.val,φ) w =
      φ.2.2 • ((0,z.val,0) : Angular.V) + uAxis (R w) := by
    change ((0,φ.2.2 • z.val,R w) : Angular.V) = _ + (0,0,R w)
    simp
  change (residual a R (q,f q)).2 = 0 at hh
  unfold residual at hh
  dsimp only at hh
  rw [ht] at hh
  change equation d (z.val,φ) 0 (nominal a z.val 0) (correction R (z.val,φ) w) = 0 at hh
  rw [nominal_zero,hy] at hh
  simp only [equation,show (0:ℝ)^9 = 0 by norm_num,zero_smul,add_zero] at hh
  change d.B x (φ.2.2 • ((0,z.val,0) : Angular.V) + uAxis (R w)) + φ.1 + d.ι φ.2.1 x = 0 at hh
  rw [map_add,map_smul] at hh
  have hr : d.B x (uAxis (R w)) = -Switch.error d.system d.ι φ x := by
    rw [eq_neg_iff_add_eq_zero]
    change d.B x (uAxis (R w)) + (φ.1 + d.ι φ.2.1 x + φ.2.2 • d.B x (0,z.val,0)) = 0
    rw [← hh]
    abel
  have hc : d.system.Contacts :=
    (Sample.data d.τ d.ρ d.B).contacts (Sample.contact_conditions d.geom d.symm)
  rw [displacement_zero]
  change d.system.target i (R w) = _
  rw [← hc.row i j z,show d.system.B (d.system.A i j z) (uAxis (R w)) =
      -Switch.error d.system d.ι φ x from hr,map_neg]
  rfl

theorem equation_sound {s : ℝ} {p : Param} {x y : Angular.V} (hx : d.B x x = 0)
    (he : equation d p s x y = 0) :
    d.system.G (x+s^9 • y) + s^9 • (p.2.1 + d.ι p.2.2.1 (x+s^9 • y)) = 0 := by
  change d.B x y + s^9 • ((2:ℝ)⁻¹ • d.B y y) + p.2.1 + d.ι p.2.2.1 (x+s^9 • y) = 0 at he
  change (2:ℝ)⁻¹ • d.B (x+s^9 • y) (x+s^9 • y) + _ = 0
  conv_rhs => rw [show (0:Y) = s^9 • (0:Y) from (smul_zero _).symm,← he]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hx,d.symm y x]
  ext k
  simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem x_linear (x y : Angular.V) (r t : ℝ) :
    Local.X₀ (x+t • y)+r*Local.X₁ (x+t • y) =
      Local.X₀ x+r*Local.X₁ x+t*(Local.X₀ y+r*Local.X₁ y) := by
  simp only [Local.X₀,Local.X₁,Quadrics.M₁,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

theorem y_linear (x y : Angular.V) (r t : ℝ) :
    Local.Y₀ (x+t • y)+r*Local.Y₁ (x+t • y) =
      Local.Y₀ x+r*Local.Y₁ x+t*(Local.Y₀ y+r*Local.Y₁ y) := by
  simp only [Local.Y₀,Local.Y₁,Quadrics.M₂,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

def input (i : Fin 3) (j : Fin 4) (p : Param) (s U w : ℝ) : Input :=
  (p,s,w-digit j-s*U/width i.castSucc)

def branch (a : Arc d i j) (R : Right) (f : Input → Unknown) (q : Input) :=
  nominal a q.1.1 (f q).1 + q.2.1^9 • correction R q.1 (f q).2

def out (a : Arc d i j) (s U V t J w : ℝ) : ℝ :=
  w + s*(V/width i.succ-U/width i.castSucc) +
    ((1-s^4)/width i.succ)*a.h t + s^5 * J

structure Reading (d : Switch.Data Δ) (i : Fin 3) (z : Direction) (φ : Switch.Params)
    (s U V w v : ℝ) (x : Angular.V) : Prop where
  clock : x.1 = 1 ∧ x.2.1 = (1+s^9*φ.2.2) • z.val
  solved : d.system.G x + s^9 • (φ.1 + d.ι φ.2.1 x) = 0
  first : (1-s^4)*(Local.X₀ x+s^4*Local.X₁ x)+s^5*U =
    (1-s^4)*digit i.castSucc + s^4 * width i.castSucc * w
  last : (1-s^4)*(Local.Y₀ x+s^4*Local.Y₁ x)+s^5*V =
    (1-s^4)*digit i.succ + s^4 * width i.succ * v

theorem first_relation (a : Arc d i j) {R : Right} {f : Input → Unknown} {q : Input}
    (he : residual a R (q,f q) = 0) :
    (f q).1 = q.2.2 + q.2.1^4 * offset i j R f q := by
  have hh := congrArg Prod.fst he
  simp only [residual,Prod.fst_zero] at hh
  unfold offset
  dsimp only
  linear_combination hh

theorem readings (a : Arc d i j) {R : Right} {f : Input → Unknown}
    (z : Direction) (φ : Switch.Params) (s U V w : ℝ)
    (q : Input) (hq : q = input i j (z.val,φ) s U w)
    (he : residual a R (q,f q) = 0)
    (hm : ((f q).1,a.h (f q).1) ∈ Oval.component d.τ (i,j)) :
    Reading d i z φ s U V w
      (out a s U V (f q).1 (displacement i R f q) w) (branch a R f q) := by
  let x := nominal a z.val (f q).1
  let y := correction R (z.val,φ) (f q).2
  have hp : q.1 = (z.val,φ) := by rw [hq]; rfl
  have hs : q.2.1 = s := by rw [hq]; rfl
  have hw : q.2.2 = w-digit j-s*U/width i.castSucc := by rw [hq]; rfl
  have hb : branch a R f q = x + s^9 • y := by unfold branch; rw [hp,hs]
  have hh : displacement i R f q = (1-s^4)*(dy i s y - dx i s y) := by
    unfold displacement; dsimp only; rw [hp,hs]
  have ht := congrArg Prod.fst he
  simp only [residual,hp,hs,hw,Prod.fst_zero] at ht
  change (f q).1 - (w-digit j-s*U/width i.castSucc) - s^4*(digit j+(f q).1) +
    (1-s^4)*s^5*dx i s y = 0 at ht
  obtain ⟨hx₀,hy₀,hx₁,hy₁⟩ :=
    Local.observations d.τ d.ρ i j z ((f q).1,a.h (f q).1)
  change Local.X₀ x = _ at hx₀
  change Local.Y₀ x = _ at hy₀
  change Local.X₁ x = width i.castSucc * (digit j+(f q).1) at hx₁
  change Local.Y₁ x = width i.succ * (digit j+(f q).1) + a.h (f q).1 at hy₁
  have hi : width i.castSucc ≠ 0 := by linarith [(Tuning.width_bounds i.castSucc).1]
  have hj : width i.succ ≠ 0 := by linarith [(Tuning.width_bounds i.succ).1]
  rw [hb,hh]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · change 1+s^9*(0:ℝ) = 1
    ring
  · change z.val + s^9 • φ.2.2 • z.val = _
    rw [smul_smul,add_smul,one_smul]
  · apply equation_sound (s := s) (p := (z.val,φ)) (x := x) (y := y) (Sample.on_ovals d.geom i j z _ hm)
    have hv := congrArg Prod.snd he
    simp only [residual,hp,hs,Prod.snd_zero] at hv
    exact hv
  · rw [x_linear,hx₀,hx₁]
    unfold dx at ht
    field_simp at ht
    linear_combination s^4*ht
  · rw [y_linear,hy₀,hy₁]
    unfold out dx dy
    unfold dx at ht
    field_simp at ht ⊢
    linear_combination s^4*width i.succ*ht

#print axioms response_eq
#print axioms readings
end Closing.PerturbArc

