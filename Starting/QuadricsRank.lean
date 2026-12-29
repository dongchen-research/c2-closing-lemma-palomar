module

public import Starting.Oval
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
/-! Full rank in the thirteen non-clock variables, at h = 1. -/
noncomputable section
namespace Starting.Rank
open Quadrics

abbrev T := ℝ × ℝ × ℝ
abbrev B := T × T × T
abbrev U := B × (ℝ × ℝ) × (ℝ × ℝ)

def encode (l : Lift ℝ) : U :=
  (((l.x,l.y,l.Z),(l.TC,l.TD,l.Ta),(l.Tb,l.X,l.Y)),(l.a,l.b),(l.R₀,l.TP))

def decode (u v : ℝ) (z : U) : Lift ℝ :=
  ⟨u, v, z.1.1.1, z.1.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2,
    z.2.1.1,z.2.1.2,z.2.2.1,z.1.1.2.2,z.1.2.1.1,z.1.2.1.2.1,z.1.2.1.2.2,
    z.1.2.2.1,z.2.2.2⟩

def top (l : Lift ℝ) : B :=
  let I := Xi l.u l.v l.Z l.TC l.TD
  ((l.x*l.x-l.x, l.y*l.y-l.y, l.Z-(l.u*l.x+l.v*(l.X+l.Y))),
   (l.TC-(l.u*l.X+1/2*I),l.TD-(l.u*l.Y-1/2*I),l.Ta-l.u*l.a),
   (l.Tb-l.u*l.b,
    l.X^2+2*(1/2)*l.x*l.TC-(1/2)^2*I-(l.Y-1/2*l.u*l.x),
    l.Y^2-2*(1/2)*l.x*l.TD-(1/2)^2*I-interp (l.X+1/2*l.u*l.x) (l.Y-1/2*l.u*l.x)))

def bottom (ρ τ c N : ℝ) (l : Lift ℝ) : T :=
  (l.L₁ ρ (tab₁ τ), l.k₁ ρ (tab₁ τ),
    ρ*(l.L₂ ρ τ (tab₂ τ) + N*l.x*l.y + l.J₀) + c*l.k₂ ρ τ (tab₁ τ) (tab₂ τ))

def rows (ρ τ c N u v : ℝ) (z : U) : B × T :=
  (top (decode u v z), bottom ρ τ c N (decode u v z))

theorem top_zero (l : Lift ℝ) : top l = 0 ↔ l.recover := by
  simp only [top, Prod.mk_eq_zero, sub_eq_zero, Lift.recover, Nine, and_assoc]

theorem rows_zero (ρ τ c N u v : ℝ) (z : U) :
    rows ρ τ c N u v z = 0 ↔ Twelve ρ τ c N (decode u v z) := by
  simp only [rows, Prod.mk_eq_zero, top_zero, bottom, Twelve]

set_option maxHeartbeats 1500000 in
theorem smooth_rows (ρ τ c N u v : ℝ) : Differentiable ℝ (rows ρ τ c N u v) := by
  unfold rows top bottom
  simp only [Lift.k₁, Lift.k₂, Lift.L₁, Lift.L₂, Lift.weighted, Lift.uG, Lift.lin,
    Lift.affine, Triple.eval, Lift.C, Lift.D, Lift.P, Lift.J₀, F₁, F₂, g, rhsH,
    Ustar, Vstar, Wstar, Xi, interp, decode]
  fun_prop

private theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)

private theorem quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b c : E) (hf : ∀ s, f s = a + s • b + s^2 • c) :
    HasDerivAt f b 0 := by
  rw [funext hf]
  have h : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
  simpa only [zero_smul, add_zero] using! (along a b).add (h.smul_const c)

def lin (u v x y C : ℝ) (r : B) : B :=
  let dx := r.1.1
  let dy := r.1.2.1
  let dZ := r.1.2.2
  let dTC := r.2.1.1
  let dTD := r.2.1.2.1
  let dTa := r.2.1.2.2
  let dTb := r.2.2.1
  let dX := r.2.2.2.1
  let dY := r.2.2.2.2
  let I := Xi u v dZ dTC dTD
  ((2*x*dx-dx, 2*y*dy-dy, dZ-(u*dx+v*(dX+dY))),
   (dTC-(u*dX+1/2*I),dTD-(u*dY-1/2*I),dTa),
   (dTb, 2*(C-1/2*u*x)*dX + 2*(1/2)*(dx*(u*C)+x*dTC) - (1/2)^2*I - (dY-1/2*u*dx),
     2*(C^2+1/2*u*x)*dY - 2*(1/2)*(dx*(u*C^2)+x*dTD) - (1/2)^2*I -
     (165/4096*(dX+1/2*u*dx)+155/512*(dY-1/2*u*dx))))

private theorem top_direction (ρ u v x y C a b P j : ℝ) (r : B) :
    let z := encode (lift ρ u v x y C (C^2) a b P j)
    HasDerivAt (fun s : ℝ => top (decode u v (z + s • (r,0)))) (lin u v x y C r) 0 := by
  intro z
  refine quadratic _ (top (decode u v z)) _ ((r.1.1^2,r.1.2.1^2,0),0,
     (0,r.2.2.2.1^2+r.1.1*r.2.1.1,r.2.2.2.2^2-r.1.1*r.2.1.2.1)) ?_
  intro s
  ext <;> simp only [z, lin, top, encode, decode, lift, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, Xi, interp] <;> ring

private theorem lin_kernel {u v x y C : ℝ} (hx : x*x=x) (hy : y*y=y)
    (hc : Center C) (r : B) (h : lin u v x y C r = 0) : r = 0 := by
  rcases r with ⟨⟨dx,dy,dZ⟩,⟨dTC,dTD,dTa⟩,dTb,dX,dY⟩
  simp only [lin, Prod.mk_eq_zero, sub_eq_zero] at h
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩,h7,h8,h9⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    nine_kernel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hc h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

private theorem rank_top (ρ τ c N u v x y C a b P j : ℝ) (hx : x*x=x) (hy : y*y=y)
    (hc : Center C) :
    let z := encode (lift ρ u v x y C (C^2) a b P j)
    let D := fderiv ℝ (rows ρ τ c N u v) z
    ∀ w : B, ∃ h : U, (D h).1 = w := by
  intro z D
  let M : B →ₗ[ℝ] B :=
    { toFun := fun r => (D (r,0)).1
      map_add' := by intro r s; simpa using congrArg Prod.fst (D.map_add (r,0) (s,0))
      map_smul' := by intro k r; simpa using congrArg Prod.fst (D.map_smul k (r,0)) }
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    have hd := ((smooth_rows ρ τ c N u v z).hasFDerivAt.fst).comp_hasDerivAt_of_eq
      (0:ℝ) (along z (r,0)) (by simp)
    have he : M r = lin u v x y C r :=
      hd.unique (top_direction ρ u v x y C a b P j r)
    exact lin_kernel hx hy hc r (he.symm.trans hr)
  intro w
  obtain ⟨r,hr⟩ := LinearMap.injective_iff_surjective.mp hinj w
  exact ⟨(r,0),hr⟩

private theorem combine (D : U →L[ℝ] (B × T)) (m : ℝ)
    (ht : ∀ w : B, ∃ h : U, (D h).1 = w)
    (hk : ∃ h : U, (D h).1 = 0 ∧ (D h).2.2.1 - m * (D h).2.1 ≠ 0)
    (hl : ∃ h : U, (D h).1 = 0 ∧ (D h).2.2.1 - m * (D h).2.1 = 0 ∧ (D h).2.1 ≠ 0)
    (hf : ∃ h : U, (D h).1 = 0 ∧ (D h).2.2.1 = 0 ∧ (D h).2.1 = 0 ∧ (D h).2.2.2 ≠ 0) :
    Function.Surjective D := by
  rintro ⟨w,x,y,z⟩
  obtain ⟨h₀,e₀⟩ := ht w
  obtain ⟨k,kt,ke⟩ := hk
  obtain ⟨l,lt,le,ln⟩ := hl
  obtain ⟨f,ft,fe,fl,fn⟩ := hf
  let c₁ := (y-m*x-((D h₀).2.2.1-m*(D h₀).2.1))/((D k).2.2.1-m*(D k).2.1)
  let h₁ := h₀ + c₁ • k
  have h₁₀ : (D h₁).1 = w := by simp [h₁,kt,e₀]
  have h₁₁ : (D h₁).2.2.1 - m*(D h₁).2.1 = y - m*x := by
    have eq : c₁ * ((D k).2.2.1-m*(D k).2.1) = _ := div_mul_cancel₀ _ ke
    simp [h₁]
    linear_combination eq
  let c₂ := (x-(D h₁).2.1)/(D l).2.1
  let h₂ := h₁ + c₂ • l
  have h₂₀ : (D h₂).1 = w := by simp [h₂,lt,h₁₀]
  have h₂₁ : (D h₂).2.1 = x := by simp [h₂,c₂,div_mul_cancel₀ _ ln]
  have h₂₂ : (D h₂).2.2.1 = y := by
    simp [h₂] at h₂₁ ⊢
    linear_combination h₁₁ + m*h₂₁ + c₂*le
  refine ⟨h₂ + ((z-(D h₂).2.2.2)/(D f).2.2.2) • f, ?_⟩
  apply Prod.ext
  · simp [ft,h₂₀]
  · ext <;> simp [fe,fl,h₂₁,h₂₂,div_mul_cancel₀ _ fn]

private theorem two_directions (ρ τ c N u v x y C a b P e k : ℝ)
    (hx : x*x=x) (hy : y*y=y) (hxy : x*y=0) (hc : Center C) :
    let z := encode (lift ρ u v x y C (C^2) a b P 0)
    let D := fderiv ℝ (rows ρ τ c N u v) z
    ∃ h : U, (D h).1 = 0 ∧
      (D h).2.2.1 - (ρ*u^2-m₁ τ*u) * (D h).2.1 = slope C τ u x ρ*k ∧
      (D h).2.1 = -(1+C^2)*e + 1/2*x*k := by
  intro z D
  let p := fun s : ℝ => encode (lift ρ u v x y C (C^2) a b (P+s*e) (s*k))
  have hp : z = p 0 := by simp [p,z]
  have hd : DifferentiableAt ℝ p 0 := by unfold p encode lift; fun_prop
  have hF := (smooth_rows ρ τ c N u v z).hasFDerivAt
  have ht := hF.fst.comp_hasDerivAt_of_eq 0 hd.hasDerivAt hp
  have hl := hF.snd.fst.comp_hasDerivAt_of_eq 0 hd.hasDerivAt hp
  have hk := hF.snd.snd.fst.comp_hasDerivAt_of_eq 0 hd.hasDerivAt hp
  refine ⟨deriv p 0,?_,?_,?_⟩
  · apply ht.unique
    have hEq : (fun s : ℝ => (rows ρ τ c N u v (p s)).1) = (fun _ => 0) := by
      funext s
      exact (top_zero _).mpr (lift_recover hx hy hc ρ u v a b (P+s*e) (s*k))
    change HasDerivAt (fun s : ℝ => (rows ρ τ c N u v (p s)).1) 0 0
    rw [hEq]
    exact hasDerivAt_const (0:ℝ) (0:B)
  · apply (hk.sub (hl.const_mul (ρ*u^2-m₁ τ*u))).unique
    change HasDerivAt (fun s => (rows ρ τ c N u v (p s)).2.2.1 -
      (ρ*u^2-m₁ τ*u) * (rows ρ τ c N u v (p s)).2.1) _ 0
    have he (s : ℝ) : (rows ρ τ c N u v (p s)).2.2.1 -
        (ρ*u^2-m₁ τ*u) * (rows ρ τ c N u v (p s)).2.1 = s * (slope C τ u x ρ*k) := by
      have h := slope_identity ρ τ u v x y C a b (P+s*e) (s*k) hx
      dsimp only at h
      rw [mul_assoc _ x y,hxy,mul_zero,add_zero,mul_left_comm] at h
      exact h
    simp_rw [he]
    simpa using! (hasDerivAt_id' (0:ℝ)).mul_const (slope C τ u x ρ*k)
  · apply hl.unique
    change HasDerivAt (fun s => (rows ρ τ c N u v (p s)).2.1) _ 0
    have he (s : ℝ) : (rows ρ τ c N u v (p s)).2.1 =
        G₁ (tab₁ τ) x y C (C^2) a b P + s * (-(1+C^2)*e+1/2*x*k) := by
      change (lift ρ u v x y C (C^2) a b (P+s*e) (s*k)).L₁ ρ (tab₁ τ) = _
      rw [L₁_identity _ _ _ _ _ _ _ _ _ _ _ hx,mul_assoc _ x y,hxy,mul_zero]
      unfold G₁
      ring
    simp_rw [he]
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (-(1+C^2)*e+1/2*x*k)).const_add
      (G₁ (tab₁ τ) x y C (C^2) a b P))

private theorem equations (d : Kind) (C τ t H : ℝ) (hc : Center C) :
    let a := A₁ d C t H
    let b := A₂ d C t H
    let P := planeP d C τ t H
    G₁ (tab₁ τ) (typeX d) (typeY d) C (C^2) a b P = 0 ∧
    G₂ (tab₂ τ) τ (typeX d) (typeY d) C (C^2) a b P =
      Oval.curve d C τ (t,H) / (1+C^2)^2 := by
  intro a b P
  have hψ := (simple_center hc).2.1
  have he : (1+C^2)*P = g (B₁ d C a b) (B₂ d C a b) + τ*πd d*(1+C^2)^2 := by
    unfold a b P planeP
    rw [projected_g,mul_div_cancel₀ _ hψ]
  unfold G₁ G₂ tab₁ tab₂
  rw [type_interp, type_interp, digit_eval _ _ hc, digit_eval _ _ hc]
  constructor
  · rw [he]
    unfold B₁ B₂ g
    ring
  · apply (eq_div_iff (pow_ne_zero 2 hψ)).mpr
    change _ = reduced d C τ a b
    unfold reduced w
    calc
      _ = ((1+C^2)*P)^2 + (1+C^2)^2 *
            (τ*B₁ d C a b - τ^2*(πd d)^2*(1+C^2)^2) := by unfold B₁; ring
      _ = _ := by rw [he]; ring

private theorem on_plane (d : Kind) (ρ τ c N u v C t H : ℝ)
    (hc : Center C) (hu : u^2+v^2=1) :
    rows ρ τ c N u v (encode (planeLift d C τ ρ u v t H)) =
      (0,0,0,(ρ*(1+c*u^2)/(1+C^2)^2)*Oval.curve d C τ (t,H)) := by
  have hx : (typeX d : ℝ)*typeX d=typeX d := by cases d <;> simp [typeX]
  have hy : (typeY d : ℝ)*typeY d=typeY d := by cases d <;> simp [typeY]
  have hxy : (typeX d : ℝ)*typeY d=0 := by cases d <;> simp [typeX,typeY]
  change (top (planeLift d C τ ρ u v t H), bottom ρ τ c N (planeLift d C τ ρ u v t H)) = _
  unfold planeLift
  rw [(top_zero _).mpr (lift_recover hx hy hc ρ u v _ _ _ 0)]
  have he := equations d C τ t H hc
  dsimp only at he
  unfold bottom
  rw [L₁_identity _ _ _ _ _ _ _ _ _ _ _ hx, k₁_identity,
      L₂_identity _ _ _ _ _ _ _ _ _ _ _ _ hx hy, k₂_identity, aux_zero hc hx hu,
      he.1, he.2]
  simp only [lift, mul_assoc _ (typeX d) (typeY d),hxy,mul_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,sub_zero, Prod.mk.injEq, true_and]
  ring

private theorem third_direction (d : Kind) (ρ τ c N u v C t H : ℝ)
    (hc : Center C) (hu : u^2+v^2=1) (hρ : 0 < ρ) (hs : 0 ≤ c)
    (hd : fderiv ℝ (Oval.curve d C τ) (t,H) ≠ 0) :
    let z := encode (planeLift d C τ ρ u v t H)
    let D := fderiv ℝ (rows ρ τ c N u v) z
    ∃ h : U, (D h).1 = 0 ∧ (D h).2.2.1 = 0 ∧ (D h).2.1 = 0 ∧ (D h).2.2.2 ≠ 0 := by
  intro z D
  obtain ⟨r,hr⟩ : ∃ r, fderiv ℝ (Oval.curve d C τ) (t,H) r ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  let y := fun s : ℝ => (t,H) + s • r
  let p := fun s : ℝ => encode (planeLift d C τ ρ u v (y s).1 (y s).2)
  let m := ρ*(1+c*u^2)/(1+C^2)^2
  have hm : m ≠ 0 := div_ne_zero (mul_ne_zero hρ.ne' (final_multiplier hs))
    (pow_ne_zero _ (simple_center hc).2.1)
  have hp : z = p 0 := by simp [p,z,y]
  have hp' : DifferentiableAt ℝ p 0 := by
    unfold p encode planeLift lift A₁ A₂ planeP K y
    fun_prop
  let q := fderiv ℝ (Oval.curve d C τ) (t,H) r
  have hq : HasDerivAt (fun s => Oval.curve d C τ (y s)) q 0 :=
    (((Oval.smooth_curve d C τ).differentiable (by decide) (t,H)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (along (t,H) r) (by simp [y]))
  have he : HasDerivAt (fun s => rows ρ τ c N u v (p s)) (0,0,0,m*q) 0 := by
    unfold p
    simp_rw [on_plane d ρ τ c N u v C _ _ hc hu]
    exact (hasDerivAt_const 0 (0:B)).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk
      ((hasDerivAt_const 0 (0:ℝ)).prodMk (hq.const_mul m)))
  have hD : D (deriv p 0) = (0,0,0,m*q) :=
    ((smooth_rows ρ τ c N u v z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hp'.hasDerivAt hp).unique he
  refine ⟨deriv p 0,?_⟩
  rw [hD]
  exact ⟨rfl,rfl,rfl,mul_ne_zero hm hr⟩

/-- At a regular point of the reduced plane curve, the twelve rows have
full rank in the thirteen non-clock coordinates. -/
theorem rank_plane (d : Kind) (ρ τ c N u v C t H : ℝ)
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ)
    (hρ : 0 < ρ) (hr : ρ ≤ 1/128) (hs : 0 ≤ c)
    (hd : fderiv ℝ (Oval.curve d C τ) (t,H) ≠ 0) :
    Function.Surjective (fderiv ℝ (rows ρ τ c N u v) (encode (planeLift d C τ ρ u v t H))) := by
  have hx : (typeX d : ℝ)*typeX d=typeX d := by cases d <;> simp [typeX]
  have hy : (typeY d : ℝ)*typeY d=typeY d := by cases d <;> simp [typeY]
  have hxy : (typeX d : ℝ)*typeY d=0 := by cases d <;> simp [typeX,typeY]
  have hZ : slope C τ u (typeX d) ρ ≠ 0 := by
    have h := slope_control hc hτ hu hx hρ.le hr
    linarith
  apply combine _ (ρ*u^2-m₁ τ*u)
  · exact rank_top ρ τ c N u v _ _ C (A₁ d C t H) (A₂ d C t H) (planeP d C τ t H) 0 hx hy hc
  · obtain ⟨h,ht,hk,_⟩ := two_directions ρ τ c N u v _ _ C (A₁ d C t H) (A₂ d C t H)
      (planeP d C τ t H) 0 1 hx hy hxy hc
    exact ⟨h,ht,fun hz => (mul_ne_zero hZ one_ne_zero) (hk.symm.trans hz)⟩
  · obtain ⟨h,ht,hk,hl⟩ := two_directions ρ τ c N u v _ _ C (A₁ d C t H) (A₂ d C t H)
      (planeP d C τ t H) 1 0 hx hy hxy hc
    have hn : -(1+C^2)*1 + 1/2*typeX d*(0:ℝ) ≠ 0 := by
      rw [mul_zero,add_zero,mul_one]
      exact neg_ne_zero.mpr (simple_center hc).2.1
    exact ⟨h,ht,hk.trans (mul_zero _), fun hz => hn (hl.symm.trans hz)⟩
  · exact third_direction d ρ τ c N u v C t H hc hu hρ hs hd

/-- Rank assertion for the initial twelve equations at every normalized
zero on the unit clock circle. The two K rows are scaled as in Twelve. -/
theorem rank (ρ τ c N u v : ℝ) (z : U) (hu : u^2+v^2=1)
    (hτ : 0 < τ) (ht : τ ≤ 1/1073741824) (hρ : 0 < ρ)
    (hr : ρ ≤ 1/128) (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N)
    (hz : rows ρ τ c N u v z = 0) :
    Function.Surjective (fderiv ℝ (rows ρ τ c N u v) z) := by
  obtain ⟨d,C,t,H,hc,he,hz'⟩ :=
    (plane_classification (decode u v z) ρ τ c N hu hτ.le (by linarith)
      hρ hr hs hs' hN).mp ((rows_zero _ _ _ _ _ _ _).mp hz)
  have hpoint : z = encode (planeLift d C τ ρ u v t H) := congrArg encode hz'
  have hsign : (t,H) = (0 : Oval.Plane) ∨ 0 < C*H := by
    rcases plane_sign d hc hτ ht he with ⟨rfl,rfl⟩|h
    · exact Or.inl rfl
    · exact Or.inr h
  rw [hpoint]
  exact rank_plane d ρ τ c N u v C t H hc hu hτ.le hρ hr hs
    (Oval.regular d hc hτ (t,H) he hsign)

#print axioms rank

end Starting.Rank
