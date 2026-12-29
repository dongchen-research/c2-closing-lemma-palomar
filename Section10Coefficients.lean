module

public import Section10Projection

@[expose] public section
/-! Instantiate the coefficient field and the 12 by 22 generic projection
for the clock and exceptional columns. -/
namespace Closing.Analytic.Polar
open Matrix
variable {K L : Type*} [Field K] [Field L]

def index₀ (i : Fin 6) : Fin 12 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def coords22 : Result L →ₗ[L] (Fin 22 → L) where
  toFun x := ![x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2.1,x.1.2.2.2.2.1,x.1.2.2.2.2.2.1,x.1.2.2.2.2.2.2.1,x.1.2.2.2.2.2.2.2.1,x.1.2.2.2.2.2.2.2.2.1,x.1.2.2.2.2.2.2.2.2.2.1,x.1.2.2.2.2.2.2.2.2.2.2.1,x.1.2.2.2.2.2.2.2.2.2.2.2,
    x.2.1.1,x.2.1.2.1,x.2.1.2.2.1,x.2.1.2.2.2,
    x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2]
  map_add' := by intro x y; funext i; fin_cases i <;> rfl
  map_smul' := by intro t x; funext i; fin_cases i <;> rfl

theorem coords22_inj : Function.Injective (coords22 (L := L)) := by
  rintro ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l⟩,⟨m,n,o,p⟩,⟨q,r,s,t,u,v⟩⟩
    ⟨⟨A,B,C,D,E,F,G,H,I,J,K',L'⟩,⟨M,N,O,P⟩,⟨Q,R,S,T,U,V⟩⟩ he
  simp only [Prod.mk.injEq]
  exact ⟨⟨congrFun he 0,congrFun he 1,congrFun he 2,congrFun he 3,congrFun he 4,congrFun he 5,congrFun he 6,congrFun he 7,congrFun he 8,congrFun he 9,congrFun he 10,congrFun he 11⟩,
    ⟨congrFun he 12,congrFun he 13,congrFun he 14,congrFun he 15⟩,
    ⟨congrFun he 16,congrFun he 17,congrFun he 18,congrFun he 19,congrFun he 20,congrFun he 21⟩⟩

def extendResult (φ : K →+* L) (x : Result K) : Result L :=
  ((φ x.1.1,φ x.1.2.1,φ x.1.2.2.1,φ x.1.2.2.2.1,φ x.1.2.2.2.2.1,φ x.1.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.2.2.2.2.1,φ x.1.2.2.2.2.2.2.2.2.2.2.2),
   (φ x.2.1.1,φ x.2.1.2.1,φ x.2.1.2.2.1,φ x.2.1.2.2.2),
   (φ x.2.2.1,φ x.2.2.2.1,φ x.2.2.2.2.1,φ x.2.2.2.2.2.1,φ x.2.2.2.2.2.2.1,φ x.2.2.2.2.2.2.2))

def extendContact (φ : K →+* L) (p : Contact K) : Contact L :=
  ⟨φ p.δ,φ p.ν,φ p.x,φ p.y,φ p.c,φ p.d,φ p.a,φ p.b,φ p.P⟩

def extendRow (φ : K →+* L) (g : Row K) : Row L :=
  ⟨φ g.i,φ g.j,φ g.w,φ g.α,φ g.β,φ g.γ⟩

def extendBase (φ : K →+* L) (b : Base K) : Base L :=
  ⟨φ b.α,φ b.β,φ b.γ,φ b.ax,φ b.bx,φ b.cx⟩

theorem extend_coords (φ : K →+* L) (x : Result K) (i : Fin 22) :
    coords22 (extendResult φ x) i = φ (coords22 x i) := by
  fin_cases i <;> rfl

theorem extend_add (φ : K →+* L) (x y : Result K) :
    extendResult φ (x+y) = extendResult φ x + extendResult φ y := by
  simp only [extendResult,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]

theorem extend_smul (φ : K →+* L) (x : Result K) (t : K) :
    extendResult φ (t • x) = φ t • extendResult φ x := by
  apply coords22_inj
  funext i
  rw [extend_coords,map_smul,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,extend_coords]

set_option maxHeartbeats 2000000 in
theorem extend_mode (φ : K →+* L) (p : Contact K) (g f : Row K) (b c : Base K)
    (a₀ a₁ a₂ r s : K) :
    mode (extendContact φ p) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) (φ r) (φ s) =
    extendResult φ (mode p g f b c a₀ a₁ a₂ r s) := by
  dsimp only [mode,derivative,output,diff,line,tangent,aux,Wa,V,Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,extendContact,extendRow,extendBase,
    extendResult]
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_div₀,map_zero,map_one,map_ofNat]

theorem extend_emit (φ : K →+* L) (b c : Base K) (δ ν a d e f : K) :
    emitLinear (φ δ) (φ ν) (extendBase φ b) (extendBase φ c) (φ a,φ d,φ e,φ f) =
    extendResult φ (emitLinear δ ν b c (a,d,e,f)) := by
  change emit _ _ _ _ _ = extendResult _ (emit _ _ _ _ _)
  dsimp only [emit,extendBase,extendResult]
  simp only [map_sub,map_neg,map_mul,map_pow,map_zero,map_ofNat]

theorem extend_columns (φ : K →+* L) (b c : Base K) (δ ν : K) (B C : Result K)
    (j : Fin 6) :
    sixColumns (extendBase φ b) (extendBase φ c) (φ δ) (φ ν)
      (extendResult φ B) (extendResult φ C) (Pi.single j 1) =
    extendResult φ (sixColumns b c δ ν B C (Pi.single j 1)) := by
  have h (i : Fin 6) : (Pi.single j 1 : Fin 6 → L) i = φ ((Pi.single j 1 : Fin 6 → K) i) := by
    by_cases hi : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne hi]
  dsimp only [sixColumns,LinearMap.coe_mk,AddHom.coe_mk]
  rw [extend_add,extend_add,extend_smul,extend_smul]
  simp only [h,extend_emit]

#print axioms coords22_inj
#print axioms extend_mode
#print axioms extend_columns

def project12 (P : Matrix (Fin 12) (Fin 22) L) :
    Result L →ₗ[L] Fin 12 → L := P.mulVecLin.comp coords22

variable [Algebra K L]

/-- Taking the first six rows of an algebraically independent projection
gives generic injectivity on the six columns with no assumption on the
coefficient field other than the one in the statement. -/
theorem projection_pair (P : Matrix (Fin 12) (Fin 22) L)
    (hp : AlgebraicIndependent K (fun t : Fin 12 × Fin 22 => P t.1 t.2))
    (b c : Base K) (δ ν : K) (B C : Result K)
    (htwo : (2:L) ≠ 0) (hδ : δ ≠ 0)
    {r s : L} (hs : s ≠ 0)
    (hB : slots (extendResult (algebraMap K L) B) = (2,0))
    (hC : slots (extendResult (algebraMap K L) C) = (2*r,2*s)) :
    let φ := algebraMap K L
    Set.InjOn (project12 P) (pairSpace (extendBase φ b) (extendBase φ c) (φ δ) (φ ν)
      (extendResult φ B) (extendResult φ C)) := by
  intro φ
  have hδ' : φ δ ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr hδ
  let i : Fin 6 × Fin 22 → Fin 12 × Fin 22 := fun t => (index₀ t.1,t.2)
  have hi : Function.Injective i := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have h₁ := congrArg (fun z : Fin 12 × Fin 22 => z.1.val) he
    have h₂ := congrArg (fun z : Fin 12 × Fin 22 => z.2) he
    exact Prod.ext (Fin.ext h₁) h₂
  have hA := hp.comp i hi
  let A : Matrix (Fin 6) (Fin 22) L := P.submatrix index₀ id
  refine generic_pair (extendBase φ b) (extendBase φ c) htwo hδ' hs hB hC
    coords22 coords22_inj (project12 P) (fun z k => z (index₀ k)) A hA ?_ ?_
  · intro m n
    rw [extend_columns,extend_coords]
    exact Set.mem_range_self _
  · intro x
    rfl

/-- Apply the preceding result to the actual exceptional columns for
types zero and two, or zero and one. -/
theorem projection_modes (P : Matrix (Fin 12) (Fin 22) L)
    (hp : AlgebraicIndependent K (fun t : Fin 12 × Fin 22 => P t.1 t.2))
    (p q : Contact K) (g f : Row K) (b c : Base K) (a₀ a₁ a₂ r s : K)
    (htwo : (2:L) ≠ 0) (hδ : p.δ ≠ 0) (hs : s ≠ 0) :
    let φ := algebraMap K L
    let B := mode (extendContact φ p) (extendRow φ g) (extendRow φ f)
        (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) 1 0
    let C := mode (extendContact φ q) (extendRow φ g) (extendRow φ f)
        (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) (φ r) (φ s)
    Set.InjOn (project12 P) (pairSpace (extendBase φ b) (extendBase φ c)
      (φ p.δ) (φ p.ν) B C) := by
  intro φ B C
  have eB : B = extendResult φ (mode p g f b c a₀ a₁ a₂ 1 0) := by
    rw [←extend_mode,map_one,map_zero]
  have eC : C = extendResult φ (mode q g f b c a₀ a₁ a₂ r s) :=
    extend_mode φ q g f b c a₀ a₁ a₂ r s
  rw [eB,eC]
  have hs' : φ s ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr hs
  apply projection_pair P hp b c _ _ _ _ htwo hδ (r := φ r) hs'
  · rw [←eB]
    simp [B,mode_slots]
  · rw [←eC]
    exact mode_slots _ _ _ _ _ _ _ _ _ _

#print axioms projection_pair
#print axioms projection_modes

/-- A common affine output of the projected v coefficients forces
the four affine relations of §10.4. Here every coefficient of Q is
defined in K while the variations and outputs belong to L. -/
theorem concrete_affine {I : Type*} (P : Matrix (Fin 12) (Fin 22) L)
    (hp : AlgebraicIndependent K (fun t : Fin 12 × Fin 22 => P t.1 t.2))
    (g f : Row K) (b c : Base K) (a₀ a₁ a₂ δ ν : K)
    (htwo : (2:L) ≠ 0) (hδ : δ ≠ 0)
    (q : I → Contact K) (d : I → Lift L)
    (hd : ∀ k, (q k).δ=δ) (hn : ∀ k, (q k).ν=ν)
    (i j : I) (hne : (q j).c+(q j).d ≠ (q i).c+(q i).d)
    (α β : Fin 12 → L) :
    let φ := algebraMap K L
    let q' : I → Contact L := fun k => extendContact φ (q k)
    (∀ k, project12 P (derivative (q' k) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) 0 0 1 (d k)) =
      α + ((q' k).c+(q' k).d) • β) →
    ∃ a z : Four L, ∀ k, four (φ δ) (φ a₁) (φ a₂) ((q' k).c+(q' k).d) (d k) =
      a + ((q' k).c+(q' k).d) • z := by
  intro φ q' h
  have hi := projection_modes P hp (q i) (q j) g f b c a₀ a₁ a₂ 0 1
    htwo (by rw [hd]; exact hδ) one_ne_zero
  dsimp only at hi
  rw [hd,hn] at hi
  have hm := projected_emit_injective _ _ _ _ _ _ _ hi
  have he : (q' j).c+(q' j).d ≠ (q' i).c+(q' i).d := by
    dsimp only [q',extendContact]
    rw [←map_add,←map_add]
    exact fun eq => hne (φ.injective eq)
  exact four_affine _ _ _ _ _ _ _ _ _ _ hm htwo
    ((map_ne_zero_iff _ φ.injective).mpr hδ) q' d
    (fun k => congrArg φ (hd k)) (fun k => congrArg φ (hn k)) i j he α β h

#print axioms concrete_affine

/-- No v mode remains when the three types have the same prescribed
v coefficient of J. Here the genericity condition is on the actual
12 × 22 projection, without any separate injectivity hypothesis. -/
theorem concrete_eliminate (P : Matrix (Fin 12) (Fin 22) L)
    (hp : AlgebraicIndependent K (fun t : Fin 12 × Fin 22 => P t.1 t.2))
    (g f : Row K) (b c : Base K) (a₀ a₁ a₂ r : K)
    (p₀ p₁ p₂ : Contact K)
    (htwo : (2:L) ≠ 0) (hδ : p₀.δ ≠ 0) (hr : r ≠ 0)
    (hd₁ : p₁.δ = p₀.δ) (hd₂ : p₂.δ = p₀.δ)
    (hn₁ : p₁.ν = p₀.ν) (hn₂ : p₂.ν = p₀.ν)
    (d₀ d₁ d₂ : Lift L) (k₀ k₁ k₂ : L) (w : Fin 12 → L) :
    let φ := algebraMap K L
    let T := fun p => derivative (extendContact φ p) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) 0 0 1
    let B := fun p => mode (extendContact φ p) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂)
    w = project12 P (T p₀ d₀) + k₀ • project12 P (B p₀ 1 0) →
    w = project12 P (T p₁ d₁) + k₁ • project12 P (B p₁ (φ r) (φ r)) →
    w = project12 P (T p₂ d₂) + k₂ • project12 P (B p₂ 0 1) →
    k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 := by
  intro φ T B e₀ e₁ e₂
  have hi₁ := projection_modes P hp p₀ p₁ g f b c a₀ a₁ a₂ r r htwo hδ hr
  have hi₂ := projection_modes P hp p₀ p₂ g f b c a₀ a₁ a₂ 0 1 htwo hδ one_ne_zero
  dsimp only at hi₂
  rw [map_zero,map_one] at hi₂
  exact eliminate_modes (extendRow φ g) (extendRow φ f) (extendBase φ b) (extendBase φ c)
    (φ p₀.δ) (φ p₀.ν) (φ a₀) (φ a₁) (φ a₂) (φ r) htwo
    ((map_ne_zero_iff _ φ.injective).mpr hr)
    (extendContact φ p₀) (extendContact φ p₁) (extendContact φ p₂) (project12 P) w
    d₀ d₁ d₂ k₀ k₁ k₂ rfl (congrArg φ hd₁) (congrArg φ hd₂)
    rfl (congrArg φ hn₁) (congrArg φ hn₂) hi₂ hi₁ e₀ e₁ e₂

#print axioms concrete_eliminate
end Closing.Analytic.Polar
