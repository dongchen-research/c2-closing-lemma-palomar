module

public import Adapt
public import Section10Direction
public import Section10Coefficients

@[expose] public section
/-! A fixed twelve-dimensional parametrization of the image of the
unprojected partial derivative, at every point of the projective conic.
The extra coordinate represents h d − u a in the two tangent slots. -/
namespace Closing.Analytic.Polar
variable {L : Type*} [Field L]
variable (p : Contact L) (g f : Row L) (b c : Base L)

theorem derivative_coords_zero (a₀ a₁ a₂ r s h u v : L) :
    derivative p g f b c a₀ a₁ a₂ h u v (coords r s 0 0 0) = 0 := by
  have hmix := derivative_mix p g f b c a₀ a₁ a₂ h u v
    (coords r s 0 0 0) (coords r s 0 0 0) 1
  rw [←coords_mix,one_smul,one_smul,zero_add] at hmix
  exact (add_left_cancel (hmix.symm.trans (add_zero _).symm))

def reduced (a₀ a₁ a₂ r s h u v : L) : (Option (Fin 11) → L) →ₗ[L] Result L where
  toFun w := derivative p g f b c a₀ a₁ a₂ h u v (coords r s (w ∘ some) 0 0) +
    w none • mode p g f b c a₀ a₁ a₂ r s
  map_add' := by
    intro x y
    have e : coords r s ((x+y) ∘ some) 0 0 =
        mix (coords r s (x ∘ some) 0 0) (coords r s (y ∘ some) 0 0) 1 := by
      rw [←coords_mix,one_smul]
      rfl
    rw [e,derivative_mix,one_smul,Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro t x
    have e : coords r s ((t • x) ∘ some) 0 0 =
        mix (coords r s 0 0 0) (coords r s (x ∘ some) 0 0) t :=
      coords_mix_zero _ _ _ _
    rw [e,derivative_mix,derivative_coords_zero,zero_add,Pi.smul_apply,
      smul_eq_mul,mul_smul,RingHom.id_apply,smul_add]

theorem reduced_apply (a₀ a₁ a₂ r s h u v : L) (w : Option (Fin 11) → L) :
    reduced p g f b c a₀ a₁ a₂ r s h u v w =
      derivative p g f b c a₀ a₁ a₂ h u v (coords r s (w ∘ some) 0 0) +
      w none • mode p g f b c a₀ a₁ a₂ r s := rfl

theorem derivative_coords {τ : L} (sh : Shape p g f τ) (a₀ a₁ a₂ h u v : L)
    (x : Base11 L) (a d : L) :
    derivative p g f b c a₀ a₁ a₂ h u v (coords sh.r sh.s x a d) =
      reduced p g f b c a₀ a₁ a₂ sh.r sh.s h u v (Option.elim · (h*d-u*a) x) := by
  have hm := mode_identities p g f b c sh a₀ a₁ a₂ 1 h u v
  simp only [one_mul] at hm
  rw [coords_tangents,derivative_mix,derivative_mix,hm.1,hm.2,reduced_apply]
  change _ = derivative p g f b c a₀ a₁ a₂ h u v (coords sh.r sh.s x 0 0) +
      (h*d-u*a) • mode p g f b c a₀ a₁ a₂ sh.r sh.s
  rw [smul_smul,smul_smul,mul_neg,mul_comm a u,mul_comm d h,neg_smul,sub_smul]
  abel

theorem mode_onto {h u : L} (hu : h ≠ 0 ∨ u ≠ 0) (w : Option (Fin 11) → L) :
    ∃ x : Base11 L, ∃ a d : L, (Option.elim · (h*d-u*a) x) = w := by
  refine ⟨w ∘ some,?_⟩
  rcases hu with hh|hu
  · refine ⟨0,w none/h,?_⟩
    funext i
    cases i
    · rw [Option.elim_none,mul_zero,sub_zero,mul_div_cancel₀ _ hh]
    · rfl
  · refine ⟨-(w none/u),0,?_⟩
    funext i
    cases i
    · rw [Option.elim_none,mul_zero,mul_neg,mul_div_cancel₀ _ hu,zero_sub,neg_neg]
    · rfl

theorem reduced_range {τ : L} (sh : Shape p g f τ) (a₀ a₁ a₂ h u v : L)
    (hu : h ≠ 0 ∨ u ≠ 0) (hne : sh.r^2+sh.s^2 ≠ 0) :
    Set.range (reduced p g f b c a₀ a₁ a₂ sh.r sh.s h u v) =
      Set.range (derivative p g f b c a₀ a₁ a₂ h u v) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    obtain ⟨x,a,d,rfl⟩ := mode_onto hu w
    exact ⟨coords sh.r sh.s x a d,derivative_coords p g f b c sh a₀ a₁ a₂ h u v x a d⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨x,a,d,rfl⟩ := coords_onto _ _ hne z
    exact ⟨_,(derivative_coords p g f b c sh a₀ a₁ a₂ h u v x a d).symm⟩

theorem reduced_injective_of_kernel {τ : L} (sh : Shape p g f τ) (a₀ a₁ a₂ h u v : L)
    (hu : h ≠ 0 ∨ u ≠ 0) (hne : sh.r^2+sh.s^2 ≠ 0)
    (hk : ∀ z, derivative p g f b c a₀ a₁ a₂ h u v z = 0 →
      ∃ t, z = tangent h u sh.r sh.s t) :
    Function.Injective (reduced p g f b c a₀ a₁ a₂ sh.r sh.s h u v) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  obtain ⟨x,a,d,rfl⟩ := mode_onto hu w
  rw [←derivative_coords] at hw
  obtain ⟨t,ht⟩ := hk _ hw
  obtain ⟨rfl,rfl,rfl⟩ := coords_tangent hne ht
  funext i
  cases i
  · rw [Option.elim_none,Pi.zero_apply]
    ring
  · rfl

theorem scale_derivative (a₀ a₁ a₂ h u v t : L) (z : Lift L) :
    derivative p g f b c a₀ a₁ a₂ (t*h) (t*u) (t*v) z =
      t • derivative p g f b c a₀ a₁ a₂ h u v z := by
  rw [clock_linear,clock_linear p g f b c a₀ a₁ a₂ h u v]
  simp only [mul_smul,smul_add]

theorem scale_tangent (h u r s e : L) (t : L) (ht : t ≠ 0) :
    tangent (t*h) (t*u) r s (e/t) = tangent h u r s e := by
  simp only [tangent,Lift.mk.injEq,true_and,and_true]
  repeat' apply And.intro
  all_goals field_simp

variable {K : Type*} [Field K] [Algebra K L]
theorem scaled_kernel (htwo : (2:L) ≠ 0) (a : Generic K p g f) (sh : Shape p g f a.τ)
    (a₀ a₁ a₂ h u v : L) (hu : h ≠ 0 ∨ u ≠ 0)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0) (hδ : p.δ ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0)
    (z : Lift L) :
    derivative p g f b c a₀ a₁ a₂ h u v z = 0 ↔ ∃ t, z = tangent h u sh.r sh.s t := by
  constructor
  · intro hz
    by_cases hh : h = 0
    · subst h
      have hun := hu.resolve_left (not_not.mpr rfl)
      have hnx : 1-2*p.x ≠ 0 := by rw [←neg_sub]; exact neg_ne_zero.mpr hx
      have hscale := scale_derivative p g f b c a₀ a₁ a₂ 0 1 (v/u) u z
      rw [mul_zero,mul_one,mul_div_cancel₀ _ hun,hz] at hscale
      have hnorm := (smul_eq_zero_iff_right hun).mp hscale.symm
      obtain ⟨e,rfl⟩ := (concrete_kernel_infinite p g f b c htwo a sh a₀ a₁ a₂
        (v/u) z hnx hδ hd hsimple).mp hnorm
      refine ⟨e/u,?_⟩
      simpa only [mul_zero,mul_one] using (scale_tangent 0 1 sh.r sh.s e u hun).symm
    · have hscale := scale_derivative p g f b c a₀ a₁ a₂ 1 (u/h) (v/h) h z
      rw [mul_one,mul_div_cancel₀ _ hh,mul_div_cancel₀ _ hh,hz] at hscale
      have hnorm := (smul_eq_zero_iff_right hh).mp hscale.symm
      obtain ⟨e,rfl⟩ := (concrete_kernel_finite p g f b c htwo a sh a₀ a₁ a₂
        (u/h) (v/h) z hx hy hd hsimple).mp hnorm
      refine ⟨e/h,?_⟩
      simpa only [mul_one,mul_div_cancel₀ _ hh] using
        (scale_tangent 1 (u/h) sh.r sh.s e h hh).symm
  · rintro ⟨e,rfl⟩
    exact concrete_all_tangents p g f b c sh a₀ a₁ a₂ h u v e

theorem reduced_injective (htwo : (2:L) ≠ 0) (a : Generic K p g f) (sh : Shape p g f a.τ)
    (a₀ a₁ a₂ h u v : L) (hu : h ≠ 0 ∨ u ≠ 0) (hne : sh.r^2+sh.s^2 ≠ 0)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0) (hδ : p.δ ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0) :
    Function.Injective (reduced p g f b c a₀ a₁ a₂ sh.r sh.s h u v) :=
  reduced_injective_of_kernel p g f b c sh a₀ a₁ a₂ h u v hu hne
    (fun z => (scaled_kernel p g f b c htwo a sh a₀ a₁ a₂ h u v hu hx hy hδ hd hsimple z).mp)

#print axioms derivative_coords
#print axioms reduced_range
#print axioms reduced_injective

section Fields
omit [Algebra K L]

def extendLift (φ : K →+* L) (x : Lift K) : Lift L :=
  ⟨φ x.x,φ x.y,φ x.X,φ x.Y,φ x.a,φ x.b,φ x.R,φ x.Z,φ x.C,φ x.D,φ x.l,φ x.n,φ x.T⟩

set_option maxHeartbeats 2000000 in
theorem extend_derivative (φ : K →+* L) (q : Contact K) (g f : Row K) (b c : Base K)
    (a₀ a₁ a₂ h u v : K) (x : Lift K) :
    derivative (extendContact φ q) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) (φ h) (φ u) (φ v)
      (extendLift φ x) =
    extendResult φ (derivative q g f b c a₀ a₁ a₂ h u v x) := by
  dsimp only [derivative,output,diff,line,aux,Wa,V,Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,extendContact,extendRow,extendBase,
    extendResult,extendLift]
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_div₀,map_one,map_ofNat]

theorem extend_adapt (φ : K →+* L) (r s : K) (x : Base11 K) (a d : K) :
    coords (φ r) (φ s) (φ ∘ x) (φ a) (φ d) =
      extendLift φ (coords r s x a d) := by
  simp only [coords,extendLift,Function.comp_apply,map_mul,map_add,map_sub]

theorem extend_reduced (φ : K →+* L) (q : Contact K) (g f : Row K) (b c : Base K)
    (a₀ a₁ a₂ r s h u v : K) (w : Option (Fin 11) → K) :
    reduced (extendContact φ q) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) (φ r) (φ s)
      (φ h) (φ u) (φ v) (φ ∘ w) =
    extendResult φ (reduced q g f b c a₀ a₁ a₂ r s h u v w) := by
  have he := extend_adapt φ r s (w ∘ some) 0 0
  rw [map_zero] at he
  rw [reduced_apply,reduced_apply,extend_add,extend_smul,extend_mode]
  rw [←Function.comp_assoc] at he
  rw [he,extend_derivative]
  rfl

theorem extend_reduced_columns (φ : K →+* L) (q : Contact K) (g f : Row K) (b c : Base K)
    (a₀ a₁ a₂ r s h u v : K) (j : Option (Fin 11)) :
    reduced (extendContact φ q) (extendRow φ g) (extendRow φ f)
      (extendBase φ b) (extendBase φ c) (φ a₀) (φ a₁) (φ a₂) (φ r) (φ s)
      (φ h) (φ u) (φ v) (Pi.single j 1) =
    extendResult φ (reduced q g f b c a₀ a₁ a₂ r s h u v (Pi.single j 1)) := by
  rw [←extend_reduced]
  congr 1
  funext i
  simp only [Function.comp_apply]
  by_cases hi : i = j
  · subst i; simp
  · simp [Pi.single_eq_of_ne hi]

#print axioms extend_derivative
#print axioms extend_reduced
#print axioms extend_reduced_columns
end Fields
end Closing.Analytic.Polar
