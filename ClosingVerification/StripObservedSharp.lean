module

public import ClosingVerification.StripObserved

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Sharp observed coordinates before construction of the next link.
The signed common translation is kept in the reading. Only the remaining
residual is divided by the width of a link interval. -/
noncomputable section
namespace Closing.StripObserved
open Filter Topology Function Carry Filtration CarryTrace DigitsReal StripOrbit
set_option maxHeartbeats 1500000

section Sharp
variable {Δ s A C x y U V : ℝ} {d : Switch.Data Δ}

def SharpGate (d : Switch.Data Δ) (s ε U V : ℝ) (a : Visit) (k : ℕ) (x y : ℝ) : Prop :=
  ∃ P : Concrete.V,
    Filtration.Gate ε (a.1-k) P.1 ∧ Filtration.Gate ε (a.2-k) ‖P.2.1‖ ∧
    ‖Global.equations d P‖ ≤ ε*(1+‖P‖+‖P‖^2) ∧
    (a.1 = k → a.2 = k →
      (∃ z : Angular.Direction, ‖P.2.1 - (WithLp.toLp 2 z.val : Concrete.Z)‖ ≤ ε) ∧
      ‖(x-s^5*U,y-s^5*V) - Closing.Gate.read (s^4) P‖ ≤ ε)

def LowError (s C U V : ℝ) (j : Fin 3) (e : Fin 4) (z : Oval.Plane)
    (a b : ℝ) : Prop :=
  |a-((1-s^4)*(digit e+z.1)+s*U/width j.castSucc)| ≤ C*s^5 ∧
  |b-((1-s^4)*(digit e+z.1+z.2/width j.succ)+s*V/width j.succ)| ≤ C*s^5

def LowAt (d : Switch.Data Δ) (s C U V x y : ℝ) : Prop :=
  ∃ j e, ∃ z ∈ Oval.component d.τ (j,e), ∃ a b : ℝ,
    x = cell (s^4) j.castSucc a ∧ y = cell (s^4) j.succ b ∧ LowError s C U V j e z a b

theorem low_of_error (hs : 0 < s) {j : Fin 3} {e : Fin 4} {z : Oval.Plane}
    (hz : z ∈ Oval.component d.τ (j,e))
    (he : ‖(x-s^5*U,y-s^5*V) - Closing.Gate.model (s^4) j e z‖ ≤ C*s^9) :
    LowAt d s C U V x y := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) (by positivity : 0 < s^9)
  let w (i : Fin 4) (t : ℝ) := (t-(1-s^4)*digit i)/(s^4*width i)
  have hw (i : Fin 4) : 0 < width i := zero_lt_one.trans_le (wid i).1
  have hcell (i : Fin 4) (t : ℝ) : t = cell (s^4) i (w i t) := by
    unfold cell w
    rw [mul_div_cancel₀ _ (mul_pos (pow_pos hs 4) (hw i)).ne',add_sub_cancel]
  have bound (i : Fin 4) (t u : ℝ) (h : |(s^4*width i)*(t-u)| ≤ C*s^9) :
      |t-u| ≤ C*s^5 := by
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hs 4) (hw i))
    rw [abs_mul,abs_of_pos (mul_pos (pow_pos hs 4) (hw i))] at h
    refine h.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (wid i).1 (show 0 ≤ C*s^9 by positivity)]
  rw [Prod.norm_def] at he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Closing.Gate.model] at h₁ h₂
  refine ⟨j,e,z,hz,_,_,hcell j.castSucc x,hcell j.succ y,?_,?_⟩
  · apply bound j.castSucc
    convert h₁ using 2
    unfold w
    have := hw j.castSucc
    field_simp
    ring
  · apply bound j.succ
    convert h₂ using 2
    unfold w
    have := hw j.succ
    field_simp
    ring


/-- The same residual tolerance serves the length test and the oval
estimate, with a constant independent of the scale and the shifts. -/
theorem sharp_tolerance (d : Switch.Data Δ) :
    ∃ η L : ℝ, 0 < η ∧ 1 ≤ L ∧ ∀ {s A U V : ℝ}, 0 < s → s^4 ≤ 1/1024 →
    0 < A → A*s^9 ≤ η → ∀ {a : Visit} {k : ℕ} {x y : ℝ},
    k ≤ a.1 → k ≤ a.2 → high k a = false → SharpGate d s (A*s^9) U V a k x y →
    a.1 = k ∧ a.2 = k ∧ LowAt d s (L*A) U V x y := by
  have hcont := (Angular.Sample.smooth_quad d.B d.e).continuous
  obtain ⟨η,R,hη,hR,habs⟩ := Closing.Gate.absorb d.geom hcont zero_le_one
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom hcont (isCompact_closedBall (0:Concrete.V) R)
  obtain ⟨C,hC,hrd⟩ := Closing.Gate.reading_bound d.geom hR
  let M := 1+R+R^2
  have hR0 := zero_lt_one.trans_le hR
  have hC0 := zero_lt_one.trans_le hC
  have hm : 1 ≤ M := by unfold M; linarith [sq_nonneg R]
  have hm' := zero_lt_one.trans_le hm
  let t := min η (min 1 (min (δ/M) (1/(2*C*M))))
  have hd := hδ.1
  have hp : 0 < t := by unfold t; positivity
  have ht : t ≤ η ∧ t ≤ 1 ∧ t ≤ δ/M ∧ t ≤ 1/(2*C*M) := by
    have he : t ≤ min η (min 1 (min (δ/M) (1/(2*C*M)))) := le_rfl
    simpa only [le_min_iff] using he
  refine ⟨t,1+C*M,hp,by linarith [mul_pos hC0 hm'],?_⟩
  intro s A U V hs hs' hA ht' a k x y hn hm₂ hshort h
  obtain ⟨P,hy,hz,hg,hread⟩ := h
  have h1 := ht'.trans ht.2.1
  have h2 := ht'.trans ht.1
  have hnP := norm_nonneg P
  have hP : ‖P‖ ≤ R := by
    have hz' := gate_norm h1 hz
    rw [abs_of_nonneg (norm_nonneg _)] at hz'
    apply habs P (gate_norm h1 hy) hz'
    refine hg.trans ?_
    rw [mul_add (A*s^9) (1+‖P‖) _]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  have he : ‖Global.equations d P‖ ≤ A*s^9*M := by
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add (add_le_add le_rfl hP) (pow_le_pow_left₀ hnP hP _)
  have hm₁ : A*s^9 ≤ A*s^9*M := le_mul_of_one_le_right (by positivity) hm
  have hle : A*s^9*M ≤ δ :=
    (le_div_iff₀ hm').mp (ht'.trans ht.2.2.1)
  have heq := Closing.Gate.equal_lengths (p := P) hδ
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hP)
    (he.trans hle) (gate_relax (hm₁.trans hle) hy) (gate_relax (hm₁.trans hle) hz)
    (by simp only [high,decide_eq_false_iff_not] at hshort; omega)
  have hna : a.1 = k := by omega
  have hma : a.2 = k := by omega
  obtain ⟨⟨z,hz'⟩,hr⟩ := hread hna hma
  have hcb : C * (A*s^9*M) < 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*C*M)).mp (ht'.trans ht.2.2.2)]
  obtain ⟨j,e,u,hu,hmodel⟩ := hrd (s^4) P z _ (by positivity) (by linarith) hP
    ((hy.1 heq.1).trans hm₁) (hz'.trans hm₁) he hcb
  refine ⟨hna,hma,low_of_error hs hu ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Closing.Gate.read (s^4) P) _).trans
    ((add_le_add hr hmodel).trans_eq (by ring))

#print axioms sharp_tolerance


variable {B : ℝ}

structure Margins (Δ s B C : ℝ) : Prop where
  pos : 0 < s
  size : s^4 ≤ 1/1024
  angle : Δ ≤ 1/1024
  budget : s^4 + B*s + C*s^5 ≤ Δ
  wide : 10*s^4 ≤ Δ

theorem Margins.near (h : Margins Δ s B C) {j e : Fin 4} {u z a : ℝ}
    (hu : |u| ≤ B) (hz : |z| ≤ Δ)
    (he : |a-((1-s^4)*(digit e+z)+s*u/width j)| ≤ C*s^5) :
    |a-digit e| ≤ 2*Δ := by
  have hs := h.pos
  have h₁ : |s*u/width j| ≤ B*s := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le (wid j).1),abs_mul,abs_of_pos hs]
    exact (div_le_self (by positivity) (wid j).1).trans ((mul_le_mul_of_nonneg_left hu hs.le).trans_eq
      (mul_comm _ _))
  have h₂ : |(1-s^4)*z| ≤ Δ := by
    rw [abs_mul,abs_of_nonneg (by linarith [h.size] : 0 ≤ 1-s^4)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [pow_nonneg hs.le 4])).trans hz
  have h₃ : |s^4*digit e| ≤ s^4 := by
    rw [abs_mul,abs_of_pos (pow_pos hs _)]
    exact mul_le_of_le_one_right (pow_nonneg hs.le _) (dig e)
  rw [abs_le]
  constructor <;> linarith only [h.budget,abs_le.mp he,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem LowError.near (h : Margins Δ s B C) (hu : |U| ≤ B) (hv : |V| ≤ B)
    {j : Fin 3} {e : Fin 4} {z : Oval.Plane} (hz : z ∈ Oval.component d.τ (j,e))
    (he : LowError s C U V j e z x y) :
    |x-digit e| ≤ 2*Δ ∧ |y-digit e| ≤ 2*Δ := by
  have hh := ((d.geom.ovals (j,e)).near z hz).le
  have h₁ : |z.2/width j.succ| ≤ |z.2| := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le (wid _).1)]
    exact div_le_self (abs_nonneg _) (wid _).1
  exact ⟨h.near hu (by linarith [abs_nonneg z.2]) he.1,
    h.near (z := z.1+z.2/width j.succ) hv ((abs_add_le _ _).trans (by linarith))
      (by rw [← add_assoc]; exact he.2)⟩


theorem on_cell {r z : ℝ} {i : Fin 4} (hr : 0 < r) (hz : |z| ≤ 21/10) :
    |cell r i z-digit i| ≤ 7*r := by
  have h : |width i*z| ≤ 6 := by
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (wid i).1)]
    exact (mul_le_mul (wid i).2 hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [show cell r i z - digit i = r*(width i*z-digit i) by unfold cell; ring,
    abs_mul,abs_of_pos hr,mul_comm (7:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [dig i])) hr.le

def Endpoint (Δ r : ℝ) (e : Fin 4) (t : ℝ) : Prop :=
  ∃ (z : ℝ) (i : Fin 4), t = cell r e z ∧ |z-digit i| ≤ 2*Δ ∧ |z| ≤ 21/10

theorem Endpoint.near {r : ℝ} {e : Fin 4} (hr : 0 < r) (h : Endpoint Δ r e x) :
    |x-digit e| ≤ 7*r := by
  obtain ⟨z,_,rfl,_,hz⟩ := h
  exact on_cell hr hz

theorem bounded {i : Fin 4} (hΔ : Δ ≤ 1/1024) (h : |x-digit i| ≤ 2*Δ) : |x| ≤ 21/10 := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp (dig i)]

theorem LowAt.ends (h : Margins Δ s B C) (hu : |U| ≤ B) (hv : |V| ≤ B)
    (he : LowAt d s C U V x y) :
    ∃ j : Fin 3, Endpoint Δ (s^4) j.castSucc x ∧ Endpoint Δ (s^4) j.succ y := by
  obtain ⟨j,e,z,hz,a,b,ha,hb,hh⟩ := he
  obtain ⟨h₁,h₂⟩ := hh.near h hu hv hz
  exact ⟨j,⟨a,e,ha,h₁,bounded h.angle h₁⟩,⟨b,e,hb,h₂,bounded h.angle h₂⟩⟩

theorem LowAt.label (h : Margins Δ s B C) (hu : |U| ≤ B) (hv : |V| ≤ B)
    {j : Fin 3} {e : Fin 4} (hn : Near (observe (s^4) x) (j.castSucc,e))
    (he : LowAt d s C U V x y) :
    ∃ z ∈ Oval.component d.τ (j,e),
      LowError s C U V j e z (observe (s^4) x).2 (observe (s^4) y).2 := by
  obtain ⟨k,l,z,hz,a,b,rfl,rfl,hh⟩ := he
  obtain ⟨h₁,h₂⟩ := hh.near h hu hv hz
  have hb₁ : |a| ≤ 3 := by linarith [bounded h.angle h₁]
  have hb₂ : |b| ≤ 3 := by linarith [bounded h.angle h₂]
  have hr := pow_pos h.pos 4
  rw [observe_cell hr h.size hb₁] at hn ⊢
  rw [observe_cell hr h.size hb₂]
  have ht : Near (cell (s^4) k.castSucc a,a) (k.castSucc,l) :=
    ⟨(cell_near hr h.size hb₁ _).trans (by norm_num),h₁.trans (by linarith [h.angle])⟩
  have hid := same_label ht hn (by simp [Link])
  have hk : k = j := Fin.ext (congrArg (fun z : Fin 4 => z.val) (Prod.mk.inj hid).1)
  have hl : l = e := (Prod.mk.inj hid).2
  subst k l
  exact ⟨z,hz,hh⟩


theorem drift {r t z : ℝ} (ht : |t/r-1| ≤ r/4) (hz : |z| ≤ 4) :
    |(t/r)*z-z| ≤ r := by
  rw [← sub_one_mul,abs_mul]
  have hr : 0 ≤ r/4 := (abs_nonneg _).trans ht
  exact (mul_le_mul ht hz (abs_nonneg _) hr).trans_eq (by ring)

theorem deep_cells {r p q : ℝ} {i j : Fin 4}
    (hr : 0 < r) (hs : 10*r ≤ Δ) (hd : Δ ≤ 1/1024)
    (hp : |p/r-1| ≤ r/4) (hq : |q/r-1| ≤ r/4)
    (hx : |x-digit i| ≤ Δ) (hy : |y-digit j| ≤ Δ) :
    Endpoint Δ r 3 (1-p*(1-x)) ∧ Endpoint Δ r 0 (q*y) := by
  have hx' : |1-x| ≤ 4 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hx,abs_le.mp (dig i)]
  have hy' : |y| ≤ 4 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hy,abs_le.mp (dig j)]
  have he : |1-p/r*(1-x)-digit i| ≤ 2*Δ := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hx,abs_le.mp (drift hp hx')]
  have hf : |q/r*y-digit j| ≤ 2*Δ := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hy,abs_le.mp (drift hq hy')]
  refine ⟨⟨_,i,?_,he,bounded hd he⟩,⟨_,j,?_,hf,bounded hd hf⟩⟩
  · norm_num [cell,digit,width]
    field_simp
    ring
  · norm_num [cell,digit,width]
    field_simp

end Sharp

section Visits
variable {X : Type} {g : X → X} {D : Regions X} {root : X} {i : ℕ}
   {c : Filtration.Readings X} {Δ p q s B C U V : ℝ} {d : Switch.Data Δ}
   {x y : Node X} {w : Window.LinkScalars} {e : Fin 4}

/-- Only at the first scale is the exact signed translation needed.
At the two further scales any bounded translations suffice. -/
structure Precise (d : Switch.Data Δ) (g : X → X) (c : Filtration.Readings X)
    (s p q B C U V : ℝ) (i : ℕ) (x : Node X) : Prop where
  margins : Margins Δ s B C
  pu : 0 < p
  qu : 0 < q
  prate : |p/s^4-1| ≤ s^4/4
  qrate : |q/s^4-1| ≤ s^4/4
  ub : |U| ≤ B
  vb : |V| ≤ B
  first : high (i+1) x.2 = false →
    x.2.1 = i+1 ∧ x.2.2 = i+1 ∧ LowAt d s C U V (enter g c p (i+1) x.1)
      (leave c q (i+1) (exit g x))
  later : ∀ k, i+1+1 ≤ k → k ≤ i+1+1+1 → k ≤ x.2.1 → k ≤ x.2.2 → high k x.2 = false →
    ∃ u v, |u| ≤ B ∧ |v| ≤ B ∧ LowAt d s C u v (enter g c p k x.1) (leave c q k (exit g x))
  far : high (i+1+1+1) x.2 = true →
    |enter g c p (i+1+1+1) x.1 - 1| ≤ Δ ∧ |leave c q (i+1+1+1) (exit g x)| ≤ Δ


theorem Precise.high_ends (h : Precise d g c s p q B C U V i x)
    (hk : high (i+1) x.2 = true) :
    ∃ a b, Endpoint Δ (s^4) a (enter g c p (i+1+1) x.1) ∧
      Endpoint Δ (s^4) b (leave c q (i+1+1) (exit g x)) := by
  have hr := pow_pos h.margins.pos 4
  have hid := h.margins.wide
  have late (k : ℕ) (hl : i+1+1 ≤ k) (hu : k ≤ i+1+1+1)
      (hn : k ≤ x.2.1) (hm : k ≤ x.2.2) (ht : high k x.2 = false) :
      ∃ j : Fin 3, Endpoint Δ (s^4) j.castSucc (enter g c p k x.1) ∧
        Endpoint Δ (s^4) j.succ (leave c q k (exit g x)) := by
    obtain ⟨u,v,hu',hv',hlo⟩ := h.later k hl hu hn hm ht
    exact hlo.ends h.margins hu' hv'
  simp only [high,decide_eq_true_eq] at hk
  cases hk' : high (i+1+1) x.2 with
  | false =>
    obtain ⟨j,h₁,h₂⟩ := late _ le_rfl (by omega) (by omega) (by omega) hk'
    exact ⟨_,_,h₁,h₂⟩
  | true =>
    simp only [high,decide_eq_true_eq] at hk'
    refine ⟨3,0,?_⟩
    rw [enter_step h.pu,leave_step h.qu]
    cases hk'' : high (i+1+1+1) x.2 with
    | false =>
      obtain ⟨j,h₁,h₂⟩ := late _ (by omega) le_rfl (by omega) (by omega) hk''
      exact deep_cells hr hid h.margins.angle h.prate h.qrate
        ((h₁.near hr).trans (by linarith)) ((h₂.near hr).trans (by linarith))
    | true =>
      obtain ⟨h₁,h₂⟩ := h.far hk''
      apply deep_cells (i := 3) (j := 0) hr hid h.margins.angle h.prate h.qrate
      · exact h₁
      · simpa [digit] using h₂

def PreciseAt (d : Switch.Data Δ) (g : X → X) (D : Regions X) (root : X)
    (c : Filtration.Readings X) (s p q B C U V : ℝ) (i : ℕ) : Prop :=
  ∀ z : Node X, Kept g D i root z → Precise d g c s p q B C U V i z

def W (u : Round g D root c (s^4) p q i e x y) (j : Fin 4) :=
  outCoord g c (s^4) q i (u.prev j)
def T (u : Round g D root c (s^4) p q i e x y) (j : Fin 4) :=
  inCoord g c (s^4) p i (u.next j)

structure Measured (d : Switch.Data Δ) (s C U V : ℝ)
    (u : Round g D root c (s^4) p q i e x y) : Prop where
  start : |W u 0-digit e| ≤ 8*s^4
  finish : |T u 3-digit e| ≤ 8*s^4
  low : ∀ j : Fin 3, ∃ z ∈ Oval.component d.τ (j,e),
    LowError s C U V j e z (T u j.castSucc) (W u j.succ)
  left : Endpoint Δ (s^4) e (leave c q (i+1+1) (exit g x))
  right : Endpoint Δ (s^4) e (enter g c p (i+1+1) y.1)
  length : ∀ j, (u.low j).2 = (i+1,i+1)


/-- Actual interval coordinates at the two high ends and at all three
low visits. This statement does not postulate any next-level link. -/
theorem Data.measured (h : Data d g D root c (s^4) p q w i)
    (hp : PreciseAt d g D root c s p q B C U V i)
    (u : Round g D root c (s^4) p q i e x y) : Measured d s C U V u := by
  have hx := hp x u.left.prev
  have hy := hp y u.right.prev
  obtain ⟨_,a,_,hl⟩ := hx.high_ends u.left.2.1
  obtain ⟨b,_,hr,_⟩ := hy.high_ends u.right.2.1
  obtain ⟨h₁,h₂⟩ := h.end_digits u
  have ha : a = e := by
    obtain ⟨z,_,hz,_,hza⟩ := hl
    exact h₁ _ _ hza hz
  have hb : b = e := by
    obtain ⟨z,_,hz,_,hza⟩ := hr
    exact h₂ _ _ hza hz
  subst a b
  obtain ⟨ho,hi⟩ := h.end_coordinates u
  refine ⟨?_,?_,?_,hl,hr,?_⟩
  · change |outCoord g c (s^4) q i x-digit e| ≤ _
    rw [ho]
    have hn := hl.near h.pos
    have hz : |leave c q (i+1+1) (exit g x)| ≤ 4 := by
      rw [abs_le];constructor <;> linarith [h.small,abs_le.mp hn,abs_le.mp (dig e)]
    rw [abs_le];constructor <;> linarith [abs_le.mp hn,abs_le.mp (drift hx.qrate hz)]
  · change |inCoord g c (s^4) p i y-digit e| ≤ _
    rw [hi]
    have hn := hr.near h.pos
    have hz : |1-enter g c p (i+1+1) y.1| ≤ 4 := by
      rw [abs_le];constructor <;> linarith [h.small,abs_le.mp hn,abs_le.mp (dig e)]
    rw [abs_le];constructor <;> linarith [abs_le.mp hn,abs_le.mp (drift hy.prate hz)]
  · intro j
    have ht := hp _ (u.kept j)
    unfold T W
    rw [u.next_cast,u.prev_succ]
    exact (ht.first (u.short j)).2.2.label ht.margins ht.ub ht.vb (u.inside j).1
  · intro j
    obtain ⟨h₁,h₂,_⟩ := (hp _ (u.kept j)).first (u.short j)
    exact Prod.ext h₁ h₂

#print axioms Precise.high_ends
#print axioms Data.measured

end Visits

end Closing.StripObserved
