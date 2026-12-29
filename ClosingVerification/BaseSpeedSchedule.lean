module

public import ClosingVerification.BaseSpeed

@[expose] public section
/-! Explicit longitudinal interpolation for the four branches. -/
noncomputable section
namespace Closing.Speed
open scoped Manifold ContDiff
open Set Filter Topology

def node (x y : ℝ) : Segment := ⟨x,x,fun t => (y-x)+t⟩

theorem node_good (x y : ℝ) : Good (node x y) :=
  good_affine (r := y-x) (m := 1) le_rfl one_pos (by simp)

theorem node_at (x y : ℝ) : (node x y).f x = y := by simp [node]

variable {b σ : ℝ}

def steps (b σ : ℝ) : List Segment :=
  [node (-3) (-18-9/4), node 0 (-17-9/4),
   ⟨1-2*σ,1+10*σ,row b σ 0⟩, ⟨2-b,2+2*b,row b σ 1⟩,
   node 3 (-1), node 4 1, ⟨6,9,row b σ 2⟩, ⟨14-10*σ,14+2*σ,row b σ 3⟩,
   node 16 (17+9/4), node 19 (18+9/4)]

theorem endpoints (hb : 0 < b) (hs : 0 < σ) :
    row b σ 0 (1-2*σ) = -16-9/4 ∧ row b σ 0 (1+10*σ) = -4-9/4 ∧
    row b σ 1 (2-b) = -3-9/4 ∧ row b σ 1 (2+2*b) = -9/4 ∧
    row b σ 2 6 = 9/4 ∧ row b σ 2 9 = 3+9/4 ∧
    row b σ 3 (14-10*σ) = 4+9/4 ∧ row b σ 3 (14+2*σ) = 16+9/4 := by
  norm_num [row]
  repeat' apply And.intro
  all_goals field_simp; ring

theorem steps_ordered (hb : 0 < b) (hb' : b < 1/100) (hs : 0 < σ) (hs' : σ < 1/200) :
    Ordered (steps b σ) := by
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂⟩ := endpoints hb hs
  simp only [steps,Ordered,node,a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂]
  repeat' first | exact True.intro | apply And.intro | linarith

theorem steps_good (hb : 0 < b) (hs : 0 < σ) : ∀ p ∈ steps b σ, Good p := by
  simp only [steps,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    node_good,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · refine good_affine (r := -14-1/σ-9/4) (m := 1/σ) (by linarith) (by positivity) ?_
    intro x
    simp [row]
    ring
  · refine good_affine (r := -2-2/b-9/4) (m := 1/b) (by linarith) (by positivity) ?_
    intro x
    simp [row]
    ring
  · refine good_affine (r := -6+9/4) (m := 1) (by norm_num) one_pos ?_
    intro x
    norm_num [row]
    ring
  · refine good_affine (r := 14-14/σ+9/4) (m := 1/σ) (by linarith) (by positivity) ?_
    intro x
    norm_num [row]
    ring

private theorem via_node {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ t ∈ Icc (node x y).a (node x y).b, f =ᶠ[𝓝 t] (node x y).f) : f x = y :=
  (h x ⟨le_rfl,le_rfl⟩).self_of_nhds.trans (node_at x y)

theorem follows {f : ℝ → ℝ} (hb : 0 < b) (hs : 0 < σ)
    (hm : StrictMono f)
    (he : ∀ p ∈ steps b σ, ∀ x ∈ Icc p.a p.b, f =ᶠ[𝓝 x] p.f) :
    Schedule b σ f := by
  simp only [steps,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at he
  obtain ⟨hl,hz,h₀,h₁,h3,h4,h₂,h₃,h16,hr⟩ := he
  have h3' := via_node h3
  have h4' := via_node h4
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂⟩ := endpoints hb hs
  have ha₁ := (h₀ _ ⟨le_rfl,by linarith⟩).self_of_nhds.trans a₁
  have ha₂ := (h₀ _ ⟨by linarith,le_rfl⟩).self_of_nhds.trans a₂
  have hb₁ := (h₁ _ ⟨le_rfl,by linarith⟩).self_of_nhds.trans b₁
  have hb₂ := (h₁ _ ⟨by linarith,le_rfl⟩).self_of_nhds.trans b₂
  have hc₁ := (h₂ _ ⟨le_rfl,by norm_num⟩).self_of_nhds.trans c₁
  have hc₂ := (h₂ _ ⟨by norm_num,le_rfl⟩).self_of_nhds.trans c₂
  have hd₁ := (h₃ _ ⟨le_rfl,by linarith⟩).self_of_nhds.trans d₁
  have hd₂ := (h₃ _ ⟨by linarith,le_rfl⟩).self_of_nhds.trans d₂
  have hp (x) (hx : x ∈ P) : fold f x = -f x - 9/4 := by
    unfold fold
    rw [abs_of_nonpos (by linarith [hm.monotone hx.2])]
  have hq (x) (hx : x ∈ Q) : fold f x = f x - 9/4 := by
    unfold fold
    rw [abs_of_nonneg (by linarith [hm.monotone hx.1])]
  refine ⟨hm,via_node hl,via_node hz,h3',h4',via_node h16,via_node hr,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro x hx hh
    rw [hp x hx] at hh
    rcases hh with ⟨hmin,hmax⟩
    change x ∈ Icc (1-2*σ) (1+10*σ)
    exact ⟨hm.le_iff_le.mp (by linarith),hm.le_iff_le.mp (by linarith)⟩
  · intro x hx hh
    rw [hp x hx] at hh
    rcases hh with ⟨hmin,hmax⟩
    change x ∈ Icc (2-b) (2+2*b)
    exact ⟨hm.le_iff_le.mp (by linarith),hm.le_iff_le.mp (by linarith)⟩
  · intro x hx hh
    rw [hq x hx] at hh
    rcases hh with ⟨hmin,hmax⟩
    change x ∈ Icc 6 9
    exact ⟨hm.le_iff_le.mp (by linarith),hm.le_iff_le.mp (by linarith)⟩
  · intro x hx hh
    rw [hq x hx] at hh
    rcases hh with ⟨hmin,hmax⟩
    change x ∈ Icc (14-10*σ) (14+2*σ)
    exact ⟨hm.le_iff_le.mp (by linarith),hm.le_iff_le.mp (by linarith)⟩

theorem schedule (hb : 0 < b) (hb' : b < 1/100) (hs : 0 < σ) (hs' : σ < 1/200) :
    ∃ F : ℝ → ℝ ≃ₘ[ℝ] ℝ, SchedulePath b σ F := by
  obtain ⟨f,hf,hd,hsur,he⟩ := interpolate _ (steps_ordered hb hb' hs hs') (steps_good hb hs)
  obtain ⟨F,hF,h₀,h₁⟩ := path ⟨hf,hd,hsur⟩
  refine ⟨F,hF,h₀,?_⟩
  rw [h₁]
  exact follows hb hs (strictMono_of_deriv_pos hd) he

#print axioms schedule
end Closing.Speed

