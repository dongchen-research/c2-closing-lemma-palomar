module

public import SepFamily

@[expose] public section
namespace Closing.Analytic.Polar.Family
variable {D K L T : Type} [Field K] [Field L] [Field T] [Algebra K L] [Algebra T L]

theorem ranks_of_lift (F : Family D K)
    (R : (F.extend L).RankData T) (S : (F.extend L).Labels)
    (ho : ∀ d, F.obs d ≠ 0) : F.Ranks L :=
  ⟨F.hne ho,F.hr R,F.hi R,F.ha R,F.hs_lift R S⟩

theorem ranks_of_data (F : Family D K)
    (R : (F.extend L).RankData T) (S : F.Labels)
    (ho : ∀ d, F.obs d ≠ 0) : F.Ranks L :=
  ⟨F.hne ho,F.hr R,F.hi R,F.ha R,F.hs R S⟩

omit [Algebra K L] in
theorem tangent_of_rank_data (F : Family D L) (R : F.RankData T) : F.Tangential := by
  intro d h u v x a b
  unfold deriv red
  rw [←R.r,←R.s]
  exact derivative_coords _ _ _ _ _ (R.shape d) _ _ _ _ _ _ _ _ _

#print axioms ranks_of_lift
#print axioms ranks_of_data
#print axioms tangent_of_rank_data
end Closing.Analytic.Polar.Family
