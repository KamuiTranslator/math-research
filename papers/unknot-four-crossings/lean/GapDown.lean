import GapErase
import GapSites

namespace KT84.GapDown
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.GapErase KT84.Guarded

theorem chart_menu (c : Chart) : Menu c.word := by
  apply menu_of_sites
  intro e he site
  rcases site with one|⟨j,hj,two⟩
  · exact KT84.GapSites.no_old_kink he one
  · exact KT84.GapSites.no_old_lens he hj two

/-- Every guarded decrease of a member stays in the gap family. The
    crossing number is unrestricted. -/
theorem lower {x y : Diagram} (inside : Family x) (step : relation.lower x y) : Family y := by
  obtain ⟨c,eq⟩ := inside
  exact lower_of_menu ((menu_orbit eq).mpr (chart_menu c)) step

theorem same {x y : Diagram} (eq : Same x y) (inside : Family x) : Family y :=
  (KT84.GapErase.carry eq.1).mp inside

#print axioms chart_menu
#print axioms lower
#print axioms same
end KT84.GapDown
