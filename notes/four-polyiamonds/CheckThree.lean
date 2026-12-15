import Chord
import Junctions
namespace Four
set_option autoImplicit false

theorem exclude_three : ThreeCases := by
  intro n a b c d hn h
  obtain ⟨_,ha,hb,_,_,close⟩ := two_levels n a b c d h
  intro cases
  rcases cases with chord|yy|yt
  · exact chord_out n a b hn ha hb chord
  · exact two_y_out n a b (by omega) close yy
  · exact yt_out n a b close yt

-- Small interface: (i) at n >= 2; (ii),(iii) need only closeness.
theorem no_chord (n a b c d : Int) (hn : 2 ≤ n) (h : DefectOne n a b c d) :
    ¬ Chord n a b := fun f => exclude_three n a b c d hn h (Or.inl f)
theorem no_twoY (n a b c d : Int) (hn : 1 ≤ n) (h : DefectOne n a b c d) :
    ¬ TwoY n a b := two_y_out n a b hn (two_levels n a b c d h).2.2.2.2.2
theorem no_YT (n a b c d : Int) (h : DefectOne n a b c d) :
    ¬ YT n a b := yt_out n a b (two_levels n a b c d h).2.2.2.2.2
end Four
