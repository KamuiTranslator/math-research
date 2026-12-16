import SortedBirth
import MarkedDown

namespace KT84.SortedMenu
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface
open KT84.TwoBirth (front)
open KT84.SortedBirth (wrap)

def Fixed (w : Word) (n : Nat) (high : Diagram) :=
  ∃ (i j : Nat) (p h r : Bool), i≤j ∧ j<w.length ∧ View high (addII w n i (j-i) p h r)

theorem chart {w : Word} {high : Diagram} {k g n : Nat} (p h r : Bool)
    (span : k≤w.length) (gap : g<w.length) (bound : Bounded w n)
    (view : View high (addII (w.drop k++w.take k) n 0 g p h r)) : Fixed w n high := by
  by_cases last : k=w.length
  · exact ⟨0,g,p,h,r,Nat.zero_le _,gap,by simpa [last] using view⟩
  by_cases inside : k+g<w.length
  · have move := front (n:=n) (i:=k) (g:=g) (Or.inr inside) p h r
    refine ⟨k,k+g,p,h,r,by omega,inside,?_⟩
    rw [show k+g-k=g by omega]
    exact KT84.MarkedDown.view_orbit move.sym view
  let l := w.take k
  let c := w.drop k
  let j := g-c.length
  let a := l.take j
  let b := l.drop j
  have lenC : c.length=w.length-k := List.length_drop
  have lenL : l.length=k := by simp [l,Nat.min_eq_left span]
  have boundedJ : j≤l.length := by dsimp [j]; omega
  have lenA : a.length=j := by simp [a,Nat.min_eq_left boundedJ]
  have lenB : a.length+b.length=k := by simp [a,b,lenL]; omega
  have lenG : g=(c++a).length := by simp only [List.length_append,lenA]; dsimp [j]; omega
  have ab : a++b=l := List.take_append_drop _ _
  have parts : a++(b++c)=w := by rw [← List.append_assoc,ab]; exact List.take_append_drop _ _
  have rotated : w.drop k++w.take k=(c++a)++b := by rw [List.append_assoc,ab]
  have B : Bounded (a++(b++c)) n := parts.symm ▸ bound
  have move := wrap a b c n p h r
    (fun v hv => B v (List.mem_append_left _ hv))
    (fun v hv => B v (List.mem_append_right _ (List.mem_append_left _ hv)))
    (fun v hv => B v (List.mem_append_right _ (List.mem_append_right _ hv)))
  rw [rotated,lenG] at view
  have dest := KT84.MarkedDown.view_orbit move view
  have sub : k-a.length=b.length := by omega
  refine ⟨a.length,k,!p,(if r then !h else h),r,by omega,by omega,?_⟩
  rw [sub]
  simpa only [parts] using dest

theorem all {row parent high : Cell} (idn : Same row.val parent.val)
    (positive : 0<row.val.visits.length) {w : Word} {i g : Nat} (p h r : Bool)
    (bs : Base parent.val w) (site : Gap (i+g) w)
    (birth : View high.val (addII w (crossings parent.val) i g p h r)) :
    Fixed (decode row.val) (crossings row.val) high.val := by
  obtain ⟨k,cap,_,view⟩ := KT84.TwoBirth.normalize p h r idn bs site birth
  have old := orbit_length (idn.1.chain bs.1.1)
  have len : (decode row.val).length=row.val.visits.length := by simp [decode]
  have gap : g<(decode row.val).length := by rcases site with hz|hs <;> omega
  have bound : Bounded (decode row.val) (crossings row.val) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact (KT84.Inventory.labels row.property _ hz).2
  rw [KT84.CutMark.decoded] at view
  exact chart p h r (len.symm ▸ cap) gap bound view

#print axioms chart
#print axioms all
end KT84.SortedMenu
