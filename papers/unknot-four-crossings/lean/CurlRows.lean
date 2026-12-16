import RootCurl
import SphereTransport

namespace KT84.CurlRows
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Kernel
open KT84.CutMark (cut)
open KT84.Peel (mark)
open KT84.RootCurl (Curl85)

/-- This finite list is used as an intermediate logical set for the
    existing deletion lemmas. No traversal or row certificate is assumed. -/
def charts := (List.range 169).flatMap (fun k => [false,true].flatMap (fun p =>
  [false,true].map (fun h => mark (cut d84 k) p h)))

noncomputable def asCell (d : Diagram) : Option Cell := by
  classical
  exact if h : Valid d then some ⟨d,h⟩ else none

noncomputable def rows : List Cell := charts.filterMap asCell

theorem normalize (k : Nat) (p h : Bool) :
    mark (cut d84 k) p h ∈ charts := by
  let j := min k d84.visits.length
  have cap : j<169 := by change min k 168<169; omega
  have same : cut d84 k = cut d84 j := by
    by_cases small : k≤d84.visits.length
    · rw [show j=k from Nat.min_eq_left small]
    · have big : d84.visits.length≤k := by omega
      simp [cut,j,Nat.min_eq_right big,List.take_of_length_le big,List.drop_eq_nil_of_le big]
  have both (b : Bool) : b∈[false,true] := by cases b <;> simp
  rw [same]
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr cap,
    List.mem_flatMap.mpr ⟨p,both _,List.mem_map.mpr ⟨h,both _,rfl⟩⟩⟩

theorem enter {x : Cell} (curl : Curl85 x.val) : kept rows x.val := by
  obtain ⟨k,p,h,eq⟩ := curl
  let d := cut d84 k
  have raw : KT84.LocalCarry.Data (mark d p h) :=
    ⟨KT84.CutMark.signed rootCell.property k p h,KT84.LocalInventory.mark
       (KT84.CutMark.incidence _ _ (KT84.LocalInventory.of_valid rootCell.property)) p h⟩
  have v := KT84.SphereTransport.valid x.property raw eq
  have cutHit : asCell (mark d p h)=some ⟨mark d p h,v⟩ := by simp [asCell,v]
  have mem : (⟨mark d p h,v⟩ : Cell)∈rows := List.mem_filterMap.mpr ⟨_,normalize k p h,cutHit⟩
  have n : crossings (mark d p h)=85 := by simp [d,cut,mark,crossings,d84]
  exact ⟨x.property,_,List.mem_cons_of_mem _ mem,by change 84≤crossings (mark d p h); omega,KT84.Equivalence.same_sym eq⟩

theorem classify {x : Diagram} (good : kept rows x) : Same d84 x ∨ Curl85 x := by
  obtain ⟨_,cell,mem,_,eq⟩ := good
  rcases List.mem_cons.mp mem with rfl|atRow
  · exact .inl eq
  obtain ⟨d,h,hit⟩ := List.mem_filterMap.mp atRow
  obtain ⟨k,_,part⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,sub⟩ := List.mem_flatMap.mp part
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp sub
  unfold asCell at hit
  split at hit
  next yes =>
    have idn := congrArg Subtype.val (Option.some.inj hit)
    change mark (cut d84 k) p s=cell.val at idn
    exact .inr ⟨k,p,s,by rw [idn]; exact KT84.Equivalence.same_sym eq⟩
  next no => contradiction

theorem root_only {x : Diagram} (keptX : kept [] x) : Same d84 x := by
  obtain ⟨_,c,h,_,eq⟩ := keptX
  rw [List.mem_singleton.mp h] at eq
  exact eq

theorem include_root {x : Diagram} (kx : kept [] x) : kept rows x :=
  KT84.Guarded.carry (KT84.Guarded.start rows) kx.1 (root_only kx)

#print axioms normalize
#print axioms enter
#print axioms classify
end KT84.CurlRows
