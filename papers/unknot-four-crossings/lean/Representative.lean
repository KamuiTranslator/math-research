import SphereTransport

namespace KT84.Representative
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.WordTransport (visits expose)
open KT84.LocalInventory (Occurs append_hits)
open KT84.Peel (labelsOK)
open KamuiKnot.Sphere (FaceTable)

theorem count_map {A B : Type} (m : A → B) (f : B → Bool) (g : A → Bool) (xs : List A)
    (on : ∀ a ∈ xs, f (m a)=g a) : segOccurrences f (xs.map m)=segOccurrences g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,segOccurrences,on a (List.mem_cons_self ..),ih (fun v hv => on v (List.mem_cons_of_mem a hv))]

def test (k : Nat) (s : Bool) (v : Visit) := segVisitMatches k s (expose v)
def Complete (w : Word) := ∀ v ∈ w, ∀ s, segOccurrences (test v.name s) w=1

theorem from_raw {d : Diagram} (v : Valid d) : Complete (decode d) := by
  intro a ha s
  have mem : expose a ∈ (diagram d).visits := visits d ▸ List.mem_map_of_mem ha
  have val := (KT84.LocalInventory.of_valid v).once (expose a) mem s
  rw [visits] at val
  change segOccurrences (segVisitMatches a.name s) ((decode d).map expose)=1 at val
  rw [count_map expose _ (test a.name s) _ (fun _ _ => rfl)] at val
  exact val

theorem transport_counts {d e : Diagram} (v : Valid d) (idn : Same d e) : Complete (decode e) := by
  obtain ⟨l,r,f,g,src,dst,back,_⟩ := KT84.Normal.same_presentation idn
  have complete := from_raw v
  rw [src] at complete
  rw [dst]
  intro a ha s
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  have mem := (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++r) (r++l) from ⟨l,r,rfl,rfl⟩) u).mpr hu
  have occ := complete u mem s
  have testEq (x : Visit) (hx : x∈r++l) :
      test (f u.name) s (renamed f x)=test u.name s x := by
    by_cases he : x.name=u.name
    · simp [test,expose,renamed,segVisitMatches,he]
    · have neq : f x.name ≠ f u.name := fun h => he ((back x hx).symm.trans ((congrArg g h).trans (back u hu)))
      have no : (x.name == u.name) = false := beq_eq_false_iff_ne.mpr he
      have no2 : (f x.name == f u.name) = false := beq_eq_false_iff_ne.mpr neq
      simp [test,expose,renamed,segVisitMatches,no,no2]
  change segOccurrences (test (f u.name) s) ((r++l).map (renamed f))=1
  rw [count_map (renamed f) _ _ _ testEq,append_hits,Nat.add_comm,← append_hits]
  exact occ

/-- Signed hands and positive in-range labels are the only extra raw
    checks on the candidate. The occurrence proof and the actual
    spherical face table are both synthesized from the valid source. -/
theorem valid {d e : Diagram} (v : Valid d) (idn : Same d e)
    (hands : validSigns e=true) (labels : labelsOK e) : Valid e := by
  apply KT84.SphereTransport.valid v _ idn
  refine ⟨hands,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    simpa [diagram,crossings] using labels z hz
  · intro a ha s
    rw [visits] at ha ⊢
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    change segOccurrences (segVisitMatches u.name s) ((decode e).map expose)=1
    rw [count_map expose _ (test u.name s) _ (fun _ _ => rfl)]
    exact transport_counts v idn u hu s

theorem reject {fixed high : Diagram} (hands : validSigns fixed=true) (labels : labelsOK fixed)
    (bad : ¬Valid fixed) (idn : Same high fixed) : ¬Valid high := fun v => bad (valid v idn hands labels)

#print axioms transport_counts
#print axioms valid
#print axioms reject
end KT84.Representative
