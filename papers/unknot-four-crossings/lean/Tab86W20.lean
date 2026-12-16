import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 120 to 125, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys120 : List Key := [(120,true,true,true),(120,false,true,true),(120,true,false,true),(120,false,false,true),(132,false,true,true),(132,true,false,true),(144,true,true,true),(144,false,false,true),(157,false,true,false),(157,true,false,false),(158,false,true,true),(158,true,false,true)]
theorem known120 : ∀ k∈keys120, (k.1=120 ∧ k.2.2.2=true) ∨ Upper table (into 120 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u791 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u792 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u793 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u794 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u795 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u796 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u797 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u798 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))))
def keys121 : List Key := [(121,true,true,true),(121,false,true,true),(121,true,false,true),(121,false,false,true),(131,false,true,true),(131,true,false,true),(140,true,true,false),(140,false,false,false),(142,true,true,false),(142,false,false,false),(143,true,true,true),(143,false,false,true),(157,true,true,true),(157,false,false,true),(158,true,true,false),(158,false,false,false)]
theorem known121 : ∀ k∈keys121, (k.1=121 ∧ k.2.2.2=true) ∨ Upper table (into 121 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u803 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u804 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u805 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u806 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u807 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u808 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u809 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u810 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u811 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u797 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u812 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u795 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))))))))
def keys122 : List Key := [(122,true,true,true),(122,false,true,true),(122,true,false,true),(122,false,false,true),(142,false,true,true),(142,true,false,true),(143,false,true,false),(143,true,false,false),(156,true,true,true),(156,false,false,true)]
theorem known122 : ∀ k∈keys122, (k.1=122 ∧ k.2.2.2=true) ∨ Upper table (into 122 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u826 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u809 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u827 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u807 sub12) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u828 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u829 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))
def keys123 : List Key := [(123,true,true,true),(123,false,true,true),(123,true,false,true),(123,false,false,true),(154,true,true,false),(154,false,false,false),(155,true,true,true),(155,false,false,true)]
theorem known123 : ∀ k∈keys123, (k.1=123 ∧ k.2.2.2=true) ∨ Upper table (into 123 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u834 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u835 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u836 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u837 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys124 : List Key := [(124,true,true,true),(124,false,true,true),(124,true,false,true),(124,false,false,true),(154,false,true,true),(154,true,false,true),(155,false,true,false),(155,true,false,false)]
theorem known124 : ∀ k∈keys124, (k.1=124 ∧ k.2.2.2=true) ∨ Upper table (into 124 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u837 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u842 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u835 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u843 sub13) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys125 : List Key := [(125,true,true,true),(125,false,true,true),(125,true,false,true),(125,false,false,true)]
theorem known125 : ∀ k∈keys125, (k.1=125 ∧ k.2.2.2=true) ∨ Upper table (into 125 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu20 : List Block := [(120,keys120),(121,keys121),(122,keys122),(123,keys123),(124,keys124),(125,keys125)]
theorem rootKnown20 : ∀ b∈menu20, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known120 (all_cons known121 (all_cons known122 (all_cons known123 (all_cons known124 (all_cons known125 (all_nil))))))
#print axioms rootKnown20
end KT84.Tab86
