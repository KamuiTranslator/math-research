import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 78 to 83, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys78 : List Key := [(78,true,true,true),(78,false,true,true),(78,true,false,true),(78,false,false,true)]
theorem known78 : ∀ k∈keys78, (k.1=78 ∧ k.2.2.2=true) ∨ Upper table (into 78 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys79 : List Key := [(79,true,true,true),(79,false,true,true),(79,true,false,true),(79,false,false,true)]
theorem known79 : ∀ k∈keys79, (k.1=79 ∧ k.2.2.2=true) ∨ Upper table (into 79 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys80 : List Key := [(80,true,true,true),(80,false,true,true),(80,true,false,true),(80,false,false,true)]
theorem known80 : ∀ k∈keys80, (k.1=80 ∧ k.2.2.2=true) ∨ Upper table (into 80 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys81 : List Key := [(81,true,true,true),(81,false,true,true),(81,true,false,true),(81,false,false,true)]
theorem known81 : ∀ k∈keys81, (k.1=81 ∧ k.2.2.2=true) ∨ Upper table (into 81 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys82 : List Key := [(82,true,true,true),(82,false,true,true),(82,true,false,true),(82,false,false,true)]
theorem known82 : ∀ k∈keys82, (k.1=82 ∧ k.2.2.2=true) ∨ Upper table (into 82 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys83 : List Key := [(83,true,true,true),(83,false,true,true),(83,true,false,true),(83,false,false,true)]
theorem known83 : ∀ k∈keys83, (k.1=83 ∧ k.2.2.2=true) ∨ Upper table (into 83 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu13 : List Block := [(78,keys78),(79,keys79),(80,keys80),(81,keys81),(82,keys82),(83,keys83)]
theorem rootKnown13 : ∀ b∈menu13, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known78 (all_cons known79 (all_cons known80 (all_cons known81 (all_cons known82 (all_cons known83 (all_nil))))))
#print axioms rootKnown13
end KT84.Tab86
