import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 156 to 161, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys156 : List Key := [(156,true,true,true),(156,false,true,true),(156,true,false,true),(156,false,false,true)]
theorem known156 : ∀ k∈keys156, (k.1=156 ∧ k.2.2.2=true) ∨ Upper table (into 156 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys157 : List Key := [(157,true,true,true),(157,false,true,true),(157,true,false,true),(157,false,false,true)]
theorem known157 : ∀ k∈keys157, (k.1=157 ∧ k.2.2.2=true) ∨ Upper table (into 157 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys158 : List Key := [(158,true,true,true),(158,false,true,true),(158,true,false,true),(158,false,false,true)]
theorem known158 : ∀ k∈keys158, (k.1=158 ∧ k.2.2.2=true) ∨ Upper table (into 158 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys159 : List Key := [(159,true,true,true),(159,false,true,true),(159,true,false,true),(159,false,false,true)]
theorem known159 : ∀ k∈keys159, (k.1=159 ∧ k.2.2.2=true) ∨ Upper table (into 159 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys160 : List Key := [(160,true,true,true),(160,false,true,true),(160,true,false,true),(160,false,false,true)]
theorem known160 : ∀ k∈keys160, (k.1=160 ∧ k.2.2.2=true) ∨ Upper table (into 160 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys161 : List Key := [(161,true,true,true),(161,false,true,true),(161,true,false,true),(161,false,false,true)]
theorem known161 : ∀ k∈keys161, (k.1=161 ∧ k.2.2.2=true) ∨ Upper table (into 161 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu26 : List Block := [(156,keys156),(157,keys157),(158,keys158),(159,keys159),(160,keys160),(161,keys161)]
theorem rootKnown26 : ∀ b∈menu26, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known156 (all_cons known157 (all_cons known158 (all_cons known159 (all_cons known160 (all_cons known161 (all_nil))))))
#print axioms rootKnown26
end KT84.Tab86
