import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 144 to 149, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys144 : List Key := [(144,true,true,true),(144,false,true,true),(144,true,false,true),(144,false,false,true),(156,false,true,true),(156,true,false,true),(157,false,true,false),(157,true,false,false)]
theorem known144 : ∀ k∈keys144, (k.1=144 ∧ k.2.2.2=true) ∨ Upper table (into 144 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1012 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1006 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1013 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1004 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys145 : List Key := [(145,true,true,true),(145,false,true,true),(145,true,false,true),(145,false,false,true)]
theorem known145 : ∀ k∈keys145, (k.1=145 ∧ k.2.2.2=true) ∨ Upper table (into 145 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys146 : List Key := [(146,true,true,true),(146,false,true,true),(146,true,false,true),(146,false,false,true)]
theorem known146 : ∀ k∈keys146, (k.1=146 ∧ k.2.2.2=true) ∨ Upper table (into 146 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys147 : List Key := [(147,true,true,true),(147,false,true,true),(147,true,false,true),(147,false,false,true)]
theorem known147 : ∀ k∈keys147, (k.1=147 ∧ k.2.2.2=true) ∨ Upper table (into 147 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys148 : List Key := [(148,true,true,true),(148,false,true,true),(148,true,false,true),(148,false,false,true),(159,false,true,false),(159,true,false,false),(160,false,true,true),(160,true,false,true)]
theorem known148 : ∀ k∈keys148, (k.1=148 ∧ k.2.2.2=true) ∨ Upper table (into 148 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1030 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1031 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1032 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1033 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys149 : List Key := [(149,true,true,true),(149,false,true,true),(149,true,false,true),(149,false,false,true),(159,true,true,true),(159,false,false,true),(160,true,true,false),(160,false,false,false)]
theorem known149 : ∀ k∈keys149, (k.1=149 ∧ k.2.2.2=true) ∨ Upper table (into 149 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1033 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1038 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1031 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1039 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def menu24 : List Block := [(144,keys144),(145,keys145),(146,keys146),(147,keys147),(148,keys148),(149,keys149)]
theorem rootKnown24 : ∀ b∈menu24, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known144 (all_cons known145 (all_cons known146 (all_cons known147 (all_cons known148 (all_cons known149 (all_nil))))))
#print axioms rootKnown24
end KT84.Tab86
