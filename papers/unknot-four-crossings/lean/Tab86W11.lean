import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 66 to 71, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys66 : List Key := [(66,true,true,true),(66,false,true,true),(66,true,false,true),(66,false,false,true)]
theorem known66 : ∀ k∈keys66, (k.1=66 ∧ k.2.2.2=true) ∨ Upper table (into 66 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys67 : List Key := [(67,true,true,true),(67,false,true,true),(67,true,false,true),(67,false,false,true)]
theorem known67 : ∀ k∈keys67, (k.1=67 ∧ k.2.2.2=true) ∨ Upper table (into 67 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys68 : List Key := [(68,true,true,true),(68,false,true,true),(68,true,false,true),(68,false,false,true),(81,true,true,false),(81,false,false,false),(82,true,true,true),(82,false,false,true)]
theorem known68 : ∀ k∈keys68, (k.1=68 ∧ k.2.2.2=true) ∨ Upper table (into 68 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u1052 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1053 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1054 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1055 sub17) (by decide +kernel))) (all_nil))))))))
def keys69 : List Key := [(69,true,true,true),(69,false,true,true),(69,true,false,true),(69,false,false,true),(81,false,true,true),(81,true,false,true),(82,false,true,false),(82,true,false,false)]
theorem known69 : ∀ k∈keys69, (k.1=69 ∧ k.2.2.2=true) ∨ Upper table (into 69 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1055 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1060 sub17) (by decide +kernel))) (all_cons (Or.inr (reach (u1053 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1061 sub17) (by decide +kernel))) (all_nil))))))))
def keys70 : List Key := [(70,true,true,true),(70,false,true,true),(70,true,false,true),(70,false,false,true)]
theorem known70 : ∀ k∈keys70, (k.1=70 ∧ k.2.2.2=true) ∨ Upper table (into 70 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys71 : List Key := [(71,true,true,true),(71,false,true,true),(71,true,false,true),(71,false,false,true)]
theorem known71 : ∀ k∈keys71, (k.1=71 ∧ k.2.2.2=true) ∨ Upper table (into 71 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu11 : List Block := [(66,keys66),(67,keys67),(68,keys68),(69,keys69),(70,keys70),(71,keys71)]
theorem rootKnown11 : ∀ b∈menu11, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known66 (all_cons known67 (all_cons known68 (all_cons known69 (all_cons known70 (all_cons known71 (all_nil))))))
#print axioms rootKnown11
end KT84.Tab86
