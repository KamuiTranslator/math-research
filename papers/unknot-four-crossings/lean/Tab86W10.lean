import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 60 to 65, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys60 : List Key := [(60,true,true,true),(60,false,true,true),(60,true,false,true),(60,false,false,true),(72,false,true,true),(72,true,false,true),(73,false,true,false),(73,true,false,false)]
theorem known60 : ∀ k∈keys60, (k.1=60 ∧ k.2.2.2=true) ∨ Upper table (into 60 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u1012 sub17) (by decide +kernel))) (all_cons (Or.inr (reach (u1006 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1013 sub17) (by decide +kernel))) (all_cons (Or.inr (reach (u1004 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys61 : List Key := [(61,true,true,true),(61,false,true,true),(61,true,false,true),(61,false,false,true)]
theorem known61 : ∀ k∈keys61, (k.1=61 ∧ k.2.2.2=true) ∨ Upper table (into 61 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys62 : List Key := [(62,true,true,true),(62,false,true,true),(62,true,false,true),(62,false,false,true)]
theorem known62 : ∀ k∈keys62, (k.1=62 ∧ k.2.2.2=true) ∨ Upper table (into 62 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys63 : List Key := [(63,true,true,true),(63,false,true,true),(63,true,false,true),(63,false,false,true)]
theorem known63 : ∀ k∈keys63, (k.1=63 ∧ k.2.2.2=true) ∨ Upper table (into 63 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys64 : List Key := [(64,true,true,true),(64,false,true,true),(64,true,false,true),(64,false,false,true),(75,false,true,false),(75,true,false,false),(76,false,true,true),(76,true,false,true)]
theorem known64 : ∀ k∈keys64, (k.1=64 ∧ k.2.2.2=true) ∨ Upper table (into 64 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u1030 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1031 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1032 sub17) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1033 sub17) (by decide +kernel))) (all_nil))))))))
def keys65 : List Key := [(65,true,true,true),(65,false,true,true),(65,true,false,true),(65,false,false,true),(75,true,true,true),(75,false,false,true),(76,true,true,false),(76,false,false,false)]
theorem known65 : ∀ k∈keys65, (k.1=65 ∧ k.2.2.2=true) ∨ Upper table (into 65 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1033 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1038 sub17) (by decide +kernel))) (all_cons (Or.inr (reach (u1031 sub17) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1039 sub17) (by decide +kernel))) (all_nil))))))))
def menu10 : List Block := [(60,keys60),(61,keys61),(62,keys62),(63,keys63),(64,keys64),(65,keys65)]
theorem rootKnown10 : ∀ b∈menu10, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known60 (all_cons known61 (all_cons known62 (all_cons known63 (all_cons known64 (all_cons known65 (all_nil))))))
#print axioms rootKnown10
end KT84.Tab86
