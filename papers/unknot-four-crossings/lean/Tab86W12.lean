import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 72 to 77, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys72 : List Key := [(72,true,true,true),(72,false,true,true),(72,true,false,true),(72,false,false,true)]
theorem known72 : ∀ k∈keys72, (k.1=72 ∧ k.2.2.2=true) ∨ Upper table (into 72 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys73 : List Key := [(73,true,true,true),(73,false,true,true),(73,true,false,true),(73,false,false,true)]
theorem known73 : ∀ k∈keys73, (k.1=73 ∧ k.2.2.2=true) ∨ Upper table (into 73 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys74 : List Key := [(74,true,true,true),(74,false,true,true),(74,true,false,true),(74,false,false,true),(84,true,true,true),(84,false,false,true),(121,false,true,false),(121,true,false,false),(131,false,true,false),(131,true,false,false),(140,true,true,true),(140,false,false,true),(142,true,true,true),(142,false,false,true),(158,true,true,true),(158,false,false,true)]
theorem known74 : ∀ k∈keys74, (k.1=74 ∧ k.2.2.2=true) ∨ Upper table (into 74 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u366 sub1) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u365 sub0) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u820 sub13) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u821 sub13) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u911 sub15) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u912 sub15) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u984 sub16) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u983 sub16) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u999 sub17) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u998 sub17) (c:=86) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u1082 sub17) (by decide +kernel))) (all_cons (Or.inr (reach (u1082 sub17) (c:=86) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))))))))
def keys75 : List Key := [(75,true,true,true),(75,false,true,true),(75,true,false,true),(75,false,false,true)]
theorem known75 : ∀ k∈keys75, (k.1=75 ∧ k.2.2.2=true) ∨ Upper table (into 75 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys76 : List Key := [(76,true,true,true),(76,false,true,true),(76,true,false,true),(76,false,false,true)]
theorem known76 : ∀ k∈keys76, (k.1=76 ∧ k.2.2.2=true) ∨ Upper table (into 76 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys77 : List Key := [(77,true,true,true),(77,false,true,true),(77,true,false,true),(77,false,false,true)]
theorem known77 : ∀ k∈keys77, (k.1=77 ∧ k.2.2.2=true) ∨ Upper table (into 77 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu12 : List Block := [(72,keys72),(73,keys73),(74,keys74),(75,keys75),(76,keys76),(77,keys77)]
theorem rootKnown12 : ∀ b∈menu12, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known72 (all_cons known73 (all_cons known74 (all_cons known75 (all_cons known76 (all_cons known77 (all_nil))))))
#print axioms rootKnown12
end KT84.Tab86
