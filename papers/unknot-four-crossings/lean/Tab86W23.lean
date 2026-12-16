import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 138 to 143, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys138 : List Key := [(138,true,true,true),(138,false,true,true),(138,true,false,true),(138,false,false,true),(149,false,true,false),(149,true,false,false),(150,false,true,true),(150,true,false,true),(160,true,true,true),(160,false,false,true)]
theorem known138 : ∀ k∈keys138, (k.1=138 ∧ k.2.2.2=true) ∨ Upper table (into 138 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u957 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u958 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u959 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u960 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u961 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u962 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))
def keys139 : List Key := [(139,true,true,true),(139,false,true,true),(139,true,false,true),(139,false,false,true),(149,true,true,true),(149,false,false,true),(150,true,true,false),(150,false,false,false),(159,true,true,true),(159,false,false,true)]
theorem known139 : ∀ k∈keys139, (k.1=139 ∧ k.2.2.2=true) ∨ Upper table (into 139 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u960 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u967 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u958 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u968 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u969 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u970 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))
def keys140 : List Key := [(140,true,true,true),(140,false,true,true),(140,true,false,true),(140,false,false,true),(142,true,true,true),(142,false,false,true),(158,true,true,true),(158,false,false,true),(167,true,true,false),(167,false,false,false)]
theorem known140 : ∀ k∈keys140, (k.1=140 ∧ k.2.2.2=true) ∨ Upper table (into 140 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u975 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u976 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u977 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u978 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u979 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u361 sub0) (c:=2) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))
def keys141 : List Key := [(141,true,true,true),(141,false,true,true),(141,true,false,true),(141,false,false,true),(167,false,true,true),(167,true,false,true)]
theorem known141 : ∀ k∈keys141, (k.1=141 ∧ k.2.2.2=true) ∨ Upper table (into 141 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u359 sub0) (c:=2) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u989 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))
def keys142 : List Key := [(142,true,true,true),(142,false,true,true),(142,true,false,true),(142,false,false,true),(158,true,true,true),(158,false,false,true)]
theorem known142 : ∀ k∈keys142, (k.1=142 ∧ k.2.2.2=true) ∨ Upper table (into 142 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u995 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u996 sub16) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))
def keys143 : List Key := [(143,true,true,true),(143,false,true,true),(143,true,false,true),(143,false,false,true),(156,true,true,false),(156,false,false,false),(157,true,true,true),(157,false,false,true)]
theorem known143 : ∀ k∈keys143, (k.1=143 ∧ k.2.2.2=true) ∨ Upper table (into 143 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1004 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1005 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1006 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1007 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def menu23 : List Block := [(138,keys138),(139,keys139),(140,keys140),(141,keys141),(142,keys142),(143,keys143)]
theorem rootKnown23 : ∀ b∈menu23, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known138 (all_cons known139 (all_cons known140 (all_cons known141 (all_cons known142 (all_cons known143 (all_nil))))))
#print axioms rootKnown23
end KT84.Tab86
