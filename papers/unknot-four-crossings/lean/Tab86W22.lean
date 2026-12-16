import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 132 to 137, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys132 : List Key := [(132,true,true,true),(132,false,true,true),(132,true,false,true),(132,false,false,true),(148,true,true,true),(148,false,false,true),(158,false,true,true),(158,true,false,true),(159,false,true,false),(159,true,false,false)]
theorem known132 : ∀ k∈keys132, (k.1=132 ∧ k.2.2.2=true) ∨ Upper table (into 132 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u917 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u918 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u905 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u919 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u903 sub14) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u920 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))))
def keys133 : List Key := [(133,true,true,true),(133,false,true,true),(133,true,false,true),(133,false,false,true),(146,true,true,false),(146,false,false,false),(147,true,true,true),(147,false,false,true)]
theorem known133 : ∀ k∈keys133, (k.1=133 ∧ k.2.2.2=true) ∨ Upper table (into 133 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u925 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u926 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u927 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u928 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys134 : List Key := [(134,true,true,true),(134,false,true,true),(134,true,false,true),(134,false,false,true),(146,false,true,true),(146,true,false,true),(147,false,true,false),(147,true,false,false)]
theorem known134 : ∀ k∈keys134, (k.1=134 ∧ k.2.2.2=true) ∨ Upper table (into 134 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u933 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u927 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u934 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u925 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys135 : List Key := [(135,true,true,true),(135,false,true,true),(135,true,false,true),(135,false,false,true)]
theorem known135 : ∀ k∈keys135, (k.1=135 ∧ k.2.2.2=true) ∨ Upper table (into 135 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys136 : List Key := [(136,true,true,true),(136,false,true,true),(136,true,false,true),(136,false,false,true),(161,false,true,false),(161,true,false,false),(162,false,true,true),(162,true,false,true)]
theorem known136 : ∀ k∈keys136, (k.1=136 ∧ k.2.2.2=true) ∨ Upper table (into 136 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u943 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u944 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u945 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u946 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys137 : List Key := [(137,true,true,true),(137,false,true,true),(137,true,false,true),(137,false,false,true),(161,true,true,true),(161,false,false,true),(162,true,true,false),(162,false,false,false)]
theorem known137 : ∀ k∈keys137, (k.1=137 ∧ k.2.2.2=true) ∨ Upper table (into 137 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u951 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u945 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u952 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u943 sub15) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def menu22 : List Block := [(132,keys132),(133,keys133),(134,keys134),(135,keys135),(136,keys136),(137,keys137)]
theorem rootKnown22 : ∀ b∈menu22, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known132 (all_cons known133 (all_cons known134 (all_cons known135 (all_cons known136 (all_cons known137 (all_nil))))))
#print axioms rootKnown22
end KT84.Tab86
