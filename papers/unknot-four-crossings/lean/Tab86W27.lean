import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 162 to 167, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys162 : List Key := [(162,true,true,true),(162,false,true,true),(162,true,false,true),(162,false,false,true)]
theorem known162 : ∀ k∈keys162, (k.1=162 ∧ k.2.2.2=true) ∨ Upper table (into 162 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys163 : List Key := [(163,true,true,true),(163,false,true,true),(163,true,false,true),(163,false,false,true)]
theorem known163 : ∀ k∈keys163, (k.1=163 ∧ k.2.2.2=true) ∨ Upper table (into 163 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys164 : List Key := [(164,true,true,true),(164,false,true,true),(164,true,false,true),(164,false,false,true)]
theorem known164 : ∀ k∈keys164, (k.1=164 ∧ k.2.2.2=true) ∨ Upper table (into 164 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys165 : List Key := [(165,true,true,true),(165,false,true,true),(165,true,false,true),(165,false,false,true)]
theorem known165 : ∀ k∈keys165, (k.1=165 ∧ k.2.2.2=true) ∨ Upper table (into 165 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys166 : List Key := [(166,true,true,true),(166,false,true,true),(166,true,false,true),(166,false,false,true)]
theorem known166 : ∀ k∈keys166, (k.1=166 ∧ k.2.2.2=true) ∨ Upper table (into 166 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys167 : List Key := [(167,true,true,true),(167,false,true,true),(167,true,false,true),(167,false,false,true)]
theorem known167 : ∀ k∈keys167, (k.1=167 ∧ k.2.2.2=true) ∨ Upper table (into 167 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu27 : List Block := [(162,keys162),(163,keys163),(164,keys164),(165,keys165),(166,keys166),(167,keys167)]
theorem rootKnown27 : ∀ b∈menu27, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known162 (all_cons known163 (all_cons known164 (all_cons known165 (all_cons known166 (all_cons known167 (all_nil))))))
#print axioms rootKnown27
end KT84.Tab86
