import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 150 to 155, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys150 : List Key := [(150,true,true,true),(150,false,true,true),(150,true,false,true),(150,false,false,true)]
theorem known150 : ∀ k∈keys150, (k.1=150 ∧ k.2.2.2=true) ∨ Upper table (into 150 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys151 : List Key := [(151,true,true,true),(151,false,true,true),(151,true,false,true),(151,false,false,true)]
theorem known151 : ∀ k∈keys151, (k.1=151 ∧ k.2.2.2=true) ∨ Upper table (into 151 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys152 : List Key := [(152,true,true,true),(152,false,true,true),(152,true,false,true),(152,false,false,true),(165,true,true,false),(165,false,false,false),(166,true,true,true),(166,false,false,true)]
theorem known152 : ∀ k∈keys152, (k.1=152 ∧ k.2.2.2=true) ∨ Upper table (into 152 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1052 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1053 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1054 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1055 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys153 : List Key := [(153,true,true,true),(153,false,true,true),(153,true,false,true),(153,false,false,true),(165,false,true,true),(165,true,false,true),(166,false,true,false),(166,true,false,false)]
theorem known153 : ∀ k∈keys153, (k.1=153 ∧ k.2.2.2=true) ∨ Upper table (into 153 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (reach (u1055 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1060 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1053 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (reach (u1061 sub17) (c:=88) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys154 : List Key := [(154,true,true,true),(154,false,true,true),(154,true,false,true),(154,false,false,true)]
theorem known154 : ∀ k∈keys154, (k.1=154 ∧ k.2.2.2=true) ∨ Upper table (into 154 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys155 : List Key := [(155,true,true,true),(155,false,true,true),(155,true,false,true),(155,false,false,true)]
theorem known155 : ∀ k∈keys155, (k.1=155 ∧ k.2.2.2=true) ∨ Upper table (into 155 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def menu25 : List Block := [(150,keys150),(151,keys151),(152,keys152),(153,keys153),(154,keys154),(155,keys155)]
theorem rootKnown25 : ∀ b∈menu25, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known150 (all_cons known151 (all_cons known152 (all_cons known153 (all_cons known154 (all_cons known155 (all_nil))))))
#print axioms rootKnown25
end KT84.Tab86
