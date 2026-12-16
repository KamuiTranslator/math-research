import Tab86T
import Wide

namespace KT84.Tab86
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast KT84.Cap86Row KT84.RootII
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Root type II insertions with first gap 48 to 53, for Wide.wide.
   Generated from P1, SHA-256 973720ab042065d6c873c676b79b8a9d729f7e70f5a1e5930d6e910f1f14554c. -/
def keys48 : List Key := [(48,true,true,true),(48,false,true,true),(48,true,false,true),(48,false,false,true),(64,true,true,true),(64,false,false,true),(74,false,true,true),(74,true,false,true),(75,false,true,false),(75,true,false,false)]
theorem known48 : ∀ k∈keys48, (k.1=48 ∧ k.2.2.2=true) ∨ Upper table (into 48 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u917 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u918 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u905 sub15) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u919 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u903 sub14) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u920 sub15) (by decide +kernel))) (all_nil))))))))))
def keys49 : List Key := [(49,true,true,true),(49,false,true,true),(49,true,false,true),(49,false,false,true),(62,true,true,false),(62,false,false,false),(63,true,true,true),(63,false,false,true)]
theorem known49 : ∀ k∈keys49, (k.1=49 ∧ k.2.2.2=true) ∨ Upper table (into 49 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u925 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u926 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u927 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u928 sub15) (by decide +kernel))) (all_nil))))))))
def keys50 : List Key := [(50,true,true,true),(50,false,true,true),(50,true,false,true),(50,false,false,true),(62,false,true,true),(62,true,false,true),(63,false,true,false),(63,true,false,false)]
theorem known50 : ∀ k∈keys50, (k.1=50 ∧ k.2.2.2=true) ∨ Upper table (into 50 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u933 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u927 sub15) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u934 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u925 sub15) (c:=0) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def keys51 : List Key := [(51,true,true,true),(51,false,true,true),(51,true,false,true),(51,false,false,true)]
theorem known51 : ∀ k∈keys51, (k.1=51 ∧ k.2.2.2=true) ∨ Upper table (into 51 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_nil))))
def keys52 : List Key := [(52,true,true,true),(52,false,true,true),(52,true,false,true),(52,false,false,true),(77,false,true,false),(77,true,false,false),(78,false,true,true),(78,true,false,true)]
theorem known52 : ∀ k∈keys52, (k.1=52 ∧ k.2.2.2=true) ∨ Upper table (into 52 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u943 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u944 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u945 sub15) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u946 sub15) (by decide +kernel))) (all_nil))))))))
def keys53 : List Key := [(53,true,true,true),(53,false,true,true),(53,true,false,true),(53,false,false,true),(77,true,true,true),(77,false,false,true),(78,true,true,false),(78,false,false,false)]
theorem known53 : ∀ k∈keys53, (k.1=53 ∧ k.2.2.2=true) ∨ Upper table (into 53 k) :=
  all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inl ⟨rfl,rfl⟩) (all_cons (Or.inr (KT84.Cap86Row.literal (u951 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u945 sub15) (c:=0) (by decide +kernel) (by decide +kernel))) (all_cons (Or.inr (KT84.Cap86Row.literal (u952 sub15) (by decide +kernel))) (all_cons (Or.inr (reach (u943 sub15) (c:=0) (by decide +kernel) (by decide +kernel))) (all_nil))))))))
def menu8 : List Block := [(48,keys48),(49,keys49),(50,keys50),(51,keys51),(52,keys52),(53,keys53)]
theorem rootKnown8 : ∀ b∈menu8, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k) :=
  all_cons known48 (all_cons known49 (all_cons known50 (all_cons known51 (all_cons known52 (all_cons known53 (all_nil))))))
#print axioms rootKnown8
end KT84.Tab86
