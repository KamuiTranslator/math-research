import SimpleCurl

namespace KT84.DoubleSide
set_option maxRecDepth 20000
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Kernel KT84.Peel
open KT84.CutMark (cut)
open KT84.RootCurl (Curl85)
open KT84.ProjectIII (Interior)

def MarkOf (parent x : Diagram) := ∃ k s h, Same x (mark (cut parent k) s h)

def Double (x : Diagram) := ∃ parent : Cell, Curl85 parent.val ∧ MarkOf parent.val x

theorem cutData {d : Diagram} (v : Valid d) (k : Nat) : KT84.LocalCarry.Data (cut d k) :=
  ⟨v.1,KT84.CutMark.incidence d k (KT84.LocalInventory.of_valid v)⟩

theorem markedData {d : Diagram} (v : Valid d) (k : Nat) (p h : Bool) : KT84.LocalCarry.Data (mark (cut d k) p h) :=
  ⟨KT84.CutMark.signed v k p h,KT84.LocalInventory.mark (cutData v k).inventory p h⟩

/-- A raw triangle projects before constructing or validating its
    output. Only the positive-width simple parent and its actual
    signed inventory enter. -/
theorem project {d x : Diagram} (vd : Valid d) (raw : KT84.LocalCarry.Data x)
    (form : MarkOf d x) (width : 2≤(decode d).length) (pos : 0<crossings d)
    (simple : KT84.RootShadow.Simple (decode d)) {p q r : Nat} (tri : triangle x p q r=true) :
    ∃ a b c, triangle d a b c=true := by
  obtain ⟨k,s,h,eq⟩ := form
  let low := cut d k
  have ready : KT84.LocalCarry.Data low := cutData vd k
  obtain ⟨P,Q,R,ok,_⟩ := KT84.LocalCarry.carried raw (markedData vd k s h) eq tri
  have idn := KT84.CutMark.same d k
  have ly := orbit_length idn.1
  obtain ⟨a,b,w,old⟩ := KT84.AllKinkDown.ends (w:=decode low) (by change 2≤(decode (cut d k)).length; omega)
  rcases KT84.NormalSide.alternative ready s h old ok with ⟨ip,iq,ir⟩|shadow
  · change triangle (mark low s h) P Q R=true at ok
    rw [KT84.ProjectIII.triangle_eq (d:=low) s h (KT84.CutMark.valid_labels vd k) pos ip iq ir] at ok
    obtain ⟨A,B,C,good,_⟩ := KT84.LocalCarry.carried ready (KT84.LocalCarry.of_valid vd) (KT84.Equivalence.same_sym idn) ok
    exact ⟨A,B,C,good⟩
  · have still : KT84.RootShadow.Simple (decode low) := KT84.SimpleCurl.orbit idn.1 simple
    exact (KT84.RootShadow.separated (old ▸ still) shadow).elim

theorem raw85 {x : Diagram} (raw : KT84.LocalCarry.Data x) (curl : Curl85 x) {p q r : Nat}
    (tri : triangle x p q r=true) : False := by
  obtain ⟨a,b,c,test⟩ := project (d:=d84) rootCell.property raw curl (by change 2≤168; decide) (by change 0<84; decide)
    KT84.RootShadow.root_simple tri
  exact List.not_mem_nil (KT84.Side07.sound KT84.RootSites.root_scan test)

theorem raw86 {x : Diagram} (raw : KT84.LocalCarry.Data x) (shell : Double x) {p q r : Nat}
    (tri : triangle x p q r=true) : False := by
  obtain ⟨parent,old,eq⟩ := shell
  have rank := KT84.RootCurl.curl_rank old
  have span := KT84.StoredFold.span parent.property (by omega)
  have width : 2≤(decode parent.val).length := by simp only [decode,List.length_map]; omega
  obtain ⟨a,b,c,yes⟩ := project parent.property raw eq width (by omega) (KT84.SimpleCurl.all old) tri
  exact raw85 (KT84.LocalCarry.of_valid parent.property) old yes

theorem no_third {x y : Diagram} (shell : Double x) (move : relation.third x y) : False := by
  obtain ⟨a,b,c,tri,_⟩ := KT84.TriangleCarry.all_third _ _ move
  exact raw86 (KT84.LocalCarry.of_valid move.1) shell tri

#print axioms project
#print axioms raw85
#print axioms raw86
#print axioms no_third
end KT84.DoubleSide
