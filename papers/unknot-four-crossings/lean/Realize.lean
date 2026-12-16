import Uncurl
import Normal
import Representative

/- A word whose curl extension is drawn by a valid diagram is itself drawn
   by a valid diagram. The smaller diagram is written down from the word
   and Uncurl supplies its sphere check. -/
namespace KT84.Realize
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Peel (mark labelsOK tag)
open KT84.Equivalence (same_sym)

def code (v : Visit) : Int := if v.over=true then (v.name : Int) else -(v.name : Int)

def sheet (w : Word) (i : Nat) : Int := if w.any (fun u => u.name==i+1 && u.hand)=true then 1 else -1

def realize (w : Word) (n : Nat) : Diagram := ⟨w.map code,(List.range n).map (sheet w)⟩

def Coherent (w : Word) : Prop := ∀ u∈w, ∀ v∈w, u.name=v.name → u.hand=v.hand

theorem code_abs (v : Visit) : (code v).natAbs=v.name := by
  obtain ⟨k,p,g⟩ := v
  cases p with
  | true =>
    change ((k : Int)).natAbs=k
    omega
  | false =>
    change (-(k : Int)).natAbs=k
    omega

theorem code_over {v : Visit} (pos : 0<v.name) : decide (code v>0)=v.over := by
  obtain ⟨k,p,g⟩ := v
  change 0<k at pos
  cases p with
  | true => exact decide_eq_true (show (k : Int)>0 by omega)
  | false => exact decide_eq_false (show ¬(-(k : Int))>0 by omega)

theorem sheet_read {w : Word} (same : Coherent w) {v : Visit} (hv : v∈w) (pos : 0<v.name) :
    sheet w (v.name-1)=if v.hand=true then 1 else -1 := by
  have e : v.name-1+1=v.name := by omega
  have key : w.any (fun u => u.name==v.name && u.hand)=v.hand := by
    cases g : v.hand with
    | true => exact List.any_eq_true.mpr ⟨v,hv,by simp [g]⟩
    | false =>
      cases yes : w.any (fun u => u.name==v.name && u.hand) with
      | false => rfl
      | true =>
        obtain ⟨u,hu,ok⟩ := List.any_eq_true.mp yes
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        have s := same u hu v hv ok.1
        rw [ok.2,g] at s
        cases s
  unfold sheet
  rw [e,key]

theorem read {w : Word} {n : Nat} (pos : ∀ v∈w, 0<v.name ∧ v.name≤n) (same : Coherent w) :
    decode (realize w n)=w := by
  have each : ∀ v∈w, KT84.Peel.visit ((List.range n).map (sheet w)) (code v)=v := by
    intro v hv
    obtain ⟨lo,hi⟩ := pos v hv
    have idx : v.name-1<n := by omega
    have bit : (((List.range n).map (sheet w))[v.name-1]?.getD 0)=if v.hand=true then 1 else -1 := by
      rw [List.getElem?_map,List.getElem?_range idx]
      exact sheet_read same hv lo
    have shape : KT84.Peel.visit ((List.range n).map (sheet w)) (code v)=
        ⟨(code v).natAbs,decide (code v>0),
          decide ((((List.range n).map (sheet w))[(code v).natAbs-1]?.getD 0)>0)⟩ := rfl
    rw [shape,code_over lo,code_abs,bit]
    obtain ⟨k,p,g⟩ := v
    cases g <;> rfl
  change (w.map code).map (KT84.Peel.visit ((List.range n).map (sheet w)))=w
  rw [List.map_map]
  calc
    w.map (KT84.Peel.visit ((List.range n).map (sheet w)) ∘ code)=w.map id :=
      List.map_congr_left each
    _ = w := by simp

theorem coherent_decode (d : Diagram) : Coherent (decode d) := by
  have each : ∀ v∈decode d, v.hand=decide ((d.hands[v.name-1]?.getD 0)>0) := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    rfl
  intro u hu v hv e
  rw [each u hu,each v hv,e]

theorem front {l : Word} {f g : Nat → Nat} {m : Nat} {p h : Bool}
    (eq : loopPair m p h=l.map (renamed f)) (back : ∀ t∈l, g (f t.name)=t.name) :
    ∃ k, l=loopPair k p h ∧ f k=m := by
  cases l with
  | nil => simp [loopPair] at eq
  | cons u l =>
    cases l with
    | nil => simp [loopPair] at eq
    | cons v l =>
      cases l with
      | cons x l => simp [loopPair] at eq
      | nil =>
        have s := back u (by simp)
        have t := back v (by simp)
        have two : [(⟨m,p,h⟩ : Visit),⟨m,!p,h⟩]=[renamed f u,renamed f v] := eq
        obtain ⟨one,rest⟩ := List.cons.inj two
        obtain ⟨other,_⟩ := List.cons.inj rest
        have nu : m=f u.name := congrArg Visit.name one
        have nv : m=f v.name := congrArg Visit.name other
        have pu : p=u.over := congrArg Visit.over one
        have pv : (!p)=v.over := congrArg Visit.over other
        have hu : h=u.hand := congrArg Visit.hand one
        have hv : h=v.hand := congrArg Visit.hand other
        have names : v.name=u.name :=
          t.symm.trans ((congrArg g (nv.symm.trans nu)).trans s)
        refine ⟨u.name,?_,nu.symm⟩
        have first : u=⟨u.name,p,h⟩ := (congr (congrArg (Visit.mk u.name) pu) hu).symm
        have second : v=⟨u.name,!p,h⟩ := congr (congr (congrArg Visit.mk names) pv.symm) hv.symm
        have pairs : loopPair u.name p h=[⟨u.name,p,h⟩,⟨u.name,!p,h⟩] := rfl
        rw [pairs,← first,← second]

/-- Exchange of two crossing names. -/
def trade (c k j : Nat) : Nat := if j=c then k else if j=k then c else j

theorem trade_inj {c k a b : Nat} (e : trade c k a=trade c k b) : a=b := by
  unfold trade at e
  split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> omega

theorem trade_new (c k : Nat) : trade c k k=c := by
  unfold trade
  by_cases e : k=c
  · rw [if_pos e]
    exact e
  · rw [if_neg e,if_pos rfl]

theorem trade_old {c k j : Nat} (ne : j≠k) (low : 0<j) (cap : j≤c) (lowK : 0<k) (capK : k≤c) :
    0<trade c k j ∧ trade c k j≤c-1 := by
  unfold trade
  by_cases e : j=c
  · rw [if_pos e]
    omega
  · rw [if_neg e,if_neg ne]
    omega

theorem mark_rank (d : Diagram) (p h : Bool) : crossings (mark d p h)=crossings d+1 := by
  simp [mark,crossings]

theorem signs (w : Word) (n : Nat) (p h : Bool) : validSigns (mark (realize w n) p h)=true := by
  unfold validSigns
  apply List.all_eq_true.mpr
  intro z hz
  change z∈(List.range n).map (sheet w)++[KT84.Peel.sign h] at hz
  apply decide_eq_true
  rcases List.mem_append.mp hz with old|new
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
    unfold sheet
    split
    · exact .inl rfl
    · exact .inr rfl
  · have e : z=KT84.Peel.sign h := by simpa using new
    rw [e]
    cases h
    · exact .inr rfl
    · exact .inl rfl

theorem drop {hi : Cell} {w : Word} {m : Nat} {p h : Bool} (big : View hi.val (loopPair m p h++w))
    (fresh : ∀ v∈w, v.name≠m) (high : 1<crossings hi.val) : ∃ lo : Cell, View lo.val w := by
  obtain ⟨_,⟨a,b,src,rfl⟩,f,g,dst,back⟩ := KT84.Normal.single_cut big.1
  obtain ⟨l,r,whole,left,right⟩ := KT84.Normal.split_map f (b++a) (loopPair m p h) w dst.symm
  rw [whole] at back
  obtain ⟨k,loop,image⟩ := front left (fun t ht => back t (List.mem_append.mpr (.inl ht)))
  have inside : ∀ z∈l++r, z∈decode hi.val := by
    intro z hz
    rw [← whole] at hz
    rw [src]
    exact (KT84.Normal.cut_mem (show KT84.Normal.Cut (a++b) (b++a) from ⟨a,b,rfl,rfl⟩) z).mpr hz
  have bounds : ∀ z∈l++r, 0<z.name ∧ z.name≤crossings hi.val := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (inside z hz)
    exact KT84.Inventory.labels hi.property t ht
  have kin : (⟨k,p,h⟩ : Visit)∈l++r := by
    rw [loop]
    simp [loopPair]
  have kb : 0<k ∧ k≤crossings hi.val := bounds _ kin
  have avoid : ∀ z∈r, z.name≠k := by
    intro z hz e
    have target : renamed f z∈w := by
      rw [right]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    apply fresh _ target
    change f z.name=m
    rw [e,image]
  let c := crossings hi.val
  let s := trade c k
  let q := r.map (renamed s)
  have pos : ∀ v∈q, 0<v.name ∧ v.name≤c-1 := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    have b := bounds z (List.mem_append.mpr (.inr hz))
    exact trade_old (avoid z hz) b.1 b.2 kb.1 kb.2
  have same : Coherent q := by
    intro u hu v hv e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    have names : x.name=y.name := trade_inj (c:=c) (k:=k) (a:=x.name) (b:=y.name) e
    exact coherent_decode hi.val x (inside x (List.mem_append.mpr (.inr hx))) y
      (inside y (List.mem_append.mpr (.inr hy))) names
  let lo := realize q (c-1)
  have word : decode lo=q := read pos same
  have card : crossings lo=c-1 := by simp [lo,realize,crossings]
  have above : 1<c := high
  have lab : labelsOK lo := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    rw [code_abs,card]
    exact pos v hv
  have labels : labelsOK (mark lo p h) := by
    intro z hz
    change z∈lo.visits++[tag (crossings lo) p,tag (crossings lo) (!p)] at hz
    rw [mark_rank]
    rcases List.mem_append.mp hz with old|new
    · have b := lab z old
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
      rcases new with e|e
      · rw [e,KT84.Peel.tag_abs]
        omega
      · rw [e,KT84.Peel.tag_abs]
        omega
  have top : crossings lo+1=c := by omega
  have renamedAll : (l++r).map (renamed s)=loopPair c p h++q := by
    have first : (loopPair k p h).map (renamed s)=loopPair c p h := by
      have t := trade_new c k
      change [(⟨trade c k k,p,h⟩ : Visit),⟨trade c k k,!p,h⟩]=[⟨c,p,h⟩,⟨c,!p,h⟩]
      rw [t]
    calc
      (l++r).map (renamed s)=l.map (renamed s)++r.map (renamed s) := List.map_append ..
      _ = (loopPair k p h).map (renamed s)++r.map (renamed s) := by rw [loop]
      _ = loopPair c p h++q := congrArg (fun t => t++q) first
  have drawn : decode (mark lo p h)=q++loopPair c p h := by
    rw [KT84.Peel.decode_mark lo p h lab,word,top]
  have path : Orbit (decode hi.val) (decode (mark lo p h)) := by
    have one : Orbit (decode hi.val) (l++r) := by
      rw [src,← whole]
      exact .cut a b
    have two : Orbit (l++r) (loopPair c p h++q) := by
      rw [← renamedAll]
      exact .relabel _ _ (fun u _ v _ e => trade_inj (c:=c) (k:=k) (a:=u.name) (b:=v.name) e)
    rw [drawn]
    exact (one.chain two).chain (.cut _ _)
  have idn : Same hi.val (mark lo p h) := ⟨path,by rw [mark_rank]; exact top.symm⟩
  have good := KT84.Representative.valid hi.property idn (signs q (c-1) p h) labels
  have valid := KT84.Uncurl.valid good lab (by omega)
  refine ⟨⟨lo,valid⟩,?_,?_⟩
  · change Orbit (decode lo) w
    rw [word,right]
    have down : Orbit r q := .relabel r s (fun u _ v _ e => trade_inj (c:=c) (k:=k) (a:=u.name) (b:=v.name) e)
    have over : Orbit r (r.map (renamed f)) := by
      apply Orbit.relabel
      intro u hu v hv e
      have x := back u (List.mem_append.mpr (.inr hu))
      have y := back v (List.mem_append.mpr (.inr hv))
      rw [e] at x
      exact x.symm.trans y
    exact down.sym.chain over
  · have size := big.2
    rw [List.length_append] at size
    have pair : (loopPair m p h).length=2 := rfl
    have same : c=crossings hi.val := rfl
    change w.length=2*crossings lo
    omega

#print axioms read
#print axioms front
#print axioms drop
end KT84.Realize
