import GapSide
import GapFloor

namespace KT84.GapBirth
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.GapErase KT84.GapBlock KT84.Guarded
open KT84.Normal (align)
open KT84.CutMark (cut)
open KT84.Peel (mark)

theorem tail_agree {fill other : Arc → Word} {o a : Visit} {u : Word}
    (agree : ∀ e∈trail a (u++[o]), fill e=other e) : tailWord fill o a u=tailWord other o a u := by
  induction u generalizing a with
  | nil => exact agree (a,o) (by simp [trail])
  | cons b u ih =>
    have first := agree (a,b) (by simp [trail])
    have rest := ih (a:=b) (fun e he => agree e (by simp [trail,he]))
    simp [tailWord,first,rest]

/-- Every cut point of the linear part lies in one gap, and a block put
    there changes that fill only. -/
theorem tail_insert {fill : Arc → Word} {o a : Visit} {u P S L : Word}
    (uniq : (trail a (u++[o])).Nodup) (split : tailWord fill o a u=P++S) :
    ∃ g∈trail a (u++[o]), ∃ X Y : Word, fill g=X++Y ∧
      tailWord (fun e => if e=g then X++L++Y else fill e) o a u=P++L++S := by
  induction u generalizing a P with
  | nil => exact ⟨(a,o),by simp [trail],P,S,split,by simp [tailWord]⟩
  | cons b u ih =>
    have uniq' : ((a,b)::trail b (u++[o])).Nodup := uniq
    obtain ⟨notFirst,once⟩ := List.nodup_cons.mp uniq'
    have split' : fill (a,b)++(b::tailWord fill o b u)=P++S := split
    have opened (w : Word) : tailWord (fun e => if e=(a,b) then w else fill e) o a (b::u)=
        w++(b::tailWord fill o b u) := by
      have rest : tailWord (fun e => if e=(a,b) then w else fill e) o b u=tailWord fill o b u := by
        apply tail_agree
        intro e he
        have out : e≠(a,b) := by intro same; exact notFirst (same ▸ he)
        simp [out]
      simp [tailWord,rest]
    rcases align (fill (a,b)) (b::tailWord fill o b u) P S split' with ⟨l,hp,hs⟩|⟨l,hf,hs⟩
    · cases l with
      | nil =>
        have whole : S=b::tailWord fill o b u := hs.symm
        refine ⟨(a,b),by simp [trail],fill (a,b),[],by simp,?_⟩
        rw [opened,hp,whole]
        simp
      | cons z l =>
        have flat : b::tailWord fill o b u=z::(l++S) := hs
        have bz : b=z := (List.cons.inj flat).1
        have tail : tailWord fill o b u=l++S := (List.cons.inj flat).2
        obtain ⟨g,hg,X,Y,fg,new⟩ := ih once tail
        have other : (a,b)≠g := by intro eq; exact notFirst (eq.symm ▸ hg)
        refine ⟨g,by simp [trail,hg],X,Y,fg,?_⟩
        have step : tailWord (fun e => if e=g then X++L++Y else fill e) o a (b::u)=
            fill (a,b)++(b::(l++L++S)) := by
          rw [← new]
          simp [tailWord,other]
        rw [step,hp,← bz]
        simp
    · refine ⟨(a,b),by simp [trail],P,l,hf,?_⟩
      rw [opened,hs]
      simp

/-- Insert a block that uses one unused name at any point behind the
    first root visit. -/
theorem insert_block {c : Chart} {P S L : Word} {m : Nat} (shape : c.word=P++S) (front : P≠[]) (big : 84<m)
    (fresh : ∀ v∈c.word, v.name≠m) (one : ∀ v∈L, v.name=m) : ∃ c' : Chart, c'.word=P++L++S := by
  have core : ∃ g∈ring (decode d84), ∃ X Y : Word, c.fill g=X++Y ∧
      inflate (fun e => if e=g then X++L++Y else c.fill e) (decode d84)=P++L++S := by
    have once := root_nodup
    have shown : inflate c.fill (decode d84)=P++S := shape
    revert once shown
    generalize decode d84 = w
    intro once shown
    cases w with
    | nil =>
      have gone : P++S=[] := shown.symm
      cases P with
      | nil => exact (front rfl).elim
      | cons z P => simp at gone
    | cons a u =>
      cases P with
      | nil => exact (front rfl).elim
      | cons z P =>
        have flat : a::tailWord c.fill a a u=z::(P++S) := shown
        have az : a=z := (List.cons.inj flat).1
        have tail : tailWord c.fill a a u=P++S := (List.cons.inj flat).2
        have once' : (trail a (u++[a])).Nodup := once
        obtain ⟨g,hg,X,Y,fg,new⟩ := tail_insert (L:=L) once' tail
        refine ⟨g,hg,X,Y,fg,?_⟩
        have flat' : a::tailWord (fun e => if e=g then X++L++Y else c.fill e) a a u=z::(P++L++S) := by
          rw [new,az]
        exact flat'.trans (by simp)
  obtain ⟨g,_,X,Y,fg,word⟩ := core
  have inWord {a : Arc} (ha : a∈ring (decode d84)) {v : Visit} (hv : v∈c.fill a) : v∈c.word := by
    obtain ⟨pre,post,old,_⟩ := patch c a ha
    rw [old]
    simp [hv]
  have priv : ∀ a∈ring (decode d84), ∀ v∈(if a=g then X++L++Y else c.fill a),
      84<v.name ∧ (if v.name=m then g else c.owner v.name)=a := by
    intro a ha v hv
    have keep (known : v∈c.fill a) : 84<v.name ∧ (if v.name=m then g else c.owner v.name)=a := by
      rw [if_neg (fresh v (inWord ha known))]
      exact c.privateNames a ha v known
    by_cases same : a=g
    · rw [if_pos same] at hv
      rcases List.mem_append.mp hv with left|hY
      · rcases List.mem_append.mp left with hX|hL
        · exact keep (by rw [same,fg]; exact List.mem_append.mpr (.inl hX))
        · have nm := one v hL
          refine ⟨by rw [nm]; exact big,?_⟩
          rw [if_pos nm]
          exact same.symm
      · exact keep (by rw [same,fg]; exact List.mem_append.mpr (.inr hY))
    · rw [if_neg same] at hv
      exact keep hv
  exact ⟨⟨fun e => if e=g then X++L++Y else c.fill e,fun k => if k=m then g else c.owner k,priv⟩,word⟩

theorem nonempty (c : Chart) : c.word≠[] := by
  intro empty
  have lower := KT84.GapFloor.width c
  rw [empty,KT84.GapFloor.root_width] at lower
  simp at lower

theorem insert_cut {c : Chart} {A B X Y L : Word} {m : Nat} (joined : A++B=X++Y) (dst : c.word=Y++X)
    (big : 84<m) (fresh : ∀ v∈c.word, v.name≠m) (one : ∀ v∈L, v.name=m) : FamilyWord (A++L++B) := by
  have any {P S : Word} (shape : c.word=P++S) : FamilyWord (P++L++S) := by
    cases P with
    | nil =>
      have whole : c.word=S := shape
      obtain ⟨c',eq⟩ := insert_block (P:=c.word) (S:=[]) (List.append_nil _).symm (nonempty c) big fresh one
      refine ⟨c',?_⟩
      rw [eq,whole]
      have swap := Orbit.cut L S
      simpa using swap
    | cons z P =>
      obtain ⟨c',eq⟩ := insert_block shape (by simp) big fresh one
      refine ⟨c',?_⟩
      rw [eq]
      exact .refl _
  rcases align A B X Y joined with ⟨l,hx,hb⟩|⟨l,ha,hy⟩
  · have shape : c.word=(Y++A)++l := by rw [dst,hx]; simp
    have swap := Orbit.cut (A++L++l) Y
    have path : Orbit (A++L++B) ((Y++A)++L++l) := by rw [hb]; simpa using swap
    exact (KT84.GapErase.carry path).mpr (any shape)
  · have shape : c.word=l++(B++X) := by rw [dst,hy]; simp
    have swap := Orbit.cut X (l++L++B)
    have path : Orbit (A++L++B) (l++L++(B++X)) := by rw [ha]; simpa using swap
    exact (KT84.GapErase.carry path).mpr (any shape)

theorem top_name (w : Word) : ∃ N : Nat, ∀ v∈w, v.name<N := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons a w ih =>
    obtain ⟨N,all⟩ := ih
    refine ⟨N+a.name+1,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with first|rest
    · rw [first]
      omega
    · have small := all v rest
      omega

/-- A type I birth at every position, sign and hand stays in the family. -/
theorem ri_word {w : Word} {n : Nat} (inside : FamilyWord w) (bound : Bounded w n) (i : Nat) (p q : Bool) :
    FamilyWord (addI w n i p q) := by
  obtain ⟨c,f,cut,inj⟩ := KT84.GapSide.present inside
  obtain ⟨N,below⟩ := top_name c.word
  obtain ⟨m,mdef⟩ : ∃ m : Nat, m=N+85 := ⟨_,rfl⟩
  have fresh : ∀ v∈c.word, v.name≠m := by
    intro v hv
    have small := below v hv
    omega
  obtain ⟨F,hit,agree⟩ : ∃ F : Nat → Nat, F (n+1)=m ∧ ∀ k : Nat, k≠n+1 → F k=f k :=
    ⟨fun k => if k=n+1 then m else f k,if_pos rfl,fun _ h => if_neg h⟩
  have low {v : Visit} (hv : v∈w) : v.name≠n+1 := by
    have le := bound v hv
    omega
  have same (z : Word) (sub : ∀ v∈z, v∈w) : z.map (renamed F)=z.map (renamed f) := by
    apply List.map_congr_left
    intro v hv
    have eq := agree _ (low (sub v hv))
    simp only [renamed,eq]
  have loop : (loopPair (n+1) p q).map (renamed F)=loopPair m p q := by simp [loopPair,renamed,hit]
  have image : (addI w n i p q).map (renamed F)=
      (w.take i).map (renamed f)++loopPair m p q++(w.drop i).map (renamed f) := by
    unfold addI
    rw [List.map_append,List.map_append,loop,same (w.take i) (fun _ h => List.mem_of_mem_take h),
      same (w.drop i) (fun _ h => List.mem_of_mem_drop h)]
  have kind {u : Visit} (hu : u∈addI w n i p q) : u∈w ∨ u.name=n+1 := by
    unfold addI at hu
    rcases List.mem_append.mp hu with left|right
    · rcases List.mem_append.mp left with before|new
      · exact .inl (List.mem_of_mem_take before)
      · right
        simp only [loopPair,List.mem_cons,List.not_mem_nil,or_false] at new
        rcases new with eq|eq
        · exact congrArg Visit.name eq
        · exact congrArg Visit.name eq
    · exact .inl (List.mem_of_mem_drop right)
  have old {u : Visit} (hu : u∈w) : F u.name≠m := by
    rw [agree _ (low hu)]
    exact fresh (renamed f u) ((KT84.Normal.cut_mem cut _).mp (List.mem_map.mpr ⟨u,hu,rfl⟩))
  have injF : ∀ u∈addI w n i p q, ∀ v∈addI w n i p q, F u.name=F v.name → u.name=v.name := by
    intro u hu v hv eq
    rcases kind hu with a|a <;> rcases kind hv with b|b
    · rw [agree _ (low a),agree _ (low b)] at eq
      exact inj u a v b eq
    · rw [b,hit] at eq
      exact (old a eq).elim
    · rw [a,hit] at eq
      exact (old b eq.symm).elim
    · exact a.trans b.symm
  apply (KT84.GapErase.carry (Orbit.relabel _ F injF)).mpr
  rw [image]
  obtain ⟨X,Y,src,dst⟩ := cut
  have joined : (w.take i).map (renamed f)++(w.drop i).map (renamed f)=X++Y := by
    rw [← List.map_append,List.take_append_drop]
    exact src
  apply insert_cut joined dst (by omega : 84<m) fresh
  intro v hv
  simp only [loopPair,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with eq|eq
  · exact congrArg Visit.name eq
  · exact congrArg Visit.name eq

theorem ri {lo hi : Diagram} {w : Word} {i : Nat} {p q : Bool} (inside : Family lo)
    (src : Base lo w) (dst : View hi (addI w (crossings lo) i p q)) : Family hi :=
  (KT84.GapErase.carry dst.1).mpr (ri_word ((KT84.GapErase.carry src.1.1).mp inside) src.2 i p q)

/-- A guarded birth that gains at most one crossing is a type I birth. -/
theorem rise_one {x y : Diagram} (inside : Family x) (step : relation.birth x y)
    (rank : crossings y≤crossings x+1) : Family y := by
  cases step.2.2 with
  | @one w i p q src site dst => exact ri inside src dst
  | @two w i g p q r src site dst =>
    have size := dst.2
    rw [addII_length] at size
    have base := src.1.2
    omega

def blank : Visit := ⟨0,false,false⟩
def bare : Chart := ⟨fun _ => [],fun _ => (blank,blank),by intro g _ u hu; simp at hu⟩

theorem tail_bare (o a : Visit) (u : Word) : tailWord (fun _ => ([] : Word)) o a u=u := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => exact congrArg (List.cons b) (ih b)

theorem bare_inflate (w : Word) : inflate (fun _ => ([] : Word)) w=w := by
  cases w with
  | nil => rfl
  | cons a u => exact congrArg (List.cons a) (tail_bare a a u)

theorem root_family : Family d84 := by
  have word : bare.word=decode d84 := bare_inflate (decode d84)
  refine ⟨bare,?_⟩
  rw [word]
  exact .refl _

theorem of_root {x : Diagram} (eq : Same d84 x) : Family x := KT84.GapDown.same eq root_family

theorem marked {d : Diagram} (valid : KT84.Surface.Valid d) (inside : Family d) (k : Nat) (p q : Bool) :
    Family (mark (cut d k) p q) := by
  have labels := KT84.CutMark.valid_labels valid k
  have base : FamilyWord (decode (cut d k)) := (KT84.GapErase.carry (KT84.CutMark.same d k).1).mp inside
  have bounded : Bounded (decode (cut d k)) (crossings (cut d k)) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact (labels z hz).2
  have word := ri_word base bounded (decode (cut d k)).length p q
  have shape : decode (mark (cut d k) p q)=
      addI (decode (cut d k)) (crossings (cut d k)) (decode (cut d k)).length p q := by
    rw [KT84.Peel.decode_mark _ p q labels]
    simp [addI]
  change FamilyWord (decode (mark (cut d k) p q))
  rw [shape]
  exact word

theorem of_curl {x : Diagram} (one : KT84.RootCurl.Curl85 x) : Family x := by
  obtain ⟨k,s,h,eq⟩ := one
  exact KT84.GapDown.same (KT84.Equivalence.same_sym eq) (marked rootCell.property root_family k s h)

theorem of_double {x : Diagram} (two : KT84.DoubleSide.Double x) : Family x := by
  obtain ⟨parent,one,k,p,h,eq⟩ := two
  exact KT84.GapDown.same (KT84.Equivalence.same_sym eq) (marked parent.property (of_curl one) k p h)

#print axioms insert_block
#print axioms ri_word
#print axioms rise_one
#print axioms of_curl
#print axioms of_double
end KT84.GapBirth
