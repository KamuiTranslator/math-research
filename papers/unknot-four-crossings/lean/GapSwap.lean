import GapBlock

namespace KT84.GapSwap
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.GapBlock
open KT84.Kernel (after exch flip3)
open KT84.UndoSwap (σ six)
open KT84.Normal (Cut align cut_sym cut_trans)
open KT84.ShadowEdges (locate read_suffix)
open KT84.OutputTransport (opt_ext flip_word)

theorem root_bound {v : Visit} (mem : v∈decode d84) : v.name≤84 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact (KT84.Inventory.labels KT84.Guarded.rootCell.property i hi).2

/-- A chart is cut at a root visit, so no occupied gap crosses its seam. -/
theorem head_old {c : Chart} {t : Visit} {s : Word} (h : c.word=t::s) : t.name≤84 := by
  have all : ∀ v∈decode d84, v.name≤84 := fun _ mem => root_bound mem
  have shown : inflate c.fill (decode d84)=t::s := h
  clear h
  revert all shown
  generalize decode d84 = w
  intro all shown
  cases w with
  | nil =>
    have bad : ([] : Word)=t::s := shown
    cases bad
  | cons a u =>
    have flat : a::tailWord c.fill a a u=t::s := shown
    have eq : a=t := (List.cons.inj flat).1
    rw [← eq]
    exact all a (by simp)

theorem outside (c : Chart) (g : Arc) {pre post : Word}
    (all : ∀ w : Word, inflate (fun a => if a=g then w else c.fill a) (decode d84)=pre++w++post)
    {t : Visit} (mem : t∈pre ∨ t∈post) (fresh : 84<t.name) : c.owner t.name≠g := by
  have kept : ∀ v∈([] : Word), v∈c.fill g := by simp
  have word : (replace c g [] kept).word=pre++[]++post := all []
  have inside : t∈(replace c g [] kept).word := by
    rw [word]
    simpa using mem
  rcases vertex inside with old|⟨a,ha,new⟩
  · exact (Nat.not_lt_of_ge (root_bound old) fresh).elim
  · intro same
    have put : t∈(if a=g then [] else c.fill a) := new
    by_cases eq : a=g
    · rw [if_pos eq] at put
      simp at put
    · rw [if_neg eq] at put
      exact eq ((c.privateNames a ha t put).2.symm.trans same)

/-- Adjacent fresh visits with the same owner lie in one fill block and
    may be exchanged without changing any owner. -/
theorem swap_inside {c : Chart} {P S : Word} {u v : Visit} {g : Arc}
    (shape : c.word=P++u::v::S) (uf : 84<u.name) (vf : 84<v.name)
    (uo : c.owner u.name=g) (vo : c.owner v.name=g) :
    ∃ c' : Chart, c'.owner=c.owner ∧ c'.word=P++v::u::S := by
  have mem : u∈c.word := by rw [shape]; simp
  have hg : g∈ring (decode d84) := by rw [← uo]; exact (owned mem uf).2
  obtain ⟨pre,post,old,all⟩ := patch c g hg
  have eq : P++(u::v::S)=pre++(c.fill g++post) :=
    shape.symm.trans (old.trans (List.append_assoc pre (c.fill g) post))
  have reach : ∃ l : Word, P=pre++l ∧ c.fill g++post=l++(u::v::S) := by
    rcases align P (u::v::S) pre (c.fill g++post) eq with ⟨l,a,b⟩|⟨l,a,b⟩
    · cases l with
      | nil => exact ⟨[],(a.trans (List.append_nil P)).symm.trans (List.append_nil pre).symm,b.symm⟩
      | cons z l =>
        have b' : u::(v::S)=z::(l++(c.fill g++post)) := b
        have zu : u=z := (List.cons.inj b').1
        have inPre : u∈pre := by rw [a,zu]; simp
        exact (outside c g all (.inl inPre) uf uo).elim
    · exact ⟨l,a,b⟩
  obtain ⟨l,hp,hf⟩ := reach
  rcases align (c.fill g) post l (u::v::S) hf with ⟨m,_,b⟩|⟨m,a,b⟩
  · have inPost : u∈post := by rw [b]; simp
    exact (outside c g all (.inr inPost) uf uo).elim
  · cases m with
    | nil =>
      have whole : post=u::v::S := b.symm
      have inPost : u∈post := by rw [whole]; simp
      exact (outside c g all (.inr inPost) uf uo).elim
    | cons z m =>
      have b' : u::(v::S)=z::(m++post) := b
      have zu : u=z := (List.cons.inj b').1
      have rest : v::S=m++post := (List.cons.inj b').2
      cases m with
      | nil =>
        have whole : post=v::S := rest.symm
        have inPost : v∈post := by rw [whole]; simp
        exact (outside c g all (.inr inPost) vf vo).elim
      | cons t m =>
        have rest' : v::S=t::(m++post) := rest
        have tv : v=t := (List.cons.inj rest').1
        have tail : S=m++post := (List.cons.inj rest').2
        have block : c.fill g=l++u::v::m := by rw [zu,tv]; exact a
        have kept : ∀ e∈l++v::u::m, e∈c.fill g := by
          intro e he
          rw [block]
          simp only [List.mem_append,List.mem_cons] at he ⊢
          rcases he with h|h|h|h
          · exact .inl h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr h))
        have word : (replace c g (l++v::u::m) kept).word=pre++(l++v::u::m)++post := all _
        refine ⟨replace c g (l++v::u::m) kept,rfl,?_⟩
        rw [word,hp,tail]
        simp

/-- A chart presentation with a fixed name map and fixed owners. -/
def Held (f : Nat → Nat) (o : Nat → Arc) (w : Word) : Prop :=
  ∃ c : Chart, c.owner=o ∧ Cut (w.map (renamed f)) c.word

theorem cut_map {a b : Word} (h : Cut a b) (F : Visit → Visit) : Cut (a.map F) (b.map F) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l.map F,r.map F,by simp,by simp⟩

theorem swap_held {f : Nat → Nat} {o : Nat → Arc} {w w' M : Word} {u v : Visit} {g : Arc}
    (held : Held f o w) (cu : Cut w (u::v::M)) (cv : Cut w' (v::u::M))
    (uf : 84<f u.name) (vf : 84<f v.name) (uo : o (f u.name)=g) (vo : o (f v.name)=g) : Held f o w' := by
  obtain ⟨c,own,shape⟩ := held
  obtain ⟨A,B,front,back⟩ := cut_trans (cut_sym (cut_map cu (renamed f))) shape
  have target := cut_map cv (renamed f)
  cases A with
  | nil =>
    have whole : B=renamed f u::(v::M).map (renamed f) := front.symm
    have word : c.word=renamed f u::(v::M).map (renamed f) := by rw [back,List.append_nil,whole]
    have low : f u.name≤84 := head_old word
    exact (Nat.not_lt_of_ge low uf).elim
  | cons a A =>
    have front' : renamed f u::(v::M).map (renamed f)=a::(A++B) := front
    have ha : renamed f u=a := (List.cons.inj front').1
    have rest : (v::M).map (renamed f)=A++B := (List.cons.inj front').2
    cases A with
    | nil =>
      have whole : B=renamed f v::M.map (renamed f) := rest.symm
      have word : c.word=renamed f v::(M.map (renamed f)++[a]) := by
        rw [back,whole] <;> rfl
      have low : f v.name≤84 := head_old word
      exact (Nat.not_lt_of_ge low vf).elim
    | cons b A =>
      have rest' : renamed f v::M.map (renamed f)=b::(A++B) := rest
      have hb : renamed f v=b := (List.cons.inj rest').1
      have tail : M.map (renamed f)=A++B := (List.cons.inj rest').2
      have word : c.word=B++renamed f u::renamed f v::A := by rw [back,ha,hb]
      have uo' : c.owner (renamed f u).name=g := by rw [own]; exact uo
      have vo' : c.owner (renamed f v).name=g := by rw [own]; exact vo
      obtain ⟨c',own',swapped⟩ := swap_inside word uf vf uo' vo'
      have turned : (v::u::M).map (renamed f)=(renamed f v::renamed f u::A)++B := by
        change renamed f v::renamed f u::M.map (renamed f)=renamed f v::renamed f u::(A++B)
        rw [tail]
      exact ⟨c',own'.trans own,cut_trans target ⟨_,_,turned,swapped⟩⟩

/-- The cyclic transposition of positions a and a+1 modulo n. -/
def turnIx (n a i : Nat) := if i=a then (a+1)%n else if i=(a+1)%n then a else i
def flipAt (a i : Nat) := if i=a then a+1 else if i=a+1 then a else i

theorem mid_read (L R : Word) (u v : Visit) (i : Nat) :
    (L++v::u::R)[i]?=(L++u::v::R)[flipAt L.length i]? := by
  induction L generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have stay : flipAt ([] : Word).length (i+1+1)=i+1+1 := by
          unfold flipAt
          simp only [List.length_nil]
          repeat' split
          all_goals omega
        rw [stay] <;> rfl
  | cons x L ih =>
    cases i with
    | zero =>
      have stay : flipAt (x::L).length 0=0 := by
        unfold flipAt
        simp only [List.length_cons]
        repeat' split
        all_goals omega
      rw [stay] <;> rfl
    | succ i =>
      have push : flipAt (x::L).length (i+1)=flipAt L.length i+1 := by
        unfold flipAt
        simp only [List.length_cons]
        repeat' split
        all_goals omega
      rw [push]
      exact ih i

theorem tail_read (R : Word) (x : Visit) : (R++[x])[R.length]?=some x := by
  induction R with
  | nil => rfl
  | cons y R ih => exact ih

theorem other_read (R : Word) (x y : Visit) {i : Nat} (h : i≠R.length) : (R++[x])[i]?=(R++[y])[i]? := by
  induction R generalizing i with
  | nil =>
    cases i with
    | zero => exact (h rfl).elim
    | succ i => simp
  | cons z R ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun e => h (congrArg Nat.succ e))

theorem one_swap (w : Word) {a : Nat} (cap : a<w.length) (two : 2≤w.length) :
    ∃ (w' : Word) (u v : Visit) (M : Word), w'.length=w.length ∧
      (∀ i : Nat, w'[i]?=w[turnIx w.length a i]?) ∧ w[a]?=some u ∧ w[(a+1)%w.length]?=some v ∧
      Cut w (u::v::M) ∧ Cut w' (v::u::M) := by
  by_cases seam : a+1=w.length
  · cases w with
    | nil => simp at cap
    | cons v T =>
      have tl : T.length=a := by
        simp only [List.length_cons] at seam
        omega
      have one : 1≤a := by
        simp only [List.length_cons] at two
        omega
      have pos : a-1<T.length := by omega
      obtain ⟨u,hu⟩ : ∃ u, T[a-1]?=some u := ⟨_,List.getElem?_eq_getElem pos⟩
      obtain ⟨R,S,eq,len⟩ := locate hu
      have empty : S=[] := by
        apply List.length_eq_zero_iff.mp
        have size := congrArg List.length eq
        simp only [List.length_append,List.length_cons] at size
        omega
      have last : T=R++[u] := by rw [eq,empty]
      have ra : a=R.length+1 := by omega
      have zero : (a+1)%(v::T).length=0 := by
        rw [← seam]
        exact Nat.mod_self _
      have read : ∀ i : Nat, (u::(R++[v]))[i]?=(v::T)[turnIx (v::T).length a i]? := by
        intro i
        have nxt : turnIx (v::T).length a i=if i=a then 0 else if i=0 then a else i := by
          unfold turnIx
          rw [zero]
        rw [nxt,last]
        cases i with
        | zero =>
          have off : ¬0=a := by omega
          rw [if_neg off,if_pos rfl,ra]
          exact (tail_read R u).symm
        | succ i =>
          by_cases h : i=R.length
          · have hit : i+1=a := by omega
            rw [if_pos hit,h]
            exact tail_read R v
          · have off : ¬i+1=a := by omega
            have off' : ¬i+1=0 := by omega
            rw [if_neg off,if_neg off']
            exact other_read R v u h
      refine ⟨u::(R++[v]),u,v,R,?_,read,?_,?_,⟨v::R,[u],?_,rfl⟩,⟨u::R,[v],rfl,rfl⟩⟩
      · rw [last]
        simp
      · rw [last,ra]
        exact tail_read R u
      · rw [zero] <;> rfl
      · rw [last] <;> rfl
  · have lt : a+1<w.length := by omega
    have z : (a+1)%w.length=a+1 := Nat.mod_eq_of_lt lt
    obtain ⟨u,hu⟩ : ∃ u, w[a]?=some u := ⟨_,List.getElem?_eq_getElem cap⟩
    obtain ⟨L,T,eq,len⟩ := locate hu
    cases T with
    | nil =>
      have size := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at size
      omega
    | cons v R =>
      have read : ∀ i : Nat, (L++v::u::R)[i]?=w[turnIx w.length a i]? := by
        intro i
        have nxt : turnIx w.length a i=flipAt L.length i := by
          unfold turnIx flipAt
          rw [z,len]
        rw [nxt,eq]
        exact mid_read L R u v i
      have second : w[(a+1)%w.length]?=some v := by
        rw [z,eq,← len]
        exact read_suffix L (u::v::R) 1
      refine ⟨L++v::u::R,u,v,R++L,?_,read,hu,second,⟨L,u::v::R,eq,by simp⟩,⟨L,v::u::R,rfl,by simp⟩⟩
      rw [eq]
      simp

theorem step_held {f : Nat → Nat} {o : Nat → Arc} {w : Word} {a : Nat} {g : Arc}
    (held : Held f o w) (cap : a<w.length) (two : 2≤w.length)
    (good : ∀ t : Visit, (w[a]?=some t ∨ w[(a+1)%w.length]?=some t) → 84<f t.name ∧ o (f t.name)=g) :
    ∃ w' : Word, w'.length=w.length ∧ (∀ i : Nat, w'[i]?=w[turnIx w.length a i]?) ∧ Held f o w' := by
  obtain ⟨w',u,v,M,len,read,hu,hv,cu,cv⟩ := one_swap w cap two
  have U := good u (.inl hu)
  have V := good v (.inr hv)
  exact ⟨w',len,read,swap_held held cu cv U.1 V.1 U.2 V.2⟩

/-- A raw flip3 whose six visits are fresh and share one owner stays in
    the same named chart family. -/
theorem flip_held {d : Diagram} {a b c : Nat} {f : Nat → Nat} {o : Nat → Arc} {g : Arc}
    (held : Held f o (decode d)) (ha : a<d.visits.length) (hb : b<d.visits.length) (hc : c<d.visits.length)
    (free : (six d a b c).Nodup)
    (good : ∀ i∈six d a b c, ∀ t : Visit, (decode d)[i]?=some t → 84<f t.name ∧ o (f t.name)=g) :
    Held f o (decode (flip3 d a b c)) := by
  have len : (decode d).length=d.visits.length := by simp only [decode,List.length_map]
  have nxt (i : Nat) : (i+1)%(decode d).length=after d i := by rw [len] <;> rfl
  have sep : a≠after d a ∧ b≠a ∧ b≠after d a ∧ after d b≠a ∧ after d b≠after d a ∧
      c≠a ∧ c≠after d a ∧ after d c≠a ∧ after d c≠after d a ∧
      c≠b ∧ c≠after d b ∧ after d c≠b ∧ after d c≠after d b := by
    simp [six] at free
    grind
  obtain ⟨aa,ba,ba',b'a,b'a',ca,ca',c'a,c'a',cb,cb',c'b,c'b'⟩ := sep
  have two : 2≤(decode d).length := by
    rw [len]
    by_cases h : d.visits.length=1
    · exfalso
      apply aa
      unfold after
      rw [h]
      omega
    · omega
  have stays {k i : Nat} (x : i≠k) (y : i≠after d k) : turnIx (decode d).length k i=i := by
    unfold turnIx
    rw [nxt k,if_neg x,if_neg y]
  have swapIx (k i : Nat) : turnIx (decode d).length k i=exch d k i := by
    unfold turnIx exch
    rw [nxt k]
  have inA : a∈six d a b c := by simp [six]
  have inA' : after d a∈six d a b c := by simp [six]
  have inB : b∈six d a b c := by simp [six]
  have inB' : after d b∈six d a b c := by simp [six]
  have inC : c∈six d a b c := by simp [six]
  have inC' : after d c∈six d a b c := by simp [six]
  obtain ⟨w₁,l₁,r₁,h₁⟩ := step_held (a:=a) (g:=g) held (by rw [len]; exact ha) two (by
    intro t h
    rw [nxt a] at h
    exact h.elim (good a inA t) (good _ inA' t))
  have keep₁ {i : Nat} (x : i≠a) (y : i≠after d a) : w₁[i]?=(decode d)[i]? := by rw [r₁ i,stays x y]
  obtain ⟨w₂,l₂,r₂,h₂⟩ := step_held (a:=b) (g:=g) h₁ (by rw [l₁,len]; exact hb) (by rw [l₁]; exact two) (by
    intro t h
    rw [l₁,nxt b,keep₁ ba ba',keep₁ b'a b'a'] at h
    exact h.elim (good b inB t) (good _ inB' t))
  have keep₂ {i : Nat} (x : i≠a) (y : i≠after d a) (z : i≠b) (t : i≠after d b) : w₂[i]?=(decode d)[i]? := by
    rw [r₂ i,l₁,stays z t,keep₁ x y]
  obtain ⟨w₃,l₃,r₃,h₃⟩ := step_held (a:=c) (g:=g) h₂ (by rw [l₂,l₁,len]; exact hc) (by rw [l₂,l₁]; exact two) (by
    intro t h
    rw [l₂,l₁,nxt c,keep₂ ca ca' cb cb',keep₂ c'a c'a' c'b c'b'] at h
    exact h.elim (good c inC t) (good _ inC' t))
  have eq : decode (flip3 d a b c)=w₃ := by
    apply opt_ext
    intro i
    by_cases hi : i<d.visits.length
    · rw [flip_word ha hb hc hi,r₃ i,l₂,l₁,r₂,l₁,r₁,swapIx,swapIx,swapIx] <;> rfl
    · have left : (decode (flip3 d a b c)).length≤i := by
        simp only [decode,flip3,List.length_map,List.length_range]
        omega
      have right : w₃.length≤i := by
        rw [l₃,l₂,l₁,len]
        omega
      rw [List.getElem?_eq_none left,List.getElem?_eq_none right]
  rw [eq]
  exact h₃

#print axioms swap_inside
#print axioms swap_held
#print axioms one_swap
#print axioms flip_held
end KT84.GapSwap
