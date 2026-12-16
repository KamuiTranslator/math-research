import CoreDown
import Tops

/- The deletions after a type II birth on a curl of the root. Either the
   birth leaves the curl whole, and then the diagram is a curl on a tracked
   row, or it splits the curl. In a split diagram every deletion leaves one
   curl on the root. -/
namespace KT84.CurlDown
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface KT84.Height87
open KT84.Peel (mark labelsOK)
open KT84.CutMark (cut)
open KT84.Down08 (cutOut)
open KT84.GapErase (Family)
open KT84.Residual (Core K)
open KT84.Births (Seed)
open KT84.RootCurl (Curl85)
open KT84.RootSites (Forbidden)
open KT84.CoreDown (view_orbit)
set_option maxHeartbeats 4000000

def Mate (u v : Visit) : Prop := v.name=u.name ∧ v.over=(!u.over) ∧ v.hand=u.hand

theorem mate_symm {u v : Visit} (h : Mate u v) : Mate v u := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨a.symm,?_,c.symm⟩
  rw [b,Bool.not_not]

theorem curl_word {u v : Visit} (h : Mate u v) (w : Word) :
    u::v::w=loopPair u.name u.over u.hand++w := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨d,e,f⟩ := v
  obtain ⟨x,y,z⟩ := h
  change d=a at x
  change e=(!b) at y
  change f=c at z
  subst x
  subst y
  subst z
  rfl

/- Arcs of a linear piece. -/
theorem tail {b : Visit} {e : Arc} {s : Word} : ∀ {c : Visit}, e∈trail c (s++[b]) →
    e∈trail c s ∨ ∃ i z, c::s=i++[z] ∧ e=(z,b) := by
  induction s with
  | nil =>
    intro c h
    have h' : e∈[(c,b)] := h
    exact .inr ⟨[],c,rfl,List.mem_singleton.mp h'⟩
  | cons d s ih =>
    intro c h
    have h' : e∈(c,d)::trail d (s++[b]) := h
    rcases List.mem_cons.mp h' with first|rest
    · exact .inl (by
        change e∈(c,d)::trail d s
        exact List.mem_cons.mpr (.inl first))
    · rcases ih rest with old|⟨i,z,eq,last⟩
      · exact .inl (by
          change e∈(c,d)::trail d s
          exact List.mem_cons.mpr (.inr old))
      · exact .inr ⟨c::i,z,by rw [eq]; rfl,last⟩

theorem link {a b : Visit} {l : Word} {e : Arc} (h : e∈trail a (l++[b])) :
    (l=[] ∧ e=(a,b)) ∨ (∃ c s, l=c::s ∧ e=(a,c)) ∨ (∃ c s, l=c::s ∧ e∈trail c s) ∨
      ∃ i z, l=i++[z] ∧ e=(z,b) := by
  cases l with
  | nil =>
    have h' : e∈[(a,b)] := h
    exact .inl ⟨rfl,List.mem_singleton.mp h'⟩
  | cons c s =>
    have h' : e∈(a,c)::trail c (s++[b]) := h
    rcases List.mem_cons.mp h' with first|rest
    · exact .inr (.inl ⟨c,s,rfl,first⟩)
    · rcases tail rest with old|⟨i,z,eq,last⟩
      · exact .inr (.inr (.inl ⟨c,s,rfl,old⟩))
      · exact .inr (.inr (.inr ⟨i,z,eq,last⟩))

theorem grow {e : Arc} {l : Word} : ∀ {s : Word} {c : Visit}, e∈trail c s → e∈trail c (s++l) := by
  intro s
  induction s with
  | nil =>
    intro c h
    have h' : e∈([] : List Arc) := h
    exact (List.not_mem_nil h').elim
  | cons d s ih =>
    intro c h
    have h' : e∈(c,d)::trail d s := h
    change e∈(c,d)::trail d (s++l)
    rcases List.mem_cons.mp h' with first|rest
    · exact List.mem_cons.mpr (.inl first)
    · exact List.mem_cons.mpr (.inr (ih rest))

theorem inner {e : Arc} {c : Visit} {s l : Word} (h : e∈trail c s) : e∈ring ((c::s)++l) := by
  change e∈trail c ((s++l)++[c])
  rw [List.append_assoc]
  exact grow h

theorem corner {B C i s : Word} {z c : Visit} (last : C=i++[z]) (first : B=c::s) : (z,c)∈ring (B++C) := by
  apply (cut_mem B C _).mpr
  have shape : C++B=i++z::c::s := by rw [last,first]; simp
  rw [shape]
  exact pair_mem i s z c

theorem closing {W i s : Word} {z c : Visit} (last : W=i++[z]) (first : W=c::s) : (z,c)∈ring W := by
  cases i with
  | nil =>
    have e : [z]=c::s := last.symm.trans first
    have q : z=c := (List.cons.inj e).1
    rw [last,q]
    exact List.mem_singleton.mpr rfl
  | cons d i =>
    have e : d::(i++[z])=c::s := last.symm.trans first
    have q : d=c := (List.cons.inj e).1
    rw [last,q]
    apply (cut_mem (c::i) [z] _).mpr
    change (z,c)∈(z,c)::trail c (i++[z])
    exact List.mem_cons.mpr (.inl rfl)

theorem last_unique {l i i' : Word} {z z' : Visit} (a : l=i++[z]) (b : l=i'++[z']) : z=z' :=
  (List.cons.inj (List.append_inj' (a.symm.trans b) rfl).2).1

theorem head_unique {l s s' : Word} {c c' : Visit} (a : l=c::s) (b : l=c'::s') : c=c' :=
  (List.cons.inj (a.symm.trans b)).1

/-- Three new crossings on the root word W. -/
structure Frame (M X Y N Z T : Visit) (W : Word) : Prop where
  loop : Mate M N
  bars : (Mate X Z ∧ Mate Y T) ∨ (Mate X T ∧ Mate Y Z)
  xy : X.name≠Y.name
  mx : M.name≠X.name
  my : M.name≠Y.name
  old : ∀ v∈W, v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name
  root : View d84 W
  quiet : Forbidden W

section Open
variable {M X Y N Z T : Visit} {B C : Word}

def openWord (M X Y N Z T : Visit) (B C : Word) : Word := M::X::Y::N::(B++Z::T::C)

inductive Kind (M X Y N Z T : Visit) (B C : Word) : Arc → Prop where
  | a : Kind M X Y N Z T B C (M,X)
  | b : Kind M X Y N Z T B C (X,Y)
  | c : Kind M X Y N Z T B C (Y,N)
  | d (h : B=[]) : Kind M X Y N Z T B C (N,Z)
  | e (v : Visit) (s : Word) (h : B=v::s) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Kind M X Y N Z T B C (N,v)
  | f (v : Visit) (i : Word) (h : B=i++[v]) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Kind M X Y N Z T B C (v,Z)
  | g : Kind M X Y N Z T B C (Z,T)
  | h (h : C=[]) : Kind M X Y N Z T B C (T,M)
  | i (v : Visit) (s : Word) (h : C=v::s) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Kind M X Y N Z T B C (T,v)
  | j (v : Visit) (i : Word) (h : C=i++[v]) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Kind M X Y N Z T B C (v,M)
  | k (e : Arc) (m : e∈ring (B++C)) (o : e.1.name≠M.name ∧ e.1.name≠X.name ∧ e.1.name≠Y.name)
      (q : e.2.name≠M.name ∧ e.2.name≠X.name ∧ e.2.name≠Y.name) : Kind M X Y N Z T B C e

theorem kinds (fr : Frame M X Y N Z T (B++C)) {e : Arc} (h : e∈ring (openWord M X Y N Z T B C)) :
    Kind M X Y N Z T B C e := by
  have shape : ring (openWord M X Y N Z T B C)=
      (M,X)::(X,Y)::(Y,N)::(trail N (B++[Z])++(Z,T)::trail T (C++[M])) := by
    change (M,X)::(X,Y)::(Y,N)::trail N ((B++Z::T::C)++[M])=_
    have s : (B++Z::T::C)++[M]=B++Z::(T::(C++[M])) := by simp
    rw [s,trail_split]
    first
      | done
      | rfl
  have inside : ∀ {e : Arc}, e∈ring (B++C) → Kind M X Y N Z T B C e := by
    intro e m
    obtain ⟨l,r⟩ := vertices (u:=e.1) (v:=e.2) m
    exact .k e m (fr.old _ l) (fr.old _ r)
  have ofB : ∀ {v : Visit}, v∈B → v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name :=
    fun m => fr.old _ (List.mem_append.mpr (.inl m))
  have ofC : ∀ {v : Visit}, v∈C → v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name :=
    fun m => fr.old _ (List.mem_append.mpr (.inr m))
  rw [shape] at h
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .a
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .b
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .c
  rcases List.mem_append.mp h with left|h
  · rcases link left with ⟨n,e1⟩|⟨c,s,eq,e1⟩|⟨c,s,eq,m⟩|⟨i,z,eq,e1⟩
    · rw [e1]; exact .d n
    · rw [e1]; exact .e c s eq (ofB (by rw [eq]; simp))
    · apply inside
      rw [eq]
      exact inner m
    · rw [e1]; exact .f z i eq (ofB (by rw [eq]; simp))
  rcases List.mem_cons.mp h with e1|right
  · rw [e1]; exact .g
  · rcases link right with ⟨n,e1⟩|⟨c,s,eq,e1⟩|⟨c,s,eq,m⟩|⟨i,z,eq,e1⟩
    · rw [e1]; exact .h n
    · rw [e1]; exact .i c s eq (ofC (by rw [eq]; simp))
    · apply inside
      apply (cut_mem B C _).mpr
      rw [eq]
      exact inner m
    · rw [e1]; exact .j z i eq (ofC (by rw [eq]; simp))

/-- The names a deletion can use. -/
def Hit (M X Y Z T : Visit) (B C : Word) (e : Arc) : Prop :=
  ((e.1.name=X.name ∧ e.2.name=Y.name) ∨ (e.1.name=Y.name ∧ e.2.name=X.name)) ∨
  (B=[] ∧ ((e.1.name=M.name ∧ e.2.name=Z.name) ∨ (e.1.name=Z.name ∧ e.2.name=M.name))) ∨
  (C=[] ∧ ((e.1.name=M.name ∧ e.2.name=T.name) ∨ (e.1.name=T.name ∧ e.2.name=M.name)))

theorem bar_names (fr : Frame M X Y N Z T (B++C)) : N.name=M.name ∧
    ((Z.name=X.name ∧ T.name=Y.name) ∨ (Z.name=Y.name ∧ T.name=X.name)) := by
  refine ⟨fr.loop.1,?_⟩
  rcases fr.bars with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a.1,b.1⟩
  · exact .inr ⟨b.1,a.1⟩

set_option hygiene false in
local macro "by_names" : tactic => `(tactic| first
  | exact (diff rfl).elim
  | (exfalso; (try dsimp only at names); omega)
  | (refine Or.inl ?_; (try dsimp only at names ⊢); first | done | omega)
  | (refine Or.inr (Or.inl ⟨by assumption,?_⟩); (try dsimp only at names ⊢); first | done | omega)
  | (refine Or.inr (Or.inr ⟨by assumption,?_⟩); (try dsimp only at names ⊢); first | done | omega))

theorem sites (fr : Frame M X Y N Z T (B++C)) {e : Arc} (he : Kind M X Y N Z T B C e)
    (bad : kink e ∨ ∃ j, Kind M X Y N Z T B C j ∧ lens e j) : Hit M X Y Z T B C e := by
  obtain ⟨hn,hz⟩ := bar_names fr
  have xy := fr.xy
  have mx := fr.mx
  have my := fr.my
  have quiet := fr.quiet
  unfold Hit
  rcases bad with same|⟨j,hj,site⟩
  · have names : e.1.name=e.2.name := same
    cases he with
    | k e m o q => exact (quiet e m (.inl same)).elim
    | _ => exfalso; (try dsimp only at names); omega
  · have diff : e.1.over≠j.1.over := site.2.2.1
    have names : (e.1.name=j.1.name ∧ e.2.name=j.2.name) ∨ (e.1.name=j.2.name ∧ e.2.name=j.1.name) :=
      site.2.2.2.2
    cases he with
    | a => cases hj <;> by_names
    | b => cases hj <;> by_names
    | c => cases hj <;> by_names
    | d n => cases hj <;> by_names
    | e v s h o =>
      cases hj with
      | e v' s' h' o' =>
        have q := head_unique h h'
        subst q
        exact (diff rfl).elim
      | j v' i' h' o' =>
        have q : v'.name=v.name := by
          dsimp only at names
          omega
        exact (quiet (v',v) (corner h' h) (.inl q)).elim
      | _ => by_names
    | f v i h o =>
      cases hj with
      | f v' i' h' o' =>
        have q := last_unique h h'
        subst q
        exact (diff rfl).elim
      | _ => by_names
    | g => cases hj <;> by_names
    | h n => cases hj <;> by_names
    | i v s h o =>
      cases hj with
      | i v' s' h' o' =>
        have q := head_unique h h'
        subst q
        exact (diff rfl).elim
      | _ => by_names
    | j v i h o =>
      cases hj with
      | j v' i' h' o' =>
        have q := last_unique h h'
        subst q
        exact (diff rfl).elim
      | e v' s' h' o' =>
        have q : v.name=v'.name := by
          dsimp only at names
          omega
        exact (quiet (v,v') (corner h h') (.inl q)).elim
      | _ => by_names
    | k e m o q =>
      cases hj with
      | k j m' o' q' => exact (quiet e m (.inr ⟨j,m',site⟩)).elim
      | _ => by_names

/-- What is left after a deletion is one curl on the root word. -/
theorem rest (fr : Frame M X Y N Z T (B++C)) {e : Arc} (hit : Hit M X Y Z T B C e) :
    ∃ u : Visit, (u.name=M.name ∨ u.name=X.name ∨ u.name=Y.name) ∧
      Orbit (cutOut e (openWord M X Y N Z T B C)) (loopPair u.name u.over u.hand++(B++C)) := by
  obtain ⟨hn,hz⟩ := bar_names fr
  have xy := fr.xy
  have mx := fr.mx
  have my := fr.my
  have keep : ∀ v∈B++C, survives e.1.name e.2.name v=true := by
    intro v hv
    have o := fr.old v hv
    unfold Hit at hit
    exact decide_eq_true (show v.name≠e.1.name ∧ v.name≠e.2.name by omega)
  have kB : B.filter (survives e.1.name e.2.name)=B :=
    List.filter_eq_self.mpr (fun v hv => keep v (List.mem_append.mpr (.inl hv)))
  have kC : C.filter (survives e.1.name e.2.name)=C :=
    List.filter_eq_self.mpr (fun v hv => keep v (List.mem_append.mpr (.inr hv)))
  have yes {v : Visit} (a : v.name≠e.1.name ∧ v.name≠e.2.name) : survives e.1.name e.2.name v=true :=
    decide_eq_true a
  have no {v : Visit} (a : ¬(v.name≠e.1.name ∧ v.name≠e.2.name)) : survives e.1.name e.2.name v=false :=
    decide_eq_false a
  rcases hit with two|⟨empty,one⟩|⟨empty,one⟩
  · have sM := yes (v:=M) (by omega)
    have sN := yes (v:=N) (by omega)
    have sX := no (v:=X) (by omega)
    have sY := no (v:=Y) (by omega)
    have sZ := no (v:=Z) (by omega)
    have sT := no (v:=T) (by omega)
    have word : cutOut e (openWord M X Y N Z T B C)=M::N::(B++C) := by
      simp [cutOut,openWord,List.filter_cons,List.filter_append,sM,sN,sX,sY,sZ,sT,kB,kC]
    refine ⟨M,.inl rfl,?_⟩
    rw [word,curl_word fr.loop]
    exact .refl _
  · have sM := no (v:=M) (by omega)
    have sN := no (v:=N) (by omega)
    have sZ := no (v:=Z) (by omega)
    have sT := yes (v:=T) (by omega)
    rcases fr.bars with ⟨xz,yt⟩|⟨xt,yz⟩
    · have nx := xz.1
      have ny := yt.1
      have sX := no (v:=X) (by omega)
      have sY := yes (v:=Y) (by omega)
      have word : cutOut e (openWord M X Y N Z T B C)=Y::T::(B++C) := by
        simp [cutOut,openWord,empty,List.filter_cons,sM,sN,sX,sY,sZ,sT,kC]
      refine ⟨Y,.inr (.inr rfl),?_⟩
      rw [word,curl_word yt]
      exact .refl _
    · have nx := xt.1
      have ny := yz.1
      have sX := yes (v:=X) (by omega)
      have sY := no (v:=Y) (by omega)
      have word : cutOut e (openWord M X Y N Z T B C)=X::T::(B++C) := by
        simp [cutOut,openWord,empty,List.filter_cons,sM,sN,sX,sY,sZ,sT,kC]
      refine ⟨X,.inr (.inl rfl),?_⟩
      rw [word,curl_word xt]
      exact .refl _
  · have sM := no (v:=M) (by omega)
    have sN := no (v:=N) (by omega)
    have sZ := yes (v:=Z) (by omega)
    have sT := no (v:=T) (by omega)
    have whole : B++C=B := by rw [empty,List.append_nil]
    rcases fr.bars with ⟨xz,yt⟩|⟨xt,yz⟩
    · have nx := xz.1
      have ny := yt.1
      have sX := yes (v:=X) (by omega)
      have sY := no (v:=Y) (by omega)
      have word : cutOut e (openWord M X Y N Z T B C)=(X::B)++[Z] := by
        simp [cutOut,openWord,empty,List.filter_cons,List.filter_append,sM,sN,sX,sY,sZ,sT,kB]
      refine ⟨Z,.inr (.inl nx),?_⟩
      rw [word,whole,← curl_word (mate_symm xz)]
      exact .cut (X::B) [Z]
    · have nx := xt.1
      have ny := yz.1
      have sX := no (v:=X) (by omega)
      have sY := yes (v:=Y) (by omega)
      have word : cutOut e (openWord M X Y N Z T B C)=(Y::B)++[Z] := by
        simp [cutOut,openWord,empty,List.filter_cons,List.filter_append,sM,sN,sX,sY,sZ,sT,kB]
      refine ⟨Z,.inr (.inr ny),?_⟩
      rw [word,whole,← curl_word (mate_symm yz)]
      exact .cut (Y::B) [Z]
end Open

section Shut
variable {M X Y N Z T : Visit} {W : Word}

def shutWord (M X Y N Z T : Visit) (W : Word) : Word := M::X::Y::Z::T::N::W

inductive Flat (M X Y N Z T : Visit) (W : Word) : Arc → Prop where
  | a : Flat M X Y N Z T W (M,X)
  | b : Flat M X Y N Z T W (X,Y)
  | c : Flat M X Y N Z T W (Y,Z)
  | d : Flat M X Y N Z T W (Z,T)
  | e : Flat M X Y N Z T W (T,N)
  | f (v : Visit) (s : Word) (h : W=v::s) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Flat M X Y N Z T W (N,v)
  | g (v : Visit) (i : Word) (h : W=i++[v]) (o : v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name) :
      Flat M X Y N Z T W (v,M)
  | k (e : Arc) (m : e∈ring W) (o : e.1.name≠M.name ∧ e.1.name≠X.name ∧ e.1.name≠Y.name)
      (q : e.2.name≠M.name ∧ e.2.name≠X.name ∧ e.2.name≠Y.name) : Flat M X Y N Z T W e

theorem flats (fr : Frame M X Y N Z T W) (full : W≠[]) {e : Arc} (h : e∈ring (shutWord M X Y N Z T W)) :
    Flat M X Y N Z T W e := by
  have h' : e∈(M,X)::(X,Y)::(Y,Z)::(Z,T)::(T,N)::trail N (W++[M]) := h
  rcases List.mem_cons.mp h' with e1|h
  · rw [e1]; exact .a
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .b
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .c
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .d
  rcases List.mem_cons.mp h with e1|h
  · rw [e1]; exact .e
  rcases link h with ⟨n,_⟩|⟨c,s,eq,e1⟩|⟨c,s,eq,m⟩|⟨i,z,eq,e1⟩
  · exact (full n).elim
  · rw [e1]; exact .f c s eq (fr.old _ (by rw [eq]; simp))
  · have inW : e∈ring W := by
      have t : e∈ring ((c::s)++[]) := inner m
      rw [List.append_nil] at t
      rw [eq]
      exact t
    obtain ⟨l,r⟩ := vertices (u:=e.1) (v:=e.2) inW
    exact .k e inW (fr.old _ l) (fr.old _ r)
  · rw [e1]; exact .g z i eq (fr.old _ (by rw [eq]; simp))

set_option hygiene false in
local macro "flat_names" : tactic => `(tactic| first
  | exact (diff rfl).elim
  | (exfalso; (try dsimp only at names); omega)
  | ((try dsimp only at names ⊢); first | done | omega))

theorem flat_sites (fr : Frame M X Y N Z T W) (straight : Mate X Z ∧ Mate Y T) {e : Arc}
    (he : Flat M X Y N Z T W e) (bad : kink e ∨ ∃ j, Flat M X Y N Z T W j ∧ lens e j) :
    (e.1.name=X.name ∧ e.2.name=Y.name) ∨ (e.1.name=Y.name ∧ e.2.name=X.name) := by
  have hn : N.name=M.name := fr.loop.1
  have hz : Z.name=X.name := straight.1.1
  have ht : T.name=Y.name := straight.2.1
  have xy := fr.xy
  have mx := fr.mx
  have my := fr.my
  have quiet := fr.quiet
  rcases bad with same|⟨j,hj,site⟩
  · have names : e.1.name=e.2.name := same
    cases he with
    | k e m o q => exact (quiet e m (.inl same)).elim
    | _ => exfalso; (try dsimp only at names); omega
  · have diff : e.1.over≠j.1.over := site.2.2.1
    have names : (e.1.name=j.1.name ∧ e.2.name=j.2.name) ∨ (e.1.name=j.2.name ∧ e.2.name=j.1.name) :=
      site.2.2.2.2
    cases he with
    | a => cases hj <;> flat_names
    | b => cases hj <;> flat_names
    | c => cases hj <;> flat_names
    | d => cases hj <;> flat_names
    | e => cases hj <;> flat_names
    | f v s h o =>
      cases hj with
      | f v' s' h' o' =>
        have q := head_unique h h'
        subst q
        exact (diff rfl).elim
      | g v' i' h' o' =>
        have q : v'.name=v.name := by
          dsimp only at names
          omega
        exact (quiet (v',v) (closing h' h) (.inl q)).elim
      | _ => flat_names
    | g v i h o =>
      cases hj with
      | g v' i' h' o' =>
        have q := last_unique h h'
        subst q
        exact (diff rfl).elim
      | f v' s' h' o' =>
        have q : v.name=v'.name := by
          dsimp only at names
          omega
        exact (quiet (v,v') (closing h h') (.inl q)).elim
      | _ => flat_names
    | k e m o q =>
      cases hj with
      | k j m' o' q' => exact (quiet e m (.inr ⟨j,m',site⟩)).elim
      | _ => flat_names

theorem flat_rest (fr : Frame M X Y N Z T W) (straight : Mate X Z ∧ Mate Y T) {e : Arc}
    (hit : (e.1.name=X.name ∧ e.2.name=Y.name) ∨ (e.1.name=Y.name ∧ e.2.name=X.name)) :
    cutOut e (shutWord M X Y N Z T W)=loopPair M.name M.over M.hand++W := by
  have hn : N.name=M.name := fr.loop.1
  have hz : Z.name=X.name := straight.1.1
  have ht : T.name=Y.name := straight.2.1
  have mx := fr.mx
  have my := fr.my
  have kW : W.filter (survives e.1.name e.2.name)=W := by
    apply List.filter_eq_self.mpr
    intro v hv
    have o := fr.old v hv
    exact decide_eq_true (show v.name≠e.1.name ∧ v.name≠e.2.name by omega)
  have yes {v : Visit} (a : v.name≠e.1.name ∧ v.name≠e.2.name) : survives e.1.name e.2.name v=true :=
    decide_eq_true a
  have no {v : Visit} (a : ¬(v.name≠e.1.name ∧ v.name≠e.2.name)) : survives e.1.name e.2.name v=false :=
    decide_eq_false a
  have sM := yes (v:=M) (by omega)
  have sN := yes (v:=N) (by omega)
  have sX := no (v:=X) (by omega)
  have sY := no (v:=Y) (by omega)
  have sZ := no (v:=Z) (by omega)
  have sT := no (v:=T) (by omega)
  have word : cutOut e (shutWord M X Y N Z T W)=M::N::W := by
    simp [cutOut,shutWord,List.filter_cons,sM,sN,sX,sY,sZ,sT,kW]
  rw [word,curl_word fr.loop]
end Shut

/-- A curl on the root word is drawn only by members of the gap family. -/
theorem one_curl {table : List Row} {W : Word} {n : Nat} {p h : Bool} (root : View d84 W)
    (fresh : ∀ v∈W, v.name≠n) {dst : Cell} (view : View dst.val (loopPair n p h++W)) : K table dst.val := by
  have birth := KT84.LiftKink.one (lo:=rootCell) (hi:=dst) p h root view fresh
  have a : W.length=2*crossings d84 := root.2
  have b := view.2
  have pair : (loopPair n p h).length=2 := rfl
  have c : crossings d84=84 := rfl
  rw [List.length_append] at b
  have fam := KT84.GapBirth.rise_one (x:=d84) KT84.GapBirth.root_family birth (by omega)
  exact .inl ⟨dst.property,fam,by omega⟩

/-- A birth that splits the curl. -/
inductive Split (x : Diagram) : Prop where
  | wide {M X Y N Z T : Visit} {B C : Word} (fr : Frame M X Y N Z T (B++C))
      (view : View x (openWord M X Y N Z T B C)) : Split x
  | flat {M X Y N Z T : Visit} {W : Word} (fr : Frame M X Y N Z T W) (straight : Mate X Z ∧ Mate Y T)
      (view : View x (shutWord M X Y N Z T W)) : Split x

theorem split_down {table : List Row} {x y : Diagram} (split : Split x) (top : crossings x=87)
    (lo : relation.lower x y) : K table y := by
  have strict := relation.rises _ _ (relation.undo _ _ lo)
  have near := up_size (relation.undo _ _ lo).2.2
  have back {W : Word} {u M X Y : Visit} (o : ∀ v∈W, v.name≠M.name ∧ v.name≠X.name ∧ v.name≠Y.name)
      (n : u.name=M.name ∨ u.name=X.name ∨ u.name=Y.name) : ∀ v∈W, v.name≠u.name := by
    intro v hv
    have t := o v hv
    omega
  cases split with
  | wide fr view =>
    refine KT84.CoreDown.down (P:=K table) ((KT84.CoreDown.orbit view.1).mpr ?_) (by omega) lo
    intro e he bad dst _ got
    have hit := sites fr (kinds fr he) (by
      rcases bad with a|⟨j,hj,s⟩
      · exact .inl a
      · exact .inr ⟨j,kinds fr hj,s⟩)
    obtain ⟨u,n,turn⟩ := rest fr hit
    exact one_curl fr.root (back fr.old n) (view_orbit turn got)
  | @flat M X Y N Z T W fr straight view =>
    refine KT84.CoreDown.down (P:=K table) ((KT84.CoreDown.orbit view.1).mpr ?_) (by omega) lo
    intro e he bad dst _ got
    have full : W≠[] := by
      intro n
      have len := fr.root.2
      have z : W.length=0 := congrArg List.length n
      have c : crossings d84=84 := rfl
      omega
    have hit := flat_sites fr straight (flats fr full he) (by
      rcases bad with a|⟨j,hj,s⟩
      · exact .inl a
      · exact .inr ⟨j,flats fr full hj,s⟩)
    rw [flat_rest fr straight hit] at got
    exact one_curl fr.root (fun v hv => (fr.old v hv).1) got

/- The other case: the curl is whole and can be taken off first. -/
theorem chop (D E : Word) : (D++E).take D.length=D ∧ (D++E).drop D.length=E := by
  exact ⟨by rw [List.take_left],by rw [List.drop_left]⟩

/-- A type II insertion read with any two new names is a root birth. -/
theorem root_birth {lo : Cell} {E F : Word} {a b : Nat} {p h r : Bool} (ne : a≠b)
    (old : ∀ v∈E++F, v.name≠a ∧ v.name≠b ∧ v.name≤84) (root : View d84 (E++F)) (short : E.length<168)
    (view : View lo.val (pair a b p h (!h)++E++mates a b p h (!h) r++F)) : relation.birth d84 lo.val := by
  have rank : crossings d84=84 := rfl
  obtain ⟨f,fa,fb,fo⟩ : ∃ f : Nat → Nat, f a=85 ∧ f b=86 ∧ ∀ j, j≠a → j≠b → f j=j := by
    refine ⟨fun j => if j=a then 85 else if j=b then 86 else j,if_pos rfl,?_,?_⟩
    · change (if b=a then 85 else if b=b then 86 else b)=86
      rw [if_neg (Ne.symm ne),if_pos rfl]
    · intro j x y
      change (if j=a then 85 else if j=b then 86 else j)=j
      rw [if_neg x,if_neg y]
  have same : ∀ {l : Word}, (∀ v∈l, v∈E++F) → l.map (renamed f)=l := by
    intro l sub
    calc
      l.map (renamed f)=l.map id := by
        apply List.map_congr_left
        intro v hv
        have o := old v (sub v hv)
        have q := fo _ o.1 o.2.1
        obtain ⟨n,q1,q2⟩ := v
        have q' : f n=n := q
        change (⟨f n,q1,q2⟩ : Visit)=⟨n,q1,q2⟩
        rw [q']
      _ = l := by simp
  have mE := same (l:=E) (fun v hv => List.mem_append.mpr (.inl hv))
  have mF := same (l:=F) (fun v hv => List.mem_append.mpr (.inr hv))
  have mP : (pair a b p h (!h)).map (renamed f)=pair 85 86 p h (!h) := by
    change [(⟨f a,p,h⟩ : Visit),⟨f b,p,!h⟩]=[⟨85,p,h⟩,⟨86,p,!h⟩]
    rw [fa,fb]
  have mM : (mates a b p h (!h) r).map (renamed f)=mates 85 86 p h (!h) r := by
    cases r with
    | false =>
      change [(⟨f a,!p,h⟩ : Visit),⟨f b,!p,!h⟩]=[⟨85,!p,h⟩,⟨86,!p,!h⟩]
      rw [fa,fb]
    | true =>
      change [(⟨f b,!p,!h⟩ : Visit),⟨f a,!p,h⟩]=[⟨86,!p,!h⟩,⟨85,!p,h⟩]
      rw [fa,fb]
  have target : addII (E++F) 84 0 E.length p h r=
      pair 85 86 p h (!h)++E++mates 85 86 p h (!h) r++F := by
    obtain ⟨c,d⟩ := chop E F
    change (E++F).take 0++pair 85 86 p h (!h)++((E++F).drop 0).take E.length++mates 85 86 p h (!h) r++
      ((E++F).drop 0).drop E.length=_
    rw [List.take_zero,List.drop_zero,c,d,List.nil_append]
  have moved : (pair a b p h (!h)++E++mates a b p h (!h) r++F).map (renamed f)=
      addII (E++F) 84 0 E.length p h r := by
    rw [target,List.map_append,List.map_append,List.map_append,mP,mE,mM,mF]
  have split : ∀ v∈pair a b p h (!h)++E++mates a b p h (!h) r++F,
      (v.name=a ∧ f v.name=85) ∨ (v.name=b ∧ f v.name=86) ∨ (v.name≤84 ∧ f v.name=v.name) := by
    intro v hv
    have useA (e : v.name=a) : (v.name=a ∧ f v.name=85) := ⟨e,by rw [e]; exact fa⟩
    have useB (e : v.name=b) : (v.name=b ∧ f v.name=86) := ⟨e,by rw [e]; exact fb⟩
    have useO (m : v∈E++F) : (v.name≤84 ∧ f v.name=v.name) := by
      have o := old v m
      exact ⟨o.2.2,fo _ o.1 o.2.1⟩
    rcases List.mem_append.mp hv with hv|hv
    · rcases List.mem_append.mp hv with hv|hv
      · rcases List.mem_append.mp hv with hv|hv
        · simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with e|e
          · exact .inl (useA (congrArg Visit.name e))
          · exact .inr (.inl (useB (congrArg Visit.name e)))
        · exact .inr (.inr (useO (List.mem_append.mpr (.inl hv))))
      · cases r with
        | false =>
          have hv' : v∈[(⟨a,!p,h⟩ : Visit),⟨b,!p,!h⟩] := hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
          rcases hv' with e|e
          · exact .inl (useA (congrArg Visit.name e))
          · exact .inr (.inl (useB (congrArg Visit.name e)))
        | true =>
          have hv' : v∈[(⟨b,!p,!h⟩ : Visit),⟨a,!p,h⟩] := hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
          rcases hv' with e|e
          · exact .inr (.inl (useB (congrArg Visit.name e)))
          · exact .inl (useA (congrArg Visit.name e))
    · exact .inr (.inr (useO (List.mem_append.mpr (.inr hv))))
  have turn : Orbit (pair a b p h (!h)++E++mates a b p h (!h) r++F)
      (addII (E++F) 84 0 E.length p h r) := by
    rw [← moved]
    apply Orbit.relabel
    intro u hu v hv e
    have x := split u hu
    have y := split v hv
    omega
  have wide : (E++F).length=2*crossings d84 := root.2
  refine ⟨valid_start,lo.property,Up.two (w:=E++F) (i:=0) (g:=E.length) (p:=p) (h:=h) (r:=r)
    ⟨root,?_⟩ (.inr ?_) (by rw [rank]; exact view_orbit turn view)⟩
  · intro v hv
    have o := old v hv
    omega
  · omega

/-- The outer pair read from its second strand. -/
theorem turned {E : Word} {a b : Nat} (p h r : Bool) : ∃ (a' b' : Nat) (p' h' : Bool),
    ((a'=a ∧ b'=b) ∨ (a'=b ∧ b'=a)) ∧
    mates a b p h (!h) r++(pair a b p h (!h)++E)=
      pair a' b' p' h' (!h')++[]++mates a' b' p' h' (!h') r++E := by
  cases r with
  | false => exact ⟨a,b,!p,h,.inl ⟨rfl,rfl⟩,by cases p <;> cases h <;> rfl⟩
  | true => exact ⟨b,a,!p,!h,.inr ⟨rfl,rfl⟩,by cases p <;> cases h <;> rfl⟩

theorem whole {table : List Row} (wide : KT84.Wide.RootWide table) {R : Word} {x : Cell} {i j m a b : Nat}
    {s t p h r : Bool} (root : View d84 R) (bound : ∀ v∈R, v.name≤84) (ha : a=86) (hb : b=87) (hm : m=85)
    (le : i≤j) (cap : j≤168) (top : crossings x.val=87) (out : ¬Family x.val)
    (view : View x.val (loopPair m s t++
      (R.take i++pair a b p h (!h)++(R.drop i).take (j-i)++mates a b p h (!h) r++(R.drop i).drop (j-i)))) :
    ∃ c, Core table c ∧ relation.birth c x.val := by
  have rank : crossings d84=84 := rfl
  have width : R.length=168 := by
    have l := root.2
    omega
  obtain ⟨A,hA⟩ : ∃ A, A=R.take i := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, D=(R.drop i).take (j-i) := ⟨_,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G, G=(R.drop i).drop (j-i) := ⟨_,rfl⟩
  rw [← hA,← hD,← hG] at view
  have whole : A++(D++G)=R := by
    rw [hA,hD,hG,List.take_append_drop,List.take_append_drop]
  have lenD : D.length=j-i := by
    rw [hD,List.length_take,List.length_drop]
    omega
  have inR : ∀ {v : Visit}, (v∈A ∨ v∈D ∨ v∈G) → v∈R := by
    intro v hv
    rw [← whole]
    simp only [List.mem_append]
    exact hv
  have new : ∀ {v : Visit}, (v∈pair a b p h (!h) ∨ v∈mates a b p h (!h) r) → v.name=a ∨ v.name=b := by
    intro v hv
    rcases hv with hv|hv
    · simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with e|e
      · exact .inl (congrArg Visit.name e)
      · exact .inr (congrArg Visit.name e)
    · cases r with
      | false =>
        have hv' : v∈[(⟨a,!p,h⟩ : Visit),⟨b,!p,!h⟩] := hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
        rcases hv' with e|e
        · exact .inl (congrArg Visit.name e)
        · exact .inr (congrArg Visit.name e)
      | true =>
        have hv' : v∈[(⟨b,!p,!h⟩ : Visit),⟨a,!p,h⟩] := hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
        rcases hv' with e|e
        · exact .inr (congrArg Visit.name e)
        · exact .inl (congrArg Visit.name e)
  have fresh : ∀ v∈A++pair a b p h (!h)++D++mates a b p h (!h) r++G, v.name≠m := by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with (((hv|hv)|hv)|hv)|hv
    · have o := bound v (inR (.inl hv))
      omega
    · have o := new (.inl hv)
      omega
    · have o := bound v (inR (.inr (.inl hv)))
      omega
    · have o := new (.inr hv)
      omega
    · have o := bound v (inR (.inr (.inr hv)))
      omega
  obtain ⟨lo,low⟩ := KT84.Realize.drop (hi:=x) view fresh (by omega)
  have birth : relation.birth d84 lo.val := by
    by_cases far : D.length<168
    · have ring1 : Orbit (A++pair a b p h (!h)++D++mates a b p h (!h) r++G)
          (pair a b p h (!h)++D++mates a b p h (!h) r++(G++A)) := by
        have c := Orbit.cut A (pair a b p h (!h)++D++mates a b p h (!h) r++G)
        simpa only [List.append_assoc] using c
      have base : View d84 (D++(G++A)) := by
        have c := Orbit.cut A (D++G)
        rw [whole] at c
        have c' : Orbit R (D++(G++A)) := by simpa only [List.append_assoc] using c
        exact view_orbit c' root
      refine root_birth (by omega) ?_ base far (view_orbit ring1 low)
      intro v hv
      have o := bound v (inR (by
        simp only [List.mem_append] at hv
        rcases hv with q|q|q
        · exact .inr (.inl q)
        · exact .inr (.inr q)
        · exact .inl q))
      omega
    · have total := congrArg List.length whole
      simp only [List.length_append] at total
      have zA : A=[] := List.length_eq_zero_iff.mp (by omega)
      have zG : G=[] := List.length_eq_zero_iff.mp (by omega)
      have all : D=R := by
        rw [zA,zG,List.nil_append,List.append_nil] at whole
        exact whole
      rw [zA,zG,all,List.nil_append,List.append_nil] at low
      obtain ⟨a',b',p',h',which,eq⟩ := turned (E:=R) (a:=a) (b:=b) p h r
      have c := Orbit.cut (pair a b p h (!h)++R) (mates a b p h (!h) r)
      rw [eq] at c
      refine root_birth (E:=[]) (F:=R) (by omega) ?_ root (by simp) (view_orbit c low)
      intro v hv
      have o := bound v hv
      omega
  have up := KT84.LiftKink.one (lo:=lo) (hi:=x) s t low view fresh
  have size : crossings lo.val=86 := by
    have u := low.2
    have v := view.2
    have q : (loopPair m s t).length=2 := rfl
    rw [List.length_append] at v
    omega
  have notFamily : ¬Family lo.val := fun fam => out (KT84.GapBirth.rise_one fam up (by omega))
  rcases wide d84 lo.val (KT84.Kernel.same_refl _) birth (by omega) with fam|upper
  · exact (notFamily fam).elim
  · rcases upper with twice|core
    · exact (notFamily (KT84.GapBirth.of_double twice)).elim
    · exact ⟨lo.val,core,up⟩

/-- A type II birth on a curl of the root is a curl on a tracked row, or it
    splits the curl, or it stays in the gap family. -/
theorem classify {table : List Row} (wide : KT84.Wide.RootWide table) {c x : Diagram} (curl : Curl85 c)
    (up : relation.birth c x) (top : crossings x=87) (out : ¬Family x) :
    (∃ a, Core table a ∧ relation.birth a x) ∨ Split x := by
  obtain ⟨k,s,t,eq⟩ := curl
  have root : Valid (cut d84 k) := KT84.Representative.valid valid_start (KT84.CutMark.same d84 k)
    (show validSigns (cut d84 k)=true from valid_start.1) (KT84.CutMark.valid_labels valid_start k)
  have n : crossings (cut d84 k)=84 := rfl
  have good := KT84.Recurl.valid root (by omega) s t
  have rank : crossings (mark (cut d84 k) s t)=85 := by
    have e := KT84.Tops.mark_rank (cut d84 k) s t
    omega
  have lab : labelsOK (cut d84 k) := KT84.CutMark.valid_labels valid_start k
  obtain ⟨R,hR⟩ : ∃ R, R=decode (cut d84 k) := ⟨_,rfl⟩
  have word : decode (mark (cut d84 k) s t)=R++loopPair 85 s t := by
    rw [hR]
    have e := KT84.Peel.decode_mark (cut d84 k) s t lab
    rw [n] at e
    exact e
  have width : R.length=168 := by
    rw [hR]
    exact KT84.RootCurl.root_len k
  have bound : ∀ v∈R, v.name≤84 := by
    intro v hv
    rw [hR] at hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact (lab z hz).2
  have base : View d84 R := ⟨by rw [hR]; exact (KT84.CutMark.same d84 k).1,by
    have c : crossings d84=84 := rfl
    omega⟩
  have quiet : Forbidden R := by
    rw [hR]
    exact KT84.RootCurl.quiet_gap k
  let row : Cell := ⟨mark (cut d84 k) s t,good⟩
  let high : Cell := ⟨x,up.2.1⟩
  have above : crossings c=85 := eq.2.trans rank
  cases up.2.2 with
  | @one w i p h src site dst =>
    have size := dst.2
    rw [addI_length] at size
    have b := src.1.2
    omega
  | @two w i g p h r src site dst =>
    have pos : 0<row.val.visits.length := by
      have l := congrArg List.length word
      simp only [decode,List.length_map,List.length_append] at l
      have q : (loopPair 85 s t).length=2 := rfl
      change 0<(mark (cut d84 k) s t).visits.length
      omega
    obtain ⟨I,J,P,H,Q,le,lt,view⟩ := KT84.SortedMenu.all (row:=row) (parent:=⟨c,up.1⟩) (high:=high)
      (KT84.Equivalence.same_sym eq) pos p h r src site dst
    have lt' : J<170 := by
      have l := congrArg List.length word
      have q : (loopPair 85 s t).length=2 := rfl
      rw [List.length_append] at l
      have lt2 : J<(decode (mark (cut d84 k) s t)).length := lt
      omega
    have v1 : View x (addII (decode (mark (cut d84 k) s t)) (crossings (mark (cut d84 k) s t)) I (J-I) P H Q) :=
      view
    rw [word,rank] at v1
    by_cases inside : J≤168
    · left
      have capI : I≤R.length := by omega
      obtain ⟨a1,a2⟩ := KT84.TwoBirth.take_drop R (loopPair 85 s t) (g:=I) capI
      have capG : J-I≤(R.drop I).length := by
        rw [List.length_drop]
        omega
      obtain ⟨b1,b2⟩ := KT84.TwoBirth.take_drop (R.drop I) (loopPair 85 s t) (g:=J-I) capG
      have split : addII (R++loopPair 85 s t) 85 I (J-I) P H Q=
          (R.take I++pair 86 87 P H (!H)++(R.drop I).take (J-I)++mates 86 87 P H (!H) Q++
            (R.drop I).drop (J-I))++loopPair 85 s t := by
        change (R++loopPair 85 s t).take I++pair 86 87 P H (!H)++((R++loopPair 85 s t).drop I).take (J-I)++
          mates 86 87 P H (!H) Q++((R++loopPair 85 s t).drop I).drop (J-I)=_
        rw [a1,a2,b1,b2]
        simp only [List.append_assoc]
      rw [split] at v1
      exact whole wide (x:=high) base bound rfl rfl rfl le inside top out
        (view_orbit (Orbit.cut _ _) v1)
    · have atJ : J=169 := by omega
      let M : Visit := ⟨85,s,t⟩
      let N : Visit := ⟨85,!s,t⟩
      have loop : Mate M N := ⟨rfl,rfl,rfl⟩
      have list : loopPair 85 s t=[M,N] := rfl
      have old : ∀ v∈R, v.name≠85 ∧ v.name≠86 ∧ v.name≠87 := by
        intro v hv
        have o := bound v hv
        omega
      by_cases early : I≤168
      · right
        have capI : I≤R.length := by omega
        obtain ⟨a1,a2⟩ := KT84.TwoBirth.take_drop R (loopPair 85 s t) (g:=I) capI
        obtain ⟨A,hA⟩ : ∃ A, A=R.take I := ⟨_,rfl⟩
        obtain ⟨D,hD⟩ : ∃ D, D=R.drop I := ⟨_,rfl⟩
        have whole : A++D=R := by rw [hA,hD,List.take_append_drop]
        have gap : J-I=(D++[M]).length := by
          rw [hD,List.length_append,List.length_drop]
          change J-I=R.length-I+1
          omega
        have tail2 : D++loopPair 85 s t=(D++[M])++[N] := by
          rw [list]
          simp
        obtain ⟨b1,b2⟩ := chop (D++[M]) [N]
        have split : addII (R++loopPair 85 s t) 85 I (J-I) P H Q=
            (A++pair 86 87 P H (!H)++D)++(M::(mates 86 87 P H (!H) Q++[N])) := by
          change (R++loopPair 85 s t).take I++pair 86 87 P H (!H)++((R++loopPair 85 s t).drop I).take (J-I)++
            mates 86 87 P H (!H) Q++((R++loopPair 85 s t).drop I).drop (J-I)=_
          rw [a1,a2,← hA,← hD,tail2,gap,b1,b2]
          simp
        rw [split] at v1
        have v2 := view_orbit (Orbit.cut _ _) v1
        cases Q with
        | false =>
          refine .wide (M:=M) (X:=⟨86,!P,H⟩) (Y:=⟨87,!P,!H⟩) (N:=N) (Z:=⟨86,P,H⟩) (T:=⟨87,P,!H⟩)
            (B:=A) (C:=D) ?_ ?_
          · refine ⟨loop,.inl ⟨⟨rfl,(Bool.not_not P).symm,rfl⟩,⟨rfl,(Bool.not_not P).symm,rfl⟩⟩,
              ?_,?_,?_,?_,?_,?_⟩
            · change (86 : Nat)≠87
              omega
            · change (85 : Nat)≠86
              omega
            · change (85 : Nat)≠87
              omega
            · rw [whole]
              exact old
            · rw [whole]
              exact base
            · rw [whole]
              exact quiet
          · have shape : (M::(mates 86 87 P H (!H) false++[N]))++(A++pair 86 87 P H (!H)++D)=
                openWord M ⟨86,!P,H⟩ ⟨87,!P,!H⟩ N ⟨86,P,H⟩ ⟨87,P,!H⟩ A D := by
              simp [openWord,mates,pair]
            rw [shape] at v2
            exact v2
        | true =>
          refine .wide (M:=M) (X:=⟨87,!P,!H⟩) (Y:=⟨86,!P,H⟩) (N:=N) (Z:=⟨86,P,H⟩) (T:=⟨87,P,!H⟩)
            (B:=A) (C:=D) ?_ ?_
          · refine ⟨loop,.inr ⟨⟨rfl,(Bool.not_not P).symm,rfl⟩,⟨rfl,(Bool.not_not P).symm,rfl⟩⟩,
              ?_,?_,?_,?_,?_,?_⟩
            · change (87 : Nat)≠86
              omega
            · change (85 : Nat)≠87
              omega
            · change (85 : Nat)≠86
              omega
            · rw [whole]
              intro v hv
              have o := old v hv
              exact ⟨o.1,o.2.2,o.2.1⟩
            · rw [whole]
              exact base
            · rw [whole]
              exact quiet
          · have shape : (M::(mates 86 87 P H (!H) true++[N]))++(A++pair 86 87 P H (!H)++D)=
                openWord M ⟨87,!P,!H⟩ ⟨86,!P,H⟩ N ⟨86,P,H⟩ ⟨87,P,!H⟩ A D := by
              simp [openWord,mates,pair]
            rw [shape] at v2
            exact v2
      · have atI : I=169 := by omega
        have zero : J-I=0 := by omega
        have fam : Family (mark (cut d84 k) s t) :=
          KT84.GapBirth.of_curl ⟨k,s,t,KT84.Kernel.same_refl _⟩
        cases Q with
        | true =>
          have b : Base (mark (cut d84 k) s t) (decode (mark (cut d84 k) s t)) := by
            refine ⟨⟨.refl _,?_⟩,?_⟩
            · rw [word,List.length_append,rank,width]
              first
                | done
                | rfl
            · intro v hv
              obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
              exact (KT84.Inventory.labels good z hz).2
          have v0 : View x (addII (decode (mark (cut d84 k) s t)) (crossings (mark (cut d84 k) s t)) I 0 P H true) := by
            rw [word,rank]
            rw [zero] at v1
            exact v1
          have capI : I≤(decode (mark (cut d84 k) s t)).length := by
            rw [word,List.length_append,width]
            have q : (loopPair 85 s t).length=2 := rfl
            omega
          exact (out (KT84.Wide.rii fam b capI v0)).elim
        | false =>
          right
          have lenM : (R++[M]).length=I := by
            rw [List.length_append,width]
            change 168+1=I
            omega
          have tail2 : R++loopPair 85 s t=(R++[M])++[N] := by
            rw [list]
            simp
          obtain ⟨b1,b2⟩ := chop (R++[M]) [N]
          rw [lenM] at b1 b2
          have split : addII (R++loopPair 85 s t) 85 I (J-I) P H false=
              R++(M::(pair 86 87 P H (!H)++mates 86 87 P H (!H) false++[N])) := by
            change (R++loopPair 85 s t).take I++pair 86 87 P H (!H)++((R++loopPair 85 s t).drop I).take (J-I)++
              mates 86 87 P H (!H) false++((R++loopPair 85 s t).drop I).drop (J-I)=_
            rw [tail2,zero,b1,b2,List.take_zero,List.drop_zero]
            simp
          rw [split] at v1
          have v2 := view_orbit (Orbit.cut _ _) v1
          refine .flat (M:=M) (X:=⟨86,P,H⟩) (Y:=⟨87,P,!H⟩) (N:=N) (Z:=⟨86,!P,H⟩) (T:=⟨87,!P,!H⟩) (W:=R)
            ⟨loop,.inl ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,?_,?_,?_,old,base,quiet⟩
            ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩ v2
          · change (86 : Nat)≠87
            omega
          · change (85 : Nat)≠86
            omega
          · change (85 : Nat)≠87
            omega

/-- The premise seedDown of Tops.first_drop. -/
theorem seed_down {table : List Row} (wide : KT84.Wide.RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {x y : Diagram} (seed : Seed table x) (lo : relation.lower x y) : K table y := by
  refine KT84.CoreDown.seeds down ?_ seed lo
  intro a x y curl up top out lo
  rcases classify wide curl up top out with ⟨c,core,birth⟩|split
  · exact KT84.CoreDown.core down core birth top lo
  · exact split_down split top lo

theorem first_drop {table : List Row} {peaks : List KT84.Tops.Peak} (root : KT84.Wide.RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, KT84.Cap86Join.SideClosed table r) (tops : ∀ r∈peaks, KT84.Tops.Closed table peaks r)
    (seedSide : ∀ {x y : Diagram}, Seed table x → relation.third x y →
      KT84.OneStep.Born table y ∨ KT84.OneStep.Top (peaks.map KT84.Tops.Peak.val) y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak :=
  KT84.Tops.first_drop root down rows tops (fun seed lo => seed_down root down seed lo) seedSide path below

#print axioms sites
#print axioms rest
#print axioms split_down
#print axioms whole
#print axioms classify
#print axioms seed_down
#print axioms first_drop
end KT84.CurlDown
