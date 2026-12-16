import Uncurl

/- The direct statement: a curl at the end of a valid diagram gives a
   valid diagram. New darts are inserted behind two old ones. -/
namespace KT84.Recurl
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Peel (mark labelsOK sign)
open KT84.LocalInventory (Occurs append_hits zero_hits)
open KT84.FaceTableMap (flat)
open KT84.Reverse (J)
open KT84.Uncurl (inner rotation corners mate_first mate_last mate_odd mate_even parts build)
open KamuiKnot.Sphere (faceNext incidenceOK checkFaces checkWalk FaceTable)
open KamuiKnot.Sphere.LabelRotation (R)

def Chain (f : Nat → Option Nat) : Nat → List Nat → Nat → Prop
  | x, [], y => f x=some y
  | x, c::l, y => f x=some c ∧ Chain f c l y

def expand (ins : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | x::w => x::(ins x++expand ins w)

theorem pass {f : Nat → Option Nat} {a y : Nat} {rest : List Nat} (l : List Nat) :
    ∀ c, Chain f c l y → checkWalk f a y rest=true → checkWalk f a c (l++y::rest)=true := by
  induction l with
  | nil =>
    intro c h tail
    have edge : f c=some y := h
    simp [checkWalk,edge,tail]
  | cons t l ih =>
    intro c h tail
    obtain ⟨edge,more⟩ := h
    simp [checkWalk,edge,ih t more tail]

theorem finish {f : Nat → Option Nat} {a : Nat} (l : List Nat) :
    ∀ c, Chain f c l a → checkWalk f a c l=true := by
  induction l with
  | nil =>
    intro c h
    have edge : f c=some a := h
    simp [checkWalk,edge]
  | cons t l ih =>
    intro c h
    obtain ⟨edge,more⟩ := h
    simp [checkWalk,edge,ih t more]

theorem walk {f F : Nat → Option Nat} {ins : Nat → List Nat}
    (link : ∀ x y, F x=some y → Chain f x (ins x) y) {a : Nat} (w : List Nat) :
    ∀ c, checkWalk F a c w=true → checkWalk f a c (ins c++expand ins w)=true := by
  induction w with
  | nil =>
    intro c h
    have edge : F c=some a := by simpa [checkWalk] using h
    have done' := finish (ins c) c (link c a edge)
    have same : ins c++expand ins []=ins c := List.append_nil _
    rw [same]
    exact done'
  | cons t w ih =>
    intro c h
    by_cases edge : F c=some t
    · have tail : checkWalk F a t w=true := by simpa [checkWalk,edge] using h
      exact pass (ins c) c (link c t edge) (ih t tail)
    · simp [checkWalk,edge] at h

theorem faces {f F : Nat → Option Nat} {ins : Nat → List Nat}
    (link : ∀ x y, F x=some y → Chain f x (ins x) y) (t : FaceTable) (ok : checkFaces F t=true) :
    checkFaces f (t.map (expand ins))=true := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    cases u with
    | nil => simp [checkFaces] at ok
    | cons a w =>
      by_cases valid : checkWalk F a a w=true
      · have tail : checkFaces F t=true := by simpa [checkFaces,valid] using ok
        have grown := walk link w a valid
        have whole : ((a::w)::t).map (expand ins)=(a::(ins a++expand ins w))::t.map (expand ins) := rfl
        rw [whole]
        simp [checkFaces,grown,ih tail]
      · simp [checkFaces,valid] at ok

theorem expand_append (ins : Nat → List Nat) (a b : List Nat) :
    expand ins (a++b)=expand ins a++expand ins b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have l : expand ins ((x::a)++b)=x::(ins x++expand ins (a++b)) := rfl
    have r : expand ins (x::a)=x::(ins x++expand ins a) := rfl
    rw [l,r,ih]
    simp

theorem expand_flat (ins : Nat → List Nat) (t : FaceTable) :
    flat (t.map (expand ins))=expand ins (flat t) := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    have l : flat ((w::t).map (expand ins))=expand ins w++flat (t.map (expand ins)) := rfl
    have r : flat (w::t)=w++flat t := rfl
    rw [l,r,ih,expand_append]

def ins (A B : List Nat) (last x : Nat) : List Nat := if x=0 then A else if x=last then B else []

theorem ins_first (A B : List Nat) (last : Nat) : ins A B last 0=A := rfl
theorem ins_last {A B : List Nat} {last : Nat} (ne : last≠0) : ins A B last last=B := by simp [ins,ne]
theorem ins_other {A B : List Nat} {last x : Nat} (a : x≠0) (b : x≠last) : ins A B last x=[] := by
  simp [ins,a,b]

theorem tally (A B : List Nat) {last : Nat} (ne : last≠0) (f : Nat → Bool) (l : List Nat) :
    segOccurrences f (expand (ins A B last) l)=segOccurrences f l+
      segOccurrences (fun q => q==0) l*segOccurrences f A+
      segOccurrences (fun q => q==last) l*segOccurrences f B := by
  induction l with
  | nil => simp [expand,segOccurrences]
  | cons x l ih =>
    have shape : expand (ins A B last) (x::l)=x::(ins A B last x++expand (ins A B last) l) := rfl
    have head : segOccurrences f (x::(ins A B last x++expand (ins A B last) l))=
        (if f x=true then 1 else 0)+segOccurrences f (ins A B last x++expand (ins A B last) l) := rfl
    have hf : segOccurrences f (x::l)=(if f x=true then 1 else 0)+segOccurrences f l := rfl
    have h0 : segOccurrences (fun q => q==0) (x::l)=
        (if (x==0)=true then 1 else 0)+segOccurrences (fun q => q==0) l := rfl
    have h1 : segOccurrences (fun q => q==last) (x::l)=
        (if (x==last)=true then 1 else 0)+segOccurrences (fun q => q==last) l := rfl
    rw [shape,head,append_hits,ih,hf,h0,h1]
    by_cases a : x=0
    · have p : (x==0)=true := by simp [a]
      have q : (x==last)=false := by simp [a,Ne.symm ne]
      rw [p,q,a,ins_first]
      simp only [ite_true,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_mul,Nat.one_mul]
      omega
    · by_cases b : x=last
      · have p : (x==0)=false := by simp [a]
        have q : (x==last)=true := by simp [b]
        rw [p,q,b,ins_last ne]
        simp only [ite_true,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_mul,Nat.one_mul]
        omega
      · have p : (x==0)=false := by simp [a]
        have q : (x==last)=false := by simp [b]
        have none : segOccurrences f ([] : List Nat)=0 := rfl
        rw [p,q,ins_other a b,none]
        simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
        omega

/-- A dart outside the first N places leaves less room for the others. -/
theorem room {N p : Nat} (big : N≤p) (l : List Nat) :
    segOccurrences (fun q => q==p) l+segOccurrences (KT84.Bypass.old N) l≤l.length := by
  induction l with
  | nil => simp [segOccurrences]
  | cons x l ih =>
    by_cases a : x<N
    · have ne : x≠p := by omega
      have s : (x==p)=false := by simp [ne]
      have t : KT84.Bypass.old N x=true := decide_eq_true a
      simp only [segOccurrences,s,t,ite_true,Bool.false_eq_true,ite_false,List.length_cons]
      omega
    · have t : KT84.Bypass.old N x=false := decide_eq_false a
      simp only [segOccurrences,t,Bool.false_eq_true,ite_false,List.length_cons]
      split <;> omega

theorem four_a (N p : Nat) : segOccurrences (fun q => q==p) [N+1]+(segOccurrences (fun q => q==p) [N]+
    segOccurrences (fun q => q==p) [N+2,N+3])=if N≤p ∧ p<N+4 then 1 else 0 := by
  simp only [segOccurrences,beq_iff_eq]
  repeat' split
  all_goals omega

theorem four_b (N p : Nat) : segOccurrences (fun q => q==p) [N+2]+(segOccurrences (fun q => q==p) [N+1,N]+
    segOccurrences (fun q => q==p) [N+3])=if N≤p ∧ p<N+4 then 1 else 0 := by
  simp only [segOccurrences,beq_iff_eq]
  repeat' split
  all_goals omega

/-- Where the darts next to the curl go. -/
theorem darts {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h))) (lab : labelsOK d)
    (pos : 0<crossings d) {L : Nat} (len : d.visits.length=L) (wide : 0<L) :
    ∃ m A B, (∀ x y, faceNext (diagram d) x=some y →
        Chain (faceNext (diagram (mark d s h))) x (ins A B (2*L-1) x) y) ∧
      faceNext (diagram (mark d s h)) m=some m ∧ A.length+B.length=3 ∧
      ∀ p, segOccurrences (fun q => q==p) [m]+(segOccurrences (fun q => q==p) A+
        segOccurrences (fun q => q==p) B)=if 2*L≤p ∧ p<2*L+4 then 1 else 0 := by
  have long : (mark d s h).visits.length=L+2 := by simp [mark,len]
  have small : (diagram d).visits.length=L := by simpa [diagram] using len
  have G (p : Nat) (cap : p<2*(L+2)) :
      faceNext (diagram (mark d s h)) p=R (diagram (mark d s h)) (J (mark d s h) p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have g (p : Nat) (cap : p<2*L) : faceNext (diagram d) p=R (diagram d) (J d p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have rot {p : Nat} (cap : p<2*L) : R (diagram (mark d s h)) p=R (diagram d) p :=
    rotation occ lab (by omega)
  have g0 : faceNext (diagram d) 0=R (diagram d) (2*L-1) := by
    rw [g 0 (by omega),mate_first d (by omega),len]
  have gl : faceNext (diagram d) (2*L-1)=R (diagram d) 0 := by
    have m := mate_last d (by omega)
    rw [len] at m
    rw [g (2*L-1) (by omega),m]
  have G0 : faceNext (diagram (mark d s h)) 0=R (diagram (mark d s h)) (2*L+3) := by
    have m := mate_first (mark d s h) (by omega)
    rw [long] at m
    rw [G 0 (by omega),m,show 2*(L+2)-1=2*L+3 by omega]
  have Gl : faceNext (diagram (mark d s h)) (2*L-1)=R (diagram (mark d s h)) (2*L) := by
    rw [G (2*L-1) (by omega),mate_odd _ (by omega) (by omega),show 2*L-1+1=2*L by omega]
  have n0 : faceNext (diagram (mark d s h)) (2*L)=faceNext (diagram d) 0 := by
    rw [G (2*L) (by omega),mate_even _ (by omega) (by omega) (by omega),rot (by omega),g0]
  have n1 : faceNext (diagram (mark d s h)) (2*L+1)=R (diagram (mark d s h)) (2*L+2) := by
    rw [G (2*L+1) (by omega),mate_odd _ (by omega) (by omega)]
  have n2 : faceNext (diagram (mark d s h)) (2*L+2)=R (diagram (mark d s h)) (2*L+1) := by
    rw [G (2*L+2) (by omega),mate_even _ (by omega) (by omega) (by omega),show 2*L+2-1=2*L+1 by omega]
  have n3 : faceNext (diagram (mark d s h)) (2*L+3)=faceNext (diagram d) (2*L-1) := by
    have m := mate_last (mark d s h) (by omega)
    rw [long,show 2*(L+2)-1=2*L+3 by omega] at m
    rw [G (2*L+3) (by omega),m,rot (by omega),gl]
  have middle {A B : List Nat} {x y : Nat} (a : x≠0) (b : x≠2*L-1)
      (e : faceNext (diagram d) x=some y) :
      Chain (faceNext (diagram (mark d s h))) x (ins A B (2*L-1) x) y := by
    have cap := KT84.UndoSwap.port_bound e
    have inside : KT84.ProjectIII.Interior d x := ⟨by omega,by omega⟩
    rw [ins_other a b]
    change faceNext (diagram (mark d s h)) x=some y
    rw [KT84.ProjectIII.face_mark inside s h lab pos]
    exact e
  have last : 2*L-1≠0 := by omega
  rcases corners occ len with ⟨c0,c2,c1,c3⟩|⟨c0,c3,c1,c2⟩
  · refine ⟨2*L+1,[2*L],[2*L+2,2*L+3],?_,n1.trans c2,rfl,four_a (2*L)⟩
    intro x y e
    by_cases a : x=0
    · rw [a] at e ⊢
      rw [ins_first]
      exact ⟨G0.trans c3,n0.trans e⟩
    · by_cases b : x=2*L-1
      · rw [b] at e ⊢
        rw [ins_last last]
        exact ⟨Gl.trans c0,n2.trans c1,n3.trans e⟩
      · exact middle a b e
  · refine ⟨2*L+2,[2*L+1,2*L],[2*L+3],?_,n2.trans c1,rfl,four_b (2*L)⟩
    intro x y e
    by_cases a : x=0
    · rw [a] at e ⊢
      rw [ins_first]
      exact ⟨G0.trans c3,n1.trans c2,n0.trans e⟩
    · by_cases b : x=2*L-1
      · rw [b] at e ⊢
        rw [ins_last last]
        exact ⟨Gl.trans c0,n3.trans e⟩
      · exact middle a b e

theorem valid {d : Diagram} (v : Valid d) (pos : 0<crossings d) (s h : Bool) : Valid (mark d s h) := by
  have size := KT84.StoredFold.span v pos
  have lab : labelsOK d := KT84.Inventory.labels v
  have signs : validSigns (mark d s h)=true := by
    have old := v.1
    cases h <;> simpa [mark,validSigns,KT84.Peel.sign] using old
  have occ := KT84.LocalInventory.mark (KT84.LocalInventory.of_valid v) s h
  have card : (diagram d).cw.length=crossings d := by simp [diagram,crossings]
  have card' : (diagram (mark d s h)).cw.length=crossings d+1 := by simp [diagram,mark,crossings]
  have wide : (diagram (mark d s h)).visits.length=2*(crossings d+1) := by
    have q : (diagram (mark d s h)).visits.length=d.visits.length+2 := by simp [diagram,mark]
    omega
  obtain ⟨_,t,ok⟩ := v
  have inc := (KamuiKnot.Sphere.check_sound _ _ ok).1
  have walks : checkFaces (faceNext (diagram d)) t=true := by
    simpa only [KamuiKnot.Sphere.check,inc,ite_true] using ok
  obtain ⟨num,once⟩ := parts (by omega) inc
  have total : (flat t).length=4*crossings d := by
    have nz : (diagram d).cw.length≠0 := by omega
    have i := inc
    simp [incidenceOK,nz] at i
    have l : (flat t).length=4*(diagram d).cw.length := i.1.2
    omega
  rw [card] at num once
  obtain ⟨m,A,B,link,fixed,abs,four⟩ := darts occ lab pos rfl (by omega)
  have last : 2*d.visits.length-1≠0 := by omega
  have first := once 0 (by omega)
  have final := once (2*d.visits.length-1) (by omega)
  have old := KT84.Bypass.below (flat t) (4*crossings d) once
  let T : FaceTable := [m]::t.map (expand (ins A B (2*d.visits.length-1)))
  have body : flat T=[m]++expand (ins A B (2*d.visits.length-1)) (flat t) := by
    have l : flat T=[m]++flat (t.map (expand (ins A B (2*d.visits.length-1)))) := rfl
    rw [l,expand_flat]
  have again : incidenceOK (diagram (mark d s h)) T=true := by
    apply build (by omega) occ (by omega)
    · have l : T.length=t.length+1 := by simp [T]
      omega
    · have one := tally A B last (fun _ => true) (flat t)
      have every (w : List Nat) : segOccurrences (fun _ => true) w=w.length :=
        KT84.FaceTableMap.full (fun _ _ => rfl)
      simp only [every,first,final,Nat.one_mul] at one
      have l : ([m] : List Nat).length=1 := rfl
      rw [body,List.length_append,l,card']
      omega
    · intro p hp
      rw [card'] at hp
      have one := tally A B last (fun q => q==p) (flat t)
      rw [first,final,Nat.one_mul,Nat.one_mul] at one
      rw [body,append_hits]
      have f := four p
      by_cases small : p<4*crossings d
      · have o := once p small
        rw [if_neg (by omega)] at f
        omega
      · have o := room (N:=4*crossings d) (p:=p) (by omega) (flat t)
        rw [if_pos (by omega)] at f
        omega
  have good : checkFaces (faceNext (diagram (mark d s h))) T=true := by
    have l := faces link t walks
    simp [T,checkFaces,checkWalk,fixed,l]
  exact ⟨signs,T,by simp [KamuiKnot.Sphere.check,again,good]⟩

#print axioms faces
#print axioms tally
#print axioms darts
#print axioms valid
end KT84.Recurl
