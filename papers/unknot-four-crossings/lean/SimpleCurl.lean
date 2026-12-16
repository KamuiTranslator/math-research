import RootCurl

namespace KT84.SimpleCurl
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface
open KT84.RootShadow (endsKey Simple simple_cut)
open KT84.LensAtMark (hi old)
open KT84.ShadowBigon (sides)
open KT84.CutMark (cut)
open KT84.Peel (mark)
open KT84.RootCurl (Curl85)

theorem unordered {a b c d : Nat} (h : (min a b,max a b)=(min c d,max c d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have small := congrArg Prod.fst h
  have large := congrArg Prod.snd h
  change min a b=min c d at small
  change max a b=max c d at large
  omega

theorem map_unique {A B C : Type} (f : A → B) (g : A → C) (xs : List A)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, g a=g b → f a=f b) (old : (xs.map f).Nodup) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ok := List.nodup_cons.mp old
    refine List.nodup_cons.mpr ⟨?_,ih (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb])) ok.2⟩
    intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    exact ok.1 (List.mem_map.mpr ⟨a,ha,inj a (by simp [ha]) x (by simp) eq⟩)

theorem rename {w : Word} {f g : Nat → Nat} (inv : ∀ v ∈ w, g (f v.name)=v.name)
    (ok : Simple w) : Simple (w.map (renamed f)) := by
  unfold Simple at *
  rw [ring_map,List.map_map]
  apply map_unique endsKey _ (ring w) _ ok
  intro a ha b hb eq
  have ua := vertices (u:=a.1) (v:=a.2) ha
  have ub := vertices (u:=b.1) (v:=b.2) hb
  have pull {v u : Visit} (hv : v∈w) (hu : u∈w) (h : f v.name=f u.name) : v.name=u.name :=
    (inv _ hv).symm.trans ((congrArg g h).trans (inv _ hu))
  rcases unordered eq with ⟨l,r⟩|⟨l,r⟩
  · simp [endsKey,pull ua.1 ub.1 l,pull ua.2 ub.2 r]
  · simp [endsKey,pull ua.1 ub.2 l,pull ua.2 ub.1 r,Nat.min_comm,Nat.max_comm]

theorem orbit {w t : Word} (ident : Orbit w t) (ok : Simple w) : Simple t := by
  obtain ⟨_,⟨a,b,rfl,rfl⟩,f,g,rfl,back⟩ := KT84.Normal.single_cut ident
  exact rename back ((simple_cut a b).mp ok)

theorem inserted {a b : Visit} {w : Word} {m : Nat} (p h : Bool)
    (simple : Simple (old a b w)) (different : a.name≠b.name) (fresh : ∀ z∈old a b w, z.name≠m) :
    Simple (loopPair m p h ++ old a b w) := by
  let u : Visit := ⟨m,p,h⟩
  let v : Visit := ⟨m,!p,h⟩
  let es := sides w a b
  let K := es.map endsKey
  have form : ring (old a b w)= es ++ [(a,b)] := by
    change trail b ((w++[a])++[b])=_
    rw [List.append_assoc]
    exact trail_split b a w [b]
  have ordered := simple
  unfold Simple at ordered
  rw [form,List.map_append] at ordered
  have tail : K.Nodup := (List.nodup_cons.mp (List.perm_append_comm.nodup_iff.mp ordered)).2
  have x := fresh a (by simp [old])
  have y := fresh b (by simp [old])
  have absent {A B : Visit} (uses : A.name=m ∨ B.name=m) : endsKey (A,B)∉K := by
    intro mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    have good := trail_vertices (u:=e.1) (v:=e.2) he
    have left := fresh _ good.1
    have right := fresh _ good.2
    rcases unordered eq with ⟨l,r⟩|⟨l,r⟩ <;> grind
  have au := absent (A:=a) (B:=u) (.inr rfl)
  have uv := absent (A:=u) (B:=v) (.inl rfl)
  have vb := absent (A:=v) (B:=b) (.inl rfl)
  have au_uv : endsKey (a,u) ≠ endsKey (u,v) := by intro e; rcases unordered e with z|z <;> exact x z.1
  have uv_vb : endsKey (u,v) ≠ endsKey (v,b) := by
    intro e; rcases unordered e with z|z
    · exact y z.2.symm
    · exact y z.1.symm
  have au_vb : endsKey (a,u) ≠ endsKey (v,b) := by
    intro e; rcases unordered e with z|z
    · exact x z.1
    · exact different z.1
  change ((ring (hi u v a b w)).map endsKey).Nodup
  rw [KT84.LensAtMark.arcs]
  change (endsKey (u,v)::endsKey (v,b)::(es++[(a,u)]).map endsKey).Nodup
  rw [List.map_append]
  have rotated : (endsKey (a,u)::endsKey (u,v)::endsKey (v,b)::K).Nodup := by
    simp [au_uv,au_vb,uv_vb,au,vb,uv,tail]
  let front := endsKey (u,v)::endsKey (v,b)::K
  change (front ++ [endsKey (a,u)]).Nodup
  exact (show (front ++ [endsKey (a,u)]).Nodup ↔ ([endsKey (a,u)] ++ front).Nodup from
    List.perm_append_comm.nodup_iff).mpr rotated

theorem all {x : Diagram} (shell : Curl85 x) : Simple (decode x) := by
  obtain ⟨k,p,h,eq⟩ := shell
  let d := cut d84 k
  have e := KT84.CutMark.same d84 k
  have len : (decode d).length=168 := KT84.RootCurl.root_len _
  obtain ⟨a,b,w,shape⟩ := KT84.AllKinkDown.ends (w:=decode d) (by omega)
  have good : Simple (decode d) := orbit e.1 KT84.RootShadow.root_simple
  have no := KT84.RootCurl.quiet_gap k
  change KT84.RootSites.Forbidden (decode d) at no
  rw [shape] at no good
  have ne : a.name≠b.name := fun z => no _ (KT84.LensAtMark.old_arc a b w) (.inl z)
  have lab : KT84.Peel.labelsOK d := KT84.CutMark.valid_labels rootCell.property k
  have fresh : ∀ z∈old a b w, z.name≠crossings d+1 := by
    intro z hz
    rw [← shape] at hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have bound := (lab t ht).2
    change t.natAbs≠crossings d+1
    omega
  apply orbit eq.1.sym
  change Simple (decode (mark d p h))
  rw [KT84.Peel.decode_mark d p h lab,shape]
  exact (simple_cut _ _).mp (inserted p h good ne fresh)

#print axioms orbit
#print axioms inserted
#print axioms all
end KT84.SimpleCurl
