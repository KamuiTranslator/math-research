import RIShell

namespace KT84.TwoSeeds
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Kernel
open KT84.Ports
open KT84.FaceLabels (label)
open KT84.Peel (mark)
open KT84.ProjectIII (Interior)
open KT84.UndoSwap (port_bound)
open KamuiKnot.Sphere (faceNext)

def seed (d : Diagram) (p : Nat) := p=0 ∨ p=2*d.visits.length-1

theorem old_successor {d : Diagram} (raw : KT84.LocalCarry.Data d) (s h : Bool) {p q : Nat}
    (walk : faceNext (diagram (mark d s h)) p=some q) (cap : q<2*(mark d s h).visits.length)
    (old : Interior d p) : q<2*d.visits.length := by
  let g := mark d s h
  let z := KT84.Reverse.J g p
  let P : Port g := ⟨p,port_bound walk⟩
  have small : z/2<d.visits.length := by
    change KT84.Reverse.J g P.val / 2 < d.visits.length
    rw [j_formula]
    change adjacent (2*g.visits.length) p / 2 < d.visits.length
    obtain ⟨pos,range⟩ := old
    unfold adjacent
    repeat' split
    all_goals omega
  have atZ : label g (z/2) ≤ crossings d := by
    change (get (mark d s h) (z/2)).natAbs ≤ crossings d
    rw [KT84.ProjectIII.get_mark s h small]
    have atT : d.visits[z/2]?=some (d.visits[z/2]'small) := List.getElem?_eq_getElem small
    change (d.visits[z/2]?.getD 0).natAbs ≤ crossings d
    rw [atT]
    exact (KT84.LocalCarry.range raw (List.mem_of_getElem? atT)).2
  have corner := (KT84.NormalSide.corner (KT84.LocalInventory.mark raw.inventory s h) walk).1
  by_cases next : q<2*d.visits.length
  · exact next
  · have idn : label g (q/2)=crossings d+1 := KT84.MarkedSide.fresh_visit s h (by omega) (by omega)
    change label g (z/2)=label g (q/2) at corner
    omega

theorem two {d : Diagram} (raw : KT84.LocalCarry.Data d) (s h : Bool) {p q r : Nat}
    (ok : triangle (mark d s h) p q r=true) :
    (Interior d p ∧ Interior d q ∧ Interior d r) ∨ (seed d p ∨ seed d q ∨ seed d r) := by
  let g := mark d s h
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cyc,dist⟩,_⟩,_⟩ := ok
  have pc := port_bound cyc.1
  have qc := port_bound cyc.2.1
  have rc := port_bound cyc.2.2
  by_cases seeds : seed d p ∨ seed d q ∨ seed d r
  · exact .inr seeds
  have inside {v : Nat} (low : v<2*d.visits.length) (excluded : ¬seed d v) : Interior d v := by
    unfold seed at excluded
    unfold Interior
    omega
  have pToQ (ip : Interior d p) := inside (old_successor raw s h cyc.1 qc ip) (fun z => seeds (.inr (.inl z)))
  have qToR (iq : Interior d q) := inside (old_successor raw s h cyc.2.1 rc iq) (fun z => seeds (.inr (.inr z)))
  have rToP (ir : Interior d r) := inside (old_successor raw s h cyc.2.2 pc ir) (fun z => seeds (.inl z))
  have old : p<2*d.visits.length ∨ q<2*d.visits.length := by
    by_cases a : p<2*d.visits.length
    · exact .inl a
    by_cases b : q<2*d.visits.length
    · exact .inr b
    have pl : label g (p/2)=crossings d+1 := KT84.MarkedSide.fresh_visit s h (by omega) (by omega)
    have ql : label g (q/2)=crossings d+1 := KT84.MarkedSide.fresh_visit s h (by omega) (by omega)
    have diff := dist.2
    change [label g (p/2),label g (q/2),label g (r/2)].Nodup at diff
    rw [pl,ql] at diff
    simp at diff
  have ip := old.elim (fun a => inside a (fun z => seeds (.inl z)))
    (fun b => rToP (qToR (inside b (fun z => seeds (.inr (.inl z))))))
  exact .inl ⟨ip,pToQ ip,qToR (pToQ ip)⟩

/-- Each seed follows two actual face successors. The three raw ordered
    outputs are tested separately; no equality under cyclic shift is needed. -/
def test (g : Diagram) (ys : List Diagram) (a b c : Nat) :=
  !(triangle g a b c) || decide (output g a b c ∈ ys)

def fromSeed (g : Diagram) (ys : List Diagram) (a : Nat) :=
  let f := faceNext (diagram g)
  match f a with
  | none => true
  | some b => match f b with
    | none => true
    | some c => test g ys a b c && test g ys b c a && test g ys c a b

def scan (d : Diagram) (s h : Bool) (ys : List Diagram) :=
  fromSeed (mark d s h) ys 0 && fromSeed (mark d s h) ys (2*d.visits.length-1)

theorem sound {d : Diagram} (raw : KT84.LocalCarry.Data d) {s h : Bool} {p q r : Nat}
    {ys : List Diagram} (checked : scan d s h ys=true) (ok : triangle (mark d s h) p q r=true) :
    (Interior d p ∧ Interior d q ∧ Interior d r) ∨ output (mark d s h) p q r ∈ ys := by
  rcases two raw s h ok with ins|selected
  · exact .inl ins
  right
  let g := mark d s h
  have atS {t : Nat} (isSeed : seed d t) : fromSeed g ys t=true := by
    have pass : fromSeed g ys 0=true ∧ fromSeed g ys (2*d.visits.length-1)=true := by
      simpa only [scan,Bool.and_eq_true] using checked
    rcases isSeed with rfl|rfl
    · exact pass.1
    · exact pass.2
  have result (hit : test g ys p q r=true) : output g p q r ∈ ys := by simpa [test,g,ok] using hit
  have face := ok
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at face
  have c := face.1.1.1
  rcases selected with atP|atQ|atR
  · have v := atS atP
    change fromSeed (mark d s h) ys _ = true at v
    simp only [fromSeed,c.1,c.2.1,Bool.and_eq_true] at v
    exact result v.1.1
  · have v := atS atQ
    change fromSeed (mark d s h) ys _ = true at v
    simp only [fromSeed,c.2.1,c.2.2,Bool.and_eq_true] at v
    exact result v.2
  · have v := atS atR
    change fromSeed (mark d s h) ys _ = true at v
    simp only [fromSeed,c.2.2,c.1,Bool.and_eq_true] at v
    exact result v.1.2

#print axioms old_successor
#print axioms two
#print axioms sound
end KT84.TwoSeeds
