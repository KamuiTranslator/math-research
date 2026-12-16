import Reverse
namespace KT84.Ports
open H7.Raw KT84.Kernel KT84.Reverse

abbrev Port (d : Diagram) := Fin (2*d.visits.length)

/-- Formula for traversing the edge of a valid dart, including each seam. -/
def adjacent (w p : Nat) :=
  if p%2 = 1 then (if p+1=w then 0 else p+1)
  else if p=0 then w-1 else p-1

theorem j_formula {d : Diagram} (p : Port d) : J d p.val = adjacent (2*d.visits.length) p.val := by
  have h := p.isLt
  let W := 2*d.visits.length
  change (if p.val%2=1 then (p.val+1)%W else (p.val+W-1)%W) = adjacent W p.val
  have cap : p.val < W := h
  by_cases odd : p.val%2=1
  · by_cases seam : p.val+1=W
    · simp [adjacent,odd,seam]
    · have lt : p.val+1<W := by omega
      simp [adjacent,odd,seam,Nat.mod_eq_of_lt lt]
  · by_cases first : p.val=0
    · have lt : W-1<W := by omega
      simp [adjacent,odd,first,Nat.mod_eq_of_lt lt]
    · have eq : p.val+W-1 = p.val-1+W := by omega
      have lt : p.val-1<W := by omega
      simp [adjacent,odd,first,eq,Nat.mod_eq_of_lt lt]

theorem j_bound {d : Diagram} (p : Port d) : J d p.val < 2*d.visits.length := by
  rw [j_formula]
  have h := p.isLt
  unfold adjacent
  split <;> split <;> omega

def j {d : Diagram} (p : Port d) : Port d := ⟨J d p.val,j_bound p⟩

theorem j_twice {d : Diagram} (p : Port d) : j (j p) = p := by
  apply Fin.ext
  change J d (j p).val = p.val
  rw [j_formula]
  change adjacent (2*d.visits.length) (J d p.val) = p.val
  rw [j_formula]
  have h := p.isLt
  unfold adjacent
  split <;> split <;> split <;> split <;> omega

def edgeIndex (n p : Nat) :=
  if p%2=1 then p/2 else if p=0 then n-1 else p/2-1

theorem edge_formula {n p : Nat} (cap : p < 2*n) : edgeAt n p = edgeIndex n p := by
  by_cases odd : p%2=1
  · simp [edgeAt,edgeIndex,odd]
  · by_cases first : p=0
    · have lt : n-1<n := by omega
      simp [edgeAt,edgeIndex,odd,first,Nat.mod_eq_of_lt lt]
    · have eq : p/2+n-1=p/2-1+n := by omega
      have lt : p/2-1<n := by omega
      simp [edgeAt,edgeIndex,odd,first,eq,Nat.mod_eq_of_lt lt]

theorem same_edge {d : Diagram} (p : Port d) :
    edgeAt d.visits.length (j p).val = edgeAt d.visits.length p.val := by
  rw [edge_formula (j p).isLt,edge_formula p.isLt]
  change edgeIndex d.visits.length (J d p.val) = _
  rw [j_formula]
  have h := p.isLt
  unfold adjacent edgeIndex
  split <;> split <;> split <;> first | omega | split <;> omega

theorem bad_out_of_range : J KT84.Kernel.seamHigh (J KT84.Kernel.seamHigh 348) = 0 := by
  decide +kernel

#print axioms j_bound
#print axioms j_twice
#print axioms same_edge
#print axioms bad_out_of_range
end KT84.Ports
