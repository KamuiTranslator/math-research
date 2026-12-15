import Nine91Theorem

/-! Canonical application to K = ℚ(ρ) ⊆ ℝ, without supplying a field,
    a generator, a real embedding, or an enumeration of the complex ones. -/
namespace Nine91
noncomputable section
set_option maxHeartbeats 2000000

def generatedReal (p : ℝ) : Subfield ℝ where
  carrier := {x | ∀ L : Subfield ℝ, p ∈ L → x ∈ L}
  zero_mem' := fun L _ => L.zero_mem
  one_mem' := fun L _ => L.one_mem
  add_mem' := fun hx hy L h => L.add_mem (hx L h) (hy L h)
  mul_mem' := fun hx hy L h => L.mul_mem (hx L h) (hy L h)
  neg_mem' := fun hx L h => L.neg_mem (hx L h)
  inv_mem' := fun _ hx L h => L.inv_mem (hx L h)

def generator (p : ℝ) : generatedReal p := ⟨p, fun _ hp => hp⟩

def inclusion (p : ℝ) : generatedReal p →+* ℝ where
  toFun := fun z => z.val
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

def imageField (p : ℝ) (L : Subfield (generatedReal p)) : Subfield ℝ where
  carrier := {x | ∃ z : generatedReal p, z ∈ L ∧ inclusion p z = x}
  zero_mem' := ⟨0,L.zero_mem,map_zero _⟩
  one_mem' := ⟨1,L.one_mem,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,L.add_mem hx hy,map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,L.mul_mem hx hy,map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,L.neg_mem hx,map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,L.inv_mem hx,map_inv₀ _ _⟩

theorem generates_root (p : ℝ) : Generates (generator p) := by
  intro L hp x
  have mem : p ∈ imageField p L := ⟨generator p,hp,rfl⟩
  have xm : inclusion p x ∈ imageField p L := x.property (imageField p L) mem
  obtain ⟨z,hz,e⟩ := xm
  exact (inclusion p).injective e ▸ hz

abbrev Radical (B C : ℕ) := generatedReal (rho B C)

theorem radical_theorem9 {B C : ℕ} (ppw : PPW (Radical B C))
    (bp : 4096≤B) (be : B%2=0) (co : C%2=1) (sf : Box90.free (B^2+C^2))
    (rg : 64*(B:ℝ)^2≤R B C) :
    ∃ F : Data B C (Radical B C),
      F.place=inclusion (rho B C) ∧ F.p=generator (rho B C) ∧
        (letI := places F (by omega) (by omega); Result F) :=
  theorem9 ppw (inclusion _) (generator _) (generates_root _) rfl bp be co sf rg

#print axioms generates_root
#print axioms radical_theorem9
#check radical_theorem9
end
end Nine91
