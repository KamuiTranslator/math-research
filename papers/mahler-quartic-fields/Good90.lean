import Prime90
open Finset
namespace Box90
set_option maxHeartbeats 2000000

def evens (U : ℕ) := (range (U-U/2)).image (fun i => 2*(U/2+1+i))
def odds (Y : ℕ) := Y+1+Y%2
def tests (Y : ℕ) := (range (3*Y+1)).filter (fun p => Nat.Prime p ∧ 3≤p)
def keep (U Y : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (evens U).sigma fun b => range (Y/2) \ ((tests Y).biUnion fun p => bad p b (odds Y) (Y/2))
def pairs (U Y : ℕ) : Finset (ℕ × ℕ) :=
  (keep U Y).image (fun x => (x.1,odds Y + 2*x.2))
def rad (x : ℕ × ℕ) := x.1^2+x.2^2
def free (D : ℕ) : Prop := ∀ d:ℕ, d^2 ∣ D → d=1

theorem evens_ok {U b : ℕ} (hb : b ∈ evens U) :
    U<b ∧ b≤2*U ∧ 2∣b := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  rw [mem_range] at hi
  exact ⟨by omega,by omega,dvd_mul_right _ _⟩

theorem pairs_card {U Y k : ℕ} (us : 17280≤k) (large : 960*2^k≤Y) (ys : 3≤Y) :
    U*Y ≤ 288*(pairs U Y).card := by
  have hp (p : ℕ) (h : p ∈ tests Y) : Nat.Prime p ∧ 3≤p ∧ p≤3*Y := by
    obtain ⟨lo,pp,hi⟩ := mem_filter.mp h
    exact ⟨pp,hi,Nat.le_of_lt_succ (mem_range.mp lo)⟩
  have h3 : 3∈tests Y := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,le_rfl⟩
  have small : 240*(tests Y).card ≤ Y/2 := few (k:=k) (M:=3*Y) (tests Y)
    (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) (by omega) us (by omega)
  have E : (evens U).card=U-U/2 := by
    unfold evens
    rw [card_image_of_injective,card_range]
    intro i j h
    dsimp at h
    omega
  have c := box_count (U:=U) (r:=odds Y) (evens U) (tests Y)
    (fun b hb => ⟨Nat.zero_lt_of_lt (evens_ok hb).1,(evens_ok hb).2⟩)
    (by omega) h3 hp small
  have ce : (pairs U Y).card = count (evens U) (tests Y) (odds Y) (Y/2) := by
    unfold pairs keep
    rw [card_image_of_injective,card_sigma]
    · rfl
    · rintro ⟨a,i⟩ ⟨b,j⟩ h
      simp only [Prod.mk.injEq,add_right_inj] at h
      obtain ⟨rfl,h⟩ := h
      have : i=j := by omega
      rw [this]
  rw [←ce] at c
  have hh : U≤2*(evens U).card := by omega
  have hj : Y≤3*(Y/2) := by omega
  nlinarith only [c,Nat.mul_le_mul hh hj]

theorem pairs_ok {U Y : ℕ} (hu : U≤Y) {x : ℕ × ℕ} (hx : x∈pairs U Y) :
    U<x.1 ∧ x.1≤2*U ∧ 2∣x.1 ∧ Y<x.2 ∧ x.2≤2*Y ∧ x.2%2=1 ∧
    rad x ≤ (3*Y)^2 ∧ free (rad x) := by
  obtain ⟨⟨b,i⟩,he,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,hi⟩ := mem_sigma.mp he
  obtain ⟨h1,h2,h3⟩ := evens_ok hb
  obtain ⟨hj,hs⟩ := mem_sdiff.mp hi
  rw [mem_range] at hj
  change i<Y/2 at hj
  change b≤2*U at h2
  let c := odds Y+2*i
  change U<b ∧ b≤2*U ∧ 2∣b ∧ Y<c ∧ c≤2*Y ∧ c%2=1 ∧
    b^2+c^2 ≤ (3*Y)^2 ∧ free (b^2+c^2)
  have h4 : Y<c := by unfold c odds;omega
  have h5 : c≤2*Y := by unfold c odds;omega
  have h6 : c%2=1 := by unfold c odds;omega
  have h7 : b^2+c^2 ≤ (3*Y)^2 := by
    nlinarith [Nat.pow_le_pow_left (show b≤2*Y by omega) 2, Nat.pow_le_pow_left h5 2]
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_⟩
  intro d hd
  by_contra q
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd q
  have hpp := dvd_trans (pow_dvd_pow_of_dvd hp 2) hd
  have ps : p≤3*Y := (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    ((Nat.le_of_dvd (by have : 0<c := by omega
                        positivity) hpp).trans h7)
  have lo : 3≤p := by
    have l := pr.two_le
    by_contra h
    have e : p=2 := by omega
    subst p
    have wd := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2∣(2:ℕ)^2) hpp)
    rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod c,Nat.dvd_iff_mod_eq_zero.mp h3,h6] at wd
    norm_num at wd
  exact hs (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,lo⟩,
    mem_filter.mpr ⟨mem_range.mpr hj,hpp⟩⟩)

theorem inj_rad {U Y : ℕ} (sm : (2*U)^2≤Y) : Set.InjOn rad ↑(pairs U Y) := by
  have hu : U≤Y := by nlinarith
  have lo (x) (h : x∈pairs U Y) : x.2^2 ≤ rad x ∧ rad x < (x.2+1)^2 := by
    obtain ⟨_,b,_,c,_⟩ := pairs_ok hu h
    unfold rad
    constructor
    · omega
    · nlinarith [Nat.pow_le_pow_left b 2]
  intro x hx y hy eq
  obtain ⟨h1,h2⟩ := lo x hx
  obtain ⟨h3,h4⟩ := lo y hy
  have e : x.2=y.2 := by
    rcases lt_trichotomy x.2 y.2 with lt|he|gt
    · have : (x.2+1)^2 ≤ y.2^2 := Nat.pow_le_pow_left lt 2
      omega
    · exact he
    · have : (y.2+1)^2 ≤ x.2^2 := Nat.pow_le_pow_left gt 2
      omega
  unfold rad at eq
  rw [e] at eq
  have he := Nat.add_right_cancel eq
  exact Prod.ext (le_antisymm ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp he.le)
    ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp he.ge)) e

theorem count_rad {U Y k : ℕ} (us : 17280≤k) (large : 960*2^k≤Y) (ys : 3≤Y)
    (sm : (2*U)^2≤Y) :
    U*Y ≤ 288*((pairs U Y).image rad).card ∧
    ∀ D ∈ (pairs U Y).image rad, free D ∧ Y^2 < D ∧ D≤(3*Y)^2 := by
  constructor
  · rw [card_image_of_injOn (inj_rad sm)]
    exact pairs_card us large ys
  · intro D h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,_,lo,_,_,hi,sq⟩ := pairs_ok (by nlinarith : U≤Y) hx
    exact ⟨sq, (Nat.pow_lt_pow_left lo (by decide : 2≠0)).trans_le (Nat.le_add_left _ _), hi⟩

#print axioms pairs_card
#print axioms pairs_ok
#print axioms inj_rad
#print axioms count_rad
end Box90
