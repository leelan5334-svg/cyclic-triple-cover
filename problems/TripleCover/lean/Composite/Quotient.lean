import Composite.Period

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

abbrev quotientMap (H : AddSubgroup G) := QuotientAddGroup.mk' H

omit [Fintype G] in
theorem qeq : quotientMap H a = quotientMap H b ↔ a-b ∈ H :=
  QuotientAddGroup.eq_iff_sub_mem

omit [Fintype G] in
theorem qsur (H : AddSubgroup G) : Function.Surjective (quotientMap H) :=
  QuotientAddGroup.mk'_surjective H

theorem fill_count (H : AddSubgroup G) (A : Finset G) :
    (fill H A).card = (A.image (quotientMap H)).card * (pts H).card := by
  let f := quotientMap H
  have maps : (fill H A : Set G).MapsTo f (A.image f) := by
    intro x hx
    obtain ⟨a,ha,e⟩ := mem_fill.mp hx
    exact mem_image.mpr ⟨a,ha,(qeq.mpr e).symm⟩
  have each (i) (hi : i ∈ A.image f) :
      ((fill H A).filter fun g => f g=i).card = (pts H).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have eq : (fill H A).filter (fun g => f g=f a) = orb H a := by
      ext x
      rw [mem_filter,mem_orb]
      exact ⟨fun h => qeq.mp h.2,fun e => ⟨mem_fill.mpr ⟨a,ha,e⟩,qeq.mpr e⟩⟩
    rw [eq,orb_size]
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem quotient_size (H : AddSubgroup G) :
    Fintype.card G = Fintype.card (G ⧸ H) * (pts H).card := by
  have e := fill_count H univ
  have full : fill H univ = univ := eq_univ_of_forall fun _ => subset_fill _ _ (mem_univ _)
  have onto : univ.image (quotientMap H) = univ := by
    ext i
    obtain ⟨x,rfl⟩ := qsur H i
    exact iff_of_true (mem_image_of_mem _ (mem_univ _)) (mem_univ _)
  rwa [full,onto,card_univ,card_univ] at e

theorem divides_card (h : H ≤ per S) : (pts H).card ∣ S.card := by
  have e := fill_count H S
  rw [fill_eq h] at e
  exact e.symm ▸ dvd_mul_left _ _

theorem divides_group (h : L ≤ H) : (pts L).card ∣ (pts H).card := by
  apply divides_card
  intro a ha x hx
  exact mem_pts.mpr (H.add_mem (mem_pts.mp hx) (h ha))

theorem pts_mono (h : L ≤ H) : pts L ⊆ pts H := fun _ hx => mem_pts.mpr (h (mem_pts.mp hx))

theorem pts_proper (h : L < H) : (pts L).card < (pts H).card := by
  apply card_lt_card
  exact ⟨pts_mono h.le,fun sub => h.not_ge fun _ hx => mem_pts.mp (sub (mem_pts.mpr hx))⟩

theorem count_jump {i j d : ℕ} (hi : d ∣ i) (hj : d ∣ j) (lt : i < j) :
    i+d ≤ j := by
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,rfl⟩ := hj
  have m : a+1 ≤ b := Nat.lt_of_mul_lt_mul_left lt
  simpa [Nat.mul_add] using Nat.mul_le_mul_left d m

omit [Fintype G] in
theorem sum_first (A : Finset G) (hb : B.Nonempty) : A.card ≤ (A+B).card := by
  obtain ⟨b,hb⟩ := hb
  rw [← card_add_singleton A b]
  exact card_le_card (Finset.add_subset_add_left (singleton_subset_iff.mpr hb))

omit [Fintype G] in
theorem sum_second (ha : A.Nonempty) (B : Finset G) : B.card ≤ (A+B).card := by
  rw [add_comm]
  exact sum_first B ha

theorem outside_partial (hp : ¬ H ≤ per (A+B)) :
    ∃ a ∈ A, ∃ b ∈ B, ¬orb H (a+b) ⊆ A+B := by
  by_contra! h
  apply hp
  intro u hu z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  exact h a ha b hb (mem_orb.mpr (by simpa using hu))

#print axioms TripleCover.Sumset.fill_count
#print axioms TripleCover.Sumset.quotient_size

end
end TripleCover.Sumset
