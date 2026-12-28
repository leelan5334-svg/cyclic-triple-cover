import TripleCover.Fibers

/-! Pigeonhole in one fiber. With four choices we can avoid all three collisions. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] {X Y U : Finset G} {t : G}

def Different (x y z : G) := x ≠ y ∧ x ≠ z ∧ y ≠ z

def DistinctTrio (X Y W : Finset G) (t : G) :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ w ∈ W, Different x y w ∧ x+y+w=t

def choices (X Y : Finset G) (t : G) := X ∩ Y.image (t - ·)

@[simp] theorem mem_choices {x : G} :
    x ∈ choices X Y t ↔ x ∈ X ∧ t-x ∈ Y := by
  rw [choices,mem_inter,mem_image]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨t-x,h,sub_sub_cancel _ _⟩⟩
  rintro ⟨y,h,rfl⟩
  rwa [sub_sub_cancel]

theorem choice_count (sub : X ⊆ U) (fits : ∀ y ∈ Y, t-y ∈ U) :
    X.card+Y.card ≤ U.card+(choices X Y t).card := by
  have s : X ∪ Y.image (t - ·) ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact sub h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact fits y hy
  have h := card_union_add_card_inter X (Y.image (t - ·))
  rw [card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)] at h
  rw [← h]
  exact Nat.add_le_add_right (card_le_card s) _

theorem pair_exists (sub : X ⊆ U) (fits : ∀ y ∈ Y, t-y ∈ U)
    (big : U.card < X.card+Y.card) : ∃ x ∈ X, ∃ y ∈ Y, x+y=t := by
  have := choice_count sub fits
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (choices X Y t).card by omega)
  obtain ⟨a,b⟩ := mem_choices.mp hx
  exact ⟨x,a,t-x,b,by abel⟩

theorem avoid_double (inj : ∀ {x y : G}, x+x=y+y → x=y) (many : 1 < X.card) (z : G) :
    ∃ x ∈ X, x+x ≠ z := by
  by_contra! h
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  exact ne (inj ((h a ha).trans (h b hb).symm))

theorem avoid_three (inj : ∀ {x y : G}, x+x=y+y → x=y) (a : G)
    (sub : X ⊆ U) (fits : ∀ y ∈ Y, t-a-y ∈ U)
    (big : U.card+4 ≤ X.card+Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, Different x y a ∧ x+y+a=t := by
  let P := choices X Y (t-a)
  have count : 4 ≤ P.card := by
    have := choice_count sub fits
    unfold P
    omega
  have one : P.card-1 ≤ (P.erase a).card := pred_card_le_card_erase
  have two : (P.erase a).card-1 ≤ ((P.erase a).erase (t-a-a)).card := pred_card_le_card_erase
  obtain ⟨x,hx,ne⟩ := avoid_double inj
    (show 1 < ((P.erase a).erase (t-a-a)).card by omega) (t-a)
  obtain ⟨hx₁,hx₂⟩ := mem_erase.mp hx
  obtain ⟨hx₃,hx₄⟩ := mem_erase.mp hx₂
  obtain ⟨hX,hY⟩ := mem_choices.mp hx₄
  refine ⟨x,hX,t-a-x,hY,⟨?_,hx₃,?_⟩,by abel⟩
  · intro he
    exact ne (by nth_rw 2 [he]; abel)
  · intro he
    exact hx₁ (by rw [sub_eq_iff_eq_add.mp he]; abel)

#print axioms TripleCover.pair_exists
#print axioms TripleCover.avoid_three
end
end TripleCover
