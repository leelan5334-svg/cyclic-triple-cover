import TripleCover.Projections

/-! Size and uncovered positions of fibers of a quotient map. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]
variable {f : G →+ K} {S : Finset G} {b : K}

def cell (f : G →+ K) (S : Finset G) (b : K) := S.filter fun a => f a=b

@[simp] theorem mem_cell {a : G} : a ∈ cell f S b ↔ a ∈ S ∧ f a=b := mem_filter

theorem seen : b ∈ S.image f ↔ (cell f S b).Nonempty := by
  simp [Finset.Nonempty,mem_image]

variable [Fintype G]
theorem equal_cells (sur : Function.Surjective f) (a b : K) :
    (cell f univ a).card = (cell f univ b).card := by
  obtain ⟨d,hd⟩ := sur (b-a)
  refine card_bij' (fun i _ => i+d) (fun i _ => i-d) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_cell] at hi ⊢
    exact ⟨mem_univ _,by rw [map_add,hi.2,hd]; abel⟩
  · intro i hi
    rw [mem_cell] at hi ⊢
    exact ⟨mem_univ _,by rw [map_sub,hi.2,hd]; abel⟩
  · exact fun i _ => add_sub_cancel_right i d
  · exact fun i _ => sub_add_cancel i d

variable [Fintype K] {h : ℕ}

omit [Fintype G] in
theorem total_cells (f : G →+ K) (S : Finset G) :
    S.card = ∑ w, (cell f S w).card :=
  card_eq_sum_card_fiberwise fun _ _ => mem_univ _

theorem uniform (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (b : K) : (cell f univ b).card=h := by
  have eq : (univ : Finset G).card = ∑ a, (cell f univ a).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [card_univ,size,sum_congr rfl (fun a _ => equal_cells sur a b),sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_id] at eq
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq).symm

theorem cell_bound (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (S : Finset G) (b : K) : (cell f S b).card ≤ h := by
  rw [← uniform sur size b]
  exact card_le_card fun _ ha => mem_cell.mpr ⟨mem_univ _,(mem_cell.mp ha).2⟩

def loss (f : G →+ K) (h : ℕ) (S : Finset G) := (S.image f).card*h-S.card

theorem count_loss (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (S : Finset G) :
    S.card + (∑ b ∈ S.image f, (h-(cell f S b).card)) = (S.image f).card*h := by
  have eq : S.card = ∑ b ∈ S.image f, (cell f S b).card := card_eq_sum_card_image f S
  rw [eq,← sum_add_distrib]
  calc
    _ = ∑ _b ∈ S.image f, h :=
      sum_congr rfl fun b _ => Nat.add_sub_of_le (cell_bound sur size S b)
    _ = _ := by simp

theorem loss_id (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (S : Finset G) : S.card + loss f h S = (S.image f).card*h := by
  unfold loss
  have := count_loss sur size S
  omega

theorem enough (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (hb : b ∈ S.image f) : h ≤ (cell f S b).card + loss f h S := by
  have small : h-(cell f S b).card ≤ ∑ a ∈ S.image f, (h-(cell f S a).card) :=
    single_le_sum (f:=fun a => h-(cell f S a).card) (fun _ _ => Nat.zero_le _) hb
  have := count_loss sur size S
  have := loss_id sur size S
  omega

theorem down_size (q : ℕ) [NeZero q] :
    Fintype.card (ZMod (3*q)) = Fintype.card (ZMod q) * 3 := by
  rw [ZMod.card,ZMod.card,Nat.mul_comm]

theorem down_sur (q : ℕ) : Function.Surjective (down q) := onto _

theorem all_three {q : ℕ} [NeZero q] (w : ZMod q) :
    (cell (down q) univ w).card=3 := uniform (down_sur q) (down_size q) w

#print axioms TripleCover.uniform
#print axioms TripleCover.count_loss
#print axioms TripleCover.enough
end
end TripleCover
