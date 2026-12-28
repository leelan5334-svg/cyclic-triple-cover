import CyclicReview.Arithmetic

namespace CyclicReview
open Finset TripleCover TripleCover.Full
open scoped Classical
noncomputable section

open Composite
variable {m n : ℕ}

theorem excess_one (m : ℕ) [NeZero m] :
    ∀ A : Finset (ZMod (2*m)), m+2 ≤ A.card → Covers A := by
  intro A h t
  let f := parity m
  let E := cell f univ (f t)
  have size : E.card=m := parity_size _
  obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card (show E.card < A.card by omega)
  have bound := choice_count (t:=t-a) (X:=A) (Y:=A) (subset_univ _) (fun _ _ => mem_univ _)
  rw [card_univ,ZMod.card] at bound
  let T := choices A A (t-a)
  have big : 4 ≤ T.card := by unfold T; omega
  have one : T.card-1 ≤ (T.erase a).card := pred_card_le_card_erase
  have two : (T.erase a).card-1 ≤ ((T.erase a).erase (t-a-a)).card := pred_card_le_card_erase
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((T.erase a).erase (t-a-a)).card by omega)
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
  obtain ⟨h₃,h₄⟩ := mem_erase.mp h₂
  obtain ⟨xx,yy⟩ := mem_choices.mp h₄
  refine ⟨x,xx,t-a-x,yy,a,ha,?_,h₃,?_,by abel⟩
  · intro eq
    have e : x+x+a=t := by nth_rw 2 [eq]; abel
    apply out
    refine mem_cell.mpr ⟨mem_univ _,?_⟩
    rw [← e,map_add,map_add,show f x+f x=0 from (by decide : ∀ y : ZMod 2, y+y=0) _,zero_add]
  · intro eq
    exact h₁ (by rw [sub_eq_iff_eq_add.mp eq]; abel)

theorem all_missing [NeZero n] (h : threeSums (univ : Finset (ZMod n)) ≠ univ) :
    Threshold n (n+1) := by
  refine ⟨?_,univ,by rw [card_univ,ZMod.card],fun e => h ((covers_iff _).mpr e)⟩
  intro S hi
  have := card_le_univ S
  rw [ZMod.card] at this
  omega

theorem not_ten : Threshold 10 7 := by
  let A : Finset (ZMod 10) := {1,2,4,6,8,9}
  have e : 0 ∉ threeSums A := by decide
  exact ⟨excess_one 5,A,by decide,fun h => e (sums_iff.mpr (h 0))⟩

theorem four_case : Threshold 4 4 := by
  let A : Finset (ZMod 4) := {0,1,2}
  have e : 2 ∉ threeSums A := by decide
  exact ⟨excess_one 2,A,by decide,fun h => e (sums_iff.mpr (h 2))⟩

theorem nine_case : Threshold 9 7 := by
  have three : bonus 3=3 := by
    refine le_antisymm ?_ (bonus_three (.inl (dvd_refl _)))
    have e : bonus 3 ∈ candidates 3 := max'_mem _ _
    rcases mem_insert.mp e with e|e
    · omega
    rcases (mem_filter.mp e).2 with ⟨e,_⟩|⟨d,de,r⟩
    · omega
    have := Nat.le_mul_of_pos_left (bonus 3) (show 0<d by omega)
    omega
  have h := odd_threshold 3 (by decide)
  rw [three] at h
  exact h

theorem small_values (lo : 1 ≤ n) (hi : n ≤ 10) : Threshold n (predicted n) := by
  interval_cases n
  · rw [show predicted 1=2 by decide]
    exact all_missing (n:=1) (by decide)
  · rw [show predicted 2=3 by decide]
    exact all_missing (n:=2) (by decide)
  · rw [show predicted 3=4 by decide]
    exact all_missing (n:=3) (by decide)
  · rw [show predicted 4=4 by decide]
    exact four_case
  · rw [show predicted 5=(5+7)/3+1 by decide]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact interval_exact (by decide) (fun _ h => three_prime (by decide) (by omega))
  · rw [show predicted 6=5 by decide]
    exact ⟨excess_one 3,interval_lower (n:=6) (by decide)⟩
  · rw [show predicted 7=(7+7)/3+1 by decide]
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact interval_exact (by decide) (fun _ h => three_prime (by decide) (by omega))
  · rw [show predicted 8=6 by decide]
    exact ⟨excess_one 4,interval_lower (n:=8) (by decide)⟩
  · rw [show predicted 9=7 by decide]
    exact nine_case
  · rw [show predicted 10=7 by decide]
    exact not_ten

#print axioms CyclicReview.excess_one
#print axioms CyclicReview.small_values

end
end CyclicReview
