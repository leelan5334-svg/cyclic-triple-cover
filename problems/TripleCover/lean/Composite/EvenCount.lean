import Composite.OddAnswer

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section

/-! The elementary counting argument for the known even-order branch. -/
variable {m n k : ℕ}

theorem same_multiple [NeZero n] (S : Finset (ZMod n)) (hk : 0 < k)
    (same : ∀ a ∈ S, ∀ b ∈ S, k • a=k • b) : S.card ≤ k := by
  let f := fun a : ZMod n => k*a.val/n
  have inj : Set.InjOn f (S : Set (ZMod n)) := by
    intro a ha b hb eq
    have e : ((k*a.val:ℕ) : ZMod n)=((k*b.val:ℕ) : ZMod n) := by
      simpa [nsmul_eq_mul] using same a ha b hb
    rw [ZMod.natCast_eq_natCast_iff'] at e
    have h := Nat.mod_add_div (k*a.val) n
    unfold f at eq
    rw [e,eq,Nat.mod_add_div] at h
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hk h.symm)
  have sub : S.image f ⊆ range k := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hk))
  have := card_le_card sub
  rwa [card_range,card_image_of_injOn inj] at this

section Abstract
variable {G : Type*} [AddCommGroup G] {U E O C : Finset G} {t : G}

omit [AddCommGroup G] in
theorem small_preimage (S : Finset G) (ne : S.Nonempty) (f : G → G) :
    ∃ a ∈ S, (S.filter fun x => f x=a).card ≤ 1 := by
  by_cases sub : S ⊆ S.image f
  · have inj := card_image_iff.mp (le_antisymm card_image_le (card_le_card sub))
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,card_le_one.mpr ?_⟩
    intro x hx y hy
    obtain ⟨xx,xe⟩ := mem_filter.mp hx
    obtain ⟨yy,ye⟩ := mem_filter.mp hy
    exact inj xx yy (xe.trans ye.symm)
  · obtain ⟨a,ha,bad⟩ := not_subset.mp sub
    have emp : (S.filter fun x => f x=a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      exact bad (mem_image.mpr ⟨x,mem_filter.mp hx⟩)
    exact ⟨a,ha,by simp [emp]⟩

theorem almost_full (sub : E ⊆ U) (room : 6 ≤ U.card) (big : U.card ≤ E.card+1)
    (closed : ∀ a ∈ E, ∀ b ∈ E, t-a-b ∈ U) : DistinctTrio E E E t := by
  obtain ⟨a,ha,small⟩ := small_preimage E (card_pos.mp (by omega)) (fun x => t-x-x)
  let P := choices E E (t-a)
  have count : 4 ≤ P.card := by
    have := choice_count sub (closed a ha)
    unfold P
    omega
  have one : P.card-1 ≤ (P.erase a).card := pred_card_le_card_erase
  have two : (P.erase a).card-1 ≤ ((P.erase a).erase (t-a-a)).card := pred_card_le_card_erase
  obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show (E.filter fun x => t-x-x=a).card < ((P.erase a).erase (t-a-a)).card by omega)
  obtain ⟨hx₁,hx₂⟩ := mem_erase.mp hx
  obtain ⟨hx₃,hx₄⟩ := mem_erase.mp hx₂
  obtain ⟨hX,hY⟩ := mem_choices.mp hx₄
  refine ⟨x,hX,t-a-x,hY,a,ha,⟨?_,hx₃,?_⟩,by abel⟩
  · intro he
    apply ne
    refine mem_filter.mpr ⟨hX,?_⟩
    have e : x+x=t-a := by nth_rw 2 [he]; abel
    rw [← sub_add_eq_sub_sub, e]
    abel
  · intro he
    exact hx₁ (by rw [sub_eq_iff_eq_add.mp he]; abel)

variable [DecidableEq G]

def reflected_set (O : Finset G) (t a : G) := (O.erase a).image (fun b => t-a-b)

theorem reflection_card (ha : a ∈ O) (t : G) :
    (reflected_set O t a).card=O.card-1 := by
  rw [reflected_set,card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h),card_erase_of_mem ha]

theorem reflection_sum {a : G} (ha : a ∈ O) (many : 2 ≤ O.card) (t : G) :
    (∑ x ∈ reflected_set O t a, x) + (∑ x ∈ O, x) + (O.card-2) • a = (O.card-1) • t := by
  have e := sum_erase_add _ (fun x : G => x) ha
  rw [reflected_set,sum_image (fun _ _ _ _ h => sub_right_inj.mp h),sum_sub_distrib,
      sum_const,card_erase_of_mem ha,smul_sub,← e]
  rw [show O.card-1=O.card-2+1 by omega,add_smul,add_smul,one_smul,one_smul]
  abel

theorem reflection_eq {a b : G} (ha : a ∈ O) (hb : b ∈ O) (many : 2 ≤ O.card)
    (e : reflected_set O t a=reflected_set O t b) : (O.card-2) • a=(O.card-2) • b := by
  have u := reflection_sum ha many t
  have v := reflection_sum hb many t
  rw [e] at u
  exact add_left_cancel (u.trans v.symm)

end Abstract

#print axioms TripleCover.Composite.same_multiple
#print axioms TripleCover.Composite.almost_full

end
end TripleCover.Composite
