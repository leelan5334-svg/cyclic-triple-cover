import Composite.Witnesses

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section

variable {q : ℕ}

/-- The extra terms allowed in a set that still misses a target.
An index d congruent to 2 modulo 3 contributes q/d. -/
def candidates (q : ℕ) : Finset ℕ :=
  insert 2 ((range (q+4)).filter fun h =>
    (h=3 ∧ (3 ∣ q ∨ q=5)) ∨ ∃ d, q=d*h ∧ d%3=2)

theorem has_two (q : ℕ) : 2 ∈ candidates q := mem_insert_self _ _

def bonus (q : ℕ) := (candidates q).max' ⟨2,has_two q⟩

theorem bonus_le {k : ℕ} (h : k ∈ candidates q) : k ≤ bonus q :=
  le_max' _ _ h

theorem bonus_two (q : ℕ) : 2 ≤ bonus q := bonus_le (has_two q)

theorem bonus_three (h : 3 ∣ q ∨ q=5) : 3 ≤ bonus q :=
  bonus_le (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl ⟨rfl,h⟩⟩))

theorem bonus_index (q : ℕ) : IndexBound q (bonus q) := by
  intro d k e hd
  have le : k ≤ q := by
    rw [e]
    exact Nat.le_mul_of_pos_left k (by omega)
  exact bonus_le (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_range.mpr (by omega),Or.inr ⟨d,e,hd⟩⟩))

theorem bonus_clear (odd : Odd q) : Clear (ZMod q) ∨ 3 ≤ bonus q := by
  by_cases h₃ : 3 ∣ q
  · exact .inr (bonus_three (.inl h₃))
  by_cases h₅ : 5 ∣ q
  · right
    by_cases e : q=5
    · exact bonus_three (.inr e)
    obtain ⟨d,hd⟩ := h₅
    have le := bonus_index q 5 d hd (by decide)
    obtain ⟨x,hx⟩ := odd
    omega
  exact .inl (clear_of odd h₃ h₅)

theorem bonus_fails (q : ℕ) [NeZero q] : Fails q (bonus q) := by
  have h : bonus q ∈ candidates q := max'_mem _ _
  rcases mem_insert.mp h with eq|h
  · rw [eq]
    exact fails_interval _
  rcases (mem_filter.mp h).2 with ⟨eq,h₃|h₅⟩ | ⟨d,hd,res⟩
  · rw [eq]
    exact fails_three h₃
  · rw [eq]
    subst q
    exact fails_fifteen
  · exact fails_index hd res

/-- Exact for every odd multiple of three, including the exceptional modulus 15. -/
theorem odd_threshold (q : ℕ) (odd : Odd q) : Threshold (3*q) (q+bonus q+1) := by
  have : NeZero q := ⟨by obtain ⟨i,hi⟩ := odd; omega⟩
  obtain ⟨A,ha,miss⟩ := bonus_fails q
  exact ⟨fun _ h => odd_upper odd (bonus_two q) (bonus_clear odd) (bonus_index q) h,
    A,congrArg (· + 1) ha,miss⟩

#print axioms TripleCover.Composite.bonus_fails
#print axioms TripleCover.Composite.odd_threshold

end
end TripleCover.Composite
