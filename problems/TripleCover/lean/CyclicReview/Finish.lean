import CyclicReview.Small

/-! All positive orders and the compact divisor formula. -/
namespace CyclicReview
open TripleCover

theorem uniform_answer (n : ℕ) (hn : 1 ≤ n) : Threshold n (predicted n) := by
  rcases lt_or_ge n 11 with small|big
  · exact small_values hn (by omega)
  · exact value_matches big

theorem all_orders : Claim := by
  intro n hz
  rw [exact_iff]
  exact uniform_answer n (NeZero.pos n)

#print axioms CyclicReview.uniform_answer
#print axioms CyclicReview.all_orders
end CyclicReview
