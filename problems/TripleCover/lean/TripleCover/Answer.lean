import TripleCover.Upper
import TripleCover.Example

/-! The exact threshold, stated using the unchanged problem file. -/
namespace TripleCover

theorem power_lower (r : ℕ) (hr : 2 ≤ r) :
    ∃ A : Finset (ZMod (3^r)), A.card+1=3^(r-1)+4 ∧ ¬Covers A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2+k=k+1+1 by omega,Nat.add_sub_cancel,pow_succ' _ (k+1)]
  exact lower_example (pow_succ' 3 k)

theorem exact_power (r : ℕ) (hr : 2 ≤ r) : Threshold (3^r) (3^(r-1)+4) :=
  ⟨power_upper r (by omega),power_lower r hr⟩

theorem solved : PowerTarget :=
  fun r hr => exact_power r (by omega)

#print axioms TripleCover.power_lower
#print axioms TripleCover.exact_power
#print axioms TripleCover.solved
end TripleCover
