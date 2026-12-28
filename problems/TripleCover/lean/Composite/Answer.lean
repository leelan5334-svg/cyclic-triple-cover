import Composite.Even

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section

theorem even_bonus (d : ℕ) (hd : 2 ≤ d) : bonus (2*d)=d := by
  refine le_antisymm ?_ (bonus_index (2*d) 2 d rfl (by decide))
  have mem : bonus (2*d) ∈ candidates (2*d) := max'_mem _ _
  rcases mem_insert.mp mem with h|h
  · omega
  rcases (mem_filter.mp h).2 with ⟨eq,or⟩ | ⟨b,mul,res⟩
  · omega
  · have le := Nat.mul_le_mul_right (bonus (2*d)) (show 2 ≤ b by omega)
    omega

/-- All multiples of three from the range of Bajnok's Conjecture 17. -/
theorem divisible_three (q : ℕ) (hq : 4 ≤ q) : Threshold (3*q) (q+bonus q+1) := by
  rcases Nat.even_or_odd q with even|odd
  · obtain ⟨d,hd⟩ := even
    rw [← two_mul] at hd
    subst q
    rw [even_bonus d (by omega),show 3*(2*d)=2*(3*d) by omega,
      show 2*d+d+1=3*d+1 by omega]
    exact even_threshold _ (by omega)
  · exact odd_threshold _ odd

theorem threshold_three {n : ℕ} (hn : 11 ≤ n) (h : 3 ∣ n) :
    Threshold n (n/3+bonus (n/3)+1) := by
  obtain ⟨q,hq⟩ := h
  subst n
  rw [show 3*q/3=q by omega]
  exact divisible_three _ (by omega)

theorem threshold_two {n : ℕ} (hn : 11 ≤ n) (h : 2 ∣ n) :
    Threshold n (n/2+1) := by
  obtain ⟨m,rfl⟩ := h
  rw [show 2*m/2=m by omega]
  exact even_threshold _ (by omega)

#print axioms TripleCover.Composite.divisible_three
#print axioms TripleCover.Composite.threshold_three
#print axioms TripleCover.Composite.threshold_two

end
end TripleCover.Composite
