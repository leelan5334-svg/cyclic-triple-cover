import CyclicReview.View

namespace CyclicReview
open Finset TripleCover TripleCover.Full
open scoped Classical
noncomputable section

variable {n p : ℕ}

theorem gain_zero (none : NoTwo n) : gain n=0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d _
  split_ifs with h
  · exact (none.not_res h.1 h.2).elim
  · exact le_rfl

theorem gain_eq (big : 11 ≤ n) (least : LeastTwo n p) : gain n=n/p := by
  have prime := least.1.1
  have dv := least.1.2.1
  have res := least.1.2.2
  have le := Nat.le_of_dvd (show 0<n by omega) dv
  apply le_antisymm
  · apply Finset.sup_le
    intro d _
    split_ifs with h
    · exact Nat.div_le_div_left (least.minimal h.1 h.2) prime.pos
    · exact Nat.zero_le _
  · have h : p ∈ range (n+1) := mem_range.mpr (by omega)
    have b := Finset.le_sup (f:=fun d => if d ∣ n ∧ d%3=2 then n/d else 0) h
    rwa [ite_eq_left (And.intro dv res)] at b

theorem no_case (big : 11 ≤ n) (none : NoTwo n) : predicted n = secondValue n := by
  have res := none.not_res (dvd_refl _)
  have not15 : n ≠ 15 := by intro e; subst n; exact none 5 ⟨by decide,by decide,rfl⟩
  rw [predicted,gain_zero none,secondValue]
  split_ifs <;> omega

theorem literal_case (big : 11 ≤ n) (least : LeastTwo n p) : predicted n=firstValue n p := by
  have prime := least.1.1
  have pos := prime.two_le
  have res := least.1.2.2
  have dv := least.1.2.1
  have gain' := gain_eq big least
  by_cases e : n=15
  · subst n
    have upper := least.minimal (by decide : 5 ∣ 15) (by decide)
    have not2 : p ≠ 2 := by intro e; subst p; omega
    have : p=5 := by omega
    subst p
    rw [predicted,gain',firstValue]
    decide
  obtain ⟨h,mul⟩ := dv
  have div : n/p=h := by rw [mul,Nat.mul_div_cancel_left _ prime.pos]
  have count : n+h=3*(h*((p+1)/3)) := by
    have x := congrArg (h * ·) (show p+1=3*((p+1)/3) by omega)
    nlinarith only [x,mul]
  have hp : 0<h := by
    by_contra! nh
    rw [show h=0 by omega,mul_zero] at mul
    omega
  have hle := Nat.le_of_dvd (show 0<n by omega) (show h ∣ n from ⟨p,by rwa [mul_comm]⟩)
  have specials : 9 ∣ n → 9 ∣ h := by
    intro nine
    have cp : Nat.Coprime 9 p :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ p)).pow_left 2
    rw [mul] at nine
    exact cp.dvd_of_dvd_mul_left nine
  have ep : n=p ↔ h=1 := by
    rw [mul]
    exact ⟨fun r => Nat.eq_of_mul_eq_mul_left prime.pos (by simpa using r),
      fun r => by rw [r,mul_one]⟩
  have e3 : n=3*p ↔ h=3 := by
    rw [mul,mul_comm 3 p]
    exact ⟨Nat.eq_of_mul_eq_mul_left prime.pos,fun r => by rw [r]⟩
  have low : h=1 ∨ h=3 ∨ 5 ≤ h := by
    by_contra! bad
    have ev : 2 ∣ h := by omega
    have pn := least.minimal (ev.trans (show h ∣ n from ⟨p,by rwa [mul_comm]⟩)) (by decide)
    rw [show p=2 by omega] at mul
    omega
  rw [predicted,gain',div,firstValue,div]
  split_ifs <;> omega

theorem value_matches (big : 11 ≤ n) : Threshold n (predicted n) := by
  rcases TripleCover.Full.solved n big with ⟨none,h⟩|⟨p,least,h⟩
  · rwa [no_case big none]
  · rwa [literal_case big least]

#print axioms CyclicReview.gain_eq
#print axioms CyclicReview.literal_case
#print axioms CyclicReview.value_matches

end
end CyclicReview
