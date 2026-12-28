import AllCritical.Statement
import Composite.Critical

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {n p q d k : ℕ}

theorem prime_two_factor (res : n%3=2) : ∃ r, PrimeTwo n r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases prime : n.Prime
    · exact ⟨n,prime,dvd_refl _,res⟩
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ n by omega)).mp prime
    have alt : a%3=2 ∨ b%3=2 := by
      have me : (a%3)*(b%3)%3=2 := by rw [← Nat.mul_mod,e,res]
      by_contra! no
      rcases (show a%3=0 ∨ a%3=1 by omega) with x|x <;> rw [x] at me <;> simp at me
      omega
    rcases alt with r|r
    · obtain ⟨s,sp,sd,sr⟩ := ih a ha r
      exact ⟨s,sp,sd.trans ⟨b,e.symm⟩,sr⟩
    · obtain ⟨s,sp,sd,sr⟩ := ih b hb r
      exact ⟨s,sp,sd.trans ⟨a,by rw [mul_comm,e]⟩,sr⟩

theorem factor_cases (n : ℕ) : NoTwo n ∨ ∃ p, LeastTwo n p := by
  by_cases ex : ∃ p, PrimeTwo n p
  · exact .inr ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  · exact .inl fun p h => ex ⟨p,h⟩

theorem NoTwo.down (h : NoTwo n) (dv : q ∣ n) : NoTwo q :=
  fun p h' => h p ⟨h'.1,h'.2.1.trans dv,h'.2.2⟩

theorem LeastTwo.down (h : LeastTwo n p) (dv : q ∣ n) (pq : p ∣ q) : LeastTwo q p :=
  ⟨⟨h.1.1,pq,h.1.2.2⟩,fun r hr => h.2 r ⟨hr.1,hr.2.1.trans dv,hr.2.2⟩⟩

theorem LeastTwo.minimal (h : LeastTwo n p) (dv : d ∣ n) (res : d%3=2) : p ≤ d := by
  obtain ⟨r,prime,div,rr⟩ := prime_two_factor res
  exact (h.2 r ⟨prime,div.trans dv,rr⟩).trans (Nat.le_of_dvd (by omega) div)

theorem NoTwo.not_res (h : NoTwo n) (dv : d ∣ n) : d%3 ≠ 2 := by
  intro eq
  obtain ⟨r,prime,div,rr⟩ := prime_two_factor eq
  exact h _ ⟨prime,div.trans dv,rr⟩

theorem NoTwo.zero_index (h : NoTwo n) : IndexBound n 0 := by
  intro d v e r
  exact (h.not_res ⟨v,e⟩ r).elim

theorem LeastTwo.quotient_bound (h : LeastTwo n p) (eq : n=p*q) : IndexBound n q := by
  intro d v e r
  have small := h.minimal ⟨v,e⟩ r
  have le := Nat.mul_le_mul_right v small
  rw [← e,eq] at le
  exact Nat.le_of_mul_le_mul_left le h.1.1.pos

structure Clean (n : ℕ) : Prop where
  big : 1 < n
  odd : Odd n
  free : ¬3 ∣ n

theorem Clean.down (h : Clean n) (v : q ∣ n) (pos : 1 < q) : Clean q :=
  ⟨pos,Nat.coprime_two_left.mp (h.odd.coprime_two_left.of_dvd_right v),
    fun m => h.free (m.trans v)⟩

theorem Clean.at_least (h : Clean n) : 5 ≤ n := by
  have b := h.big
  obtain ⟨a,e⟩ := h.odd
  have c := h.free
  omega

theorem Clean.res_one (h : Clean n) (v : q ∣ n) (ne : q%3 ≠ 2) : q%3=1 := by
  have x : ¬3 ∣ q := fun z => h.free (z.trans v)
  omega

theorem Clean.seven (h : Clean n) (r : n%3=1) : 7 ≤ n := by
  have := h.at_least
  omega

theorem good_small_divisor (h : Clean q) (low : ∀ d, d ∣ q → d%3=2 → p ≤ d)
    (m : ℕ) (hm : m ∣ q) (pos : 1 < m) (lt : m < p) : m%3=1 ∧ 7 ≤ m := by
  have e := h.res_one hm (fun r => lt.not_ge (low _ hm r))
  exact ⟨e,(h.down hm pos).seven e⟩

#print axioms TripleCover.Full.prime_two_factor
#print axioms TripleCover.Full.factor_cases

end
end TripleCover.Full
