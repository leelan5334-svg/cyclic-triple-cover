import AllCritical.CleanResult

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Composite
variable {p q n h : ℕ}

theorem no_two_multiple (none : NoTwo (3*q)) :
    secondValue (3*q)=q+bonus q+1 := by
  have nd := none.down (dvd_mul_left q 3)
  have mem : bonus q ∈ candidates q := max'_mem _ _
  have base := bonus_two q
  have not5 : q ≠ 5 := fun e => nd 5 ⟨by decide,by rw [e],by decide⟩
  have alt : bonus q=2 ∨ (bonus q=3 ∧ 3 ∣ q) := by
    rcases mem_insert.mp mem with eq|hm
    · exact Or.inl eq
    rcases (mem_filter.mp hm).2 with ⟨e,h₃|e'⟩|⟨d,eq,r⟩
    · exact .inr ⟨e,h₃⟩
    · contradiction
    · exact (nd.not_res ⟨_,eq⟩ r).elim
  have upto : 3 ∣ q → 3 ≤ bonus q := fun dv => bonus_three (.inl dv)
  unfold secondValue
  split_ifs <;> omega

theorem quotient_extra (l : LeastTwo q p) (eq : q=p*h) (large : 3 ≤ h) :
    bonus q=h := by
  refine le_antisymm ?_ (bonus_index q p h eq l.1.2.2)
  have mem : bonus q ∈ candidates q := max'_mem _ _
  rcases mem_insert.mp mem with e|hm
  · omega
  rcases (mem_filter.mp hm).2 with ⟨e,_⟩|⟨d,de,r⟩
  · omega
  · exact l.quotient_bound eq _ _ de r

theorem single_extra (l : LeastTwo q q) (other : q≠5) : bonus q=2 := by
  refine le_antisymm ?_ (bonus_two q)
  have mem : bonus q ∈ candidates q := max'_mem _ _
  rcases mem_insert.mp mem with e|hm
  · exact e.le
  rcases (mem_filter.mp hm).2 with ⟨_,hi⟩|⟨d,de,r⟩
  · have := l.1.2.2
    omega
  · exact (l.quotient_bound (mul_one q).symm _ _ de r).trans (by decide)

theorem first_multiple (big : 4 ≤ q) (odd : Odd q) (l : LeastTwo (3*q) p) :
    firstValue (3*q) p = q+bonus q+1 := by
  have pr := l.1.1
  have res := l.1.2.2
  have nd : ¬p ∣ 3 := by
    intro dv
    rcases (Nat.dvd_prime Nat.prime_three).mp dv with e|e <;> omega
  have dv := (pr.dvd_mul.mp l.1.2.1).resolve_left nd
  have small := l.down (dvd_mul_left q 3) dv
  obtain ⟨h,eq⟩ := dv
  have d : 3*q/p=3*h := by
    rw [eq,show 3*(p*h)=3*h*p by ring,Nat.mul_div_cancel _ pr.pos]
  have count : (3*q/p)*((p+1)/3)=q+h := by
    rw [d]
    have u := congrArg (· * h) (show 3*((p+1)/3)=p+1 by omega)
    nlinarith only [u,eq]
  rw [firstValue,count]
  by_cases one : h=1
  · rw [one,mul_one] at eq
    subst p
    by_cases f : q=5
    · subst q
      have b := bonus_three (q:=5) (Or.inr rfl)
      have e : bonus 5 ≤ 3 := by
        have mem : bonus 5 ∈ candidates 5 := max'_mem _ _
        rcases mem_insert.mp mem with a|h'
        · omega
        rcases (mem_filter.mp h').2 with ⟨a,_⟩|⟨d,de,r⟩
        · omega
        · have := small.quotient_bound (mul_one 5).symm _ _ de r
          omega
      split_ifs <;> omega
    · rw [single_extra small f]
      split_ifs <;> omega
  have h3 : 3 ≤ h := by
    obtain ⟨r,hr⟩ := odd
    by_contra! lt
    rcases (show h=0 ∨ h=2 by omega) with h₀|h₂
    · simp [h₀] at eq
      omega
    · rw [h₂] at eq
      omega
  have p2 := pr.two_le
  have lt : p<q := by nlinarith
  have sz : 5<q := by nlinarith
  rw [quotient_extra small eq h3]
  split_ifs <;> omega

theorem even_case (big : 11 ≤ n) (even : 2 ∣ n) :
    LeastTwo n 2 ∧ Threshold n (firstValue n 2) := by
  have least : LeastTwo n 2 := ⟨⟨Nat.prime_two,even,rfl⟩,fun _ hp => hp.1.two_le⟩
  have e : firstValue n 2=n/2+1 := by
    rw [firstValue,show (2+1)/3=1 by decide,mul_one]
    split_ifs <;> omega
  rw [e]
  exact ⟨least,threshold_two big even⟩

/-- The equality asked for in Bajnok, Conjecture 17. -/
theorem solved : Statement17 := by
  intro n big
  by_cases even : 2 ∣ n
  · exact .inr ⟨2,even_case big even⟩
  have odd : Odd n := Nat.not_even_iff_odd.mp (fun he => even he.two_dvd)
  by_cases three : 3 ∣ n
  · obtain ⟨q,rfl⟩ := three
    have q₄ : 4 ≤ q := by omega
    have oq : Odd q :=
      Nat.coprime_two_left.mp (odd.coprime_two_left.of_dvd_right (dvd_mul_left q 3))
    rcases factor_cases (3*q) with none|⟨p,l⟩
    · exact .inl ⟨none,by rw [no_two_multiple none]; exact divisible_three q q₄⟩
    · exact .inr ⟨p,l,by rw [first_multiple q₄ oq l]; exact divisible_three q q₄⟩
  · have h : Clean n := ⟨by omega,odd,three⟩
    rcases factor_cases n with none|⟨p,l⟩
    · exact .inl ⟨none,exact_no_two h none⟩
    · exact .inr ⟨p,l,exact_with_two h l⟩

#print axioms TripleCover.Full.no_two_multiple
#print axioms TripleCover.Full.first_multiple
#print axioms TripleCover.Full.even_case
#print axioms TripleCover.Full.solved

end
end TripleCover.Full
