import AllCritical.Factors
import AllCritical.ResidueTwo

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q n : ℕ}

def Families (n : ℕ) :=
  (NoTwo n → Upper n ((n+7)/3)) ∧
  (∀ p q, LeastTwo n p → 1 < q → n=q*p → Upper n ((p/3+1)*q))

theorem step_one (clean : Clean (q*p)) (none : NoTwo (q*p)) (prime : p.Prime) (big : 1 < q)
    (ih : ∀ a, a < q*p → Clean a → Families a) : Upper (q*p) ((q*p+7)/3) := by
  have hp := clean.down (dvd_mul_left p q) prime.one_lt
  have hq := clean.down (dvd_mul_right q p) big
  have f₁ (d) (dv : d ∣ q) := hq.res_one dv ((none.down (dvd_mul_right q p)).not_res dv)
  have rp := clean.res_one (dvd_mul_left p q) (none.not_res (dvd_mul_left p q))
  have rq := f₁ q (dvd_refl _)
  have p7 := hp.seven rp
  have q7 := hq.seven rq
  have ltq : q < q*p := by nlinarith [Nat.mul_le_mul_left q p7]
  have smaller : Upper q (q/3+2) := by
    rw [show q/3+2=(q+7)/3 by omega]
    exact (ih q ltq hq).1 (none.down (dvd_mul_right q p))
  have step (h m : ℕ) (sz : q=m*h) (h2 : 2 ≤ h) (m2 : 1 < m) : Upper (h*p) ((h*p+7)/3) := by
    have dv : h*p ∣ q*p := Nat.mul_dvd_mul_right (show h ∣ q from ⟨m,by rw [mul_comm,← sz]⟩) p
    have lt : h < q := by rw [sz]; nlinarith
    exact (ih _ (Nat.mul_lt_mul_of_pos_right lt prime.pos) (clean.down dv (by nlinarith))).1 (none.down dv)
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero q := ⟨by omega⟩
  intro A size z
  by_contra miss
  obtain ⟨t,P,eq,des⟩ := real_profile (p:=p) (q:=q) (by omega) rfl miss
  have lim := mass_one P (k:=p/3) (l:=q/3) (by omega) (by omega) (by omega)
    (by omega) hq.odd f₁ des smaller step
  omega

theorem step_two (clean : Clean (q*p)) (least : LeastTwo (q*p) p) (big : 1 < q)
    (ih : ∀ a, a < q*p → Clean a → Families a) : Upper (q*p) ((p/3+1)*q) := by
  have prime := least.1.1
  have hp := clean.down (dvd_mul_left p q) prime.one_lt
  have hq := clean.down (dvd_mul_right q p) big
  have p5 := hp.at_least
  have q5 := hq.at_least
  have rp := least.1.2.2
  have step (h m : ℕ) (sz : q=m*h) (h2 : 2 ≤ h) (m2 : 1 < m) : Upper (h*p) ((p/3+1)*h) := by
    have dv : h*p ∣ q*p := Nat.mul_dvd_mul_right (show h ∣ q from ⟨m,by rw [mul_comm,← sz]⟩) p
    have lt : h < q := by rw [sz]; nlinarith
    exact (ih _ (Nat.mul_lt_mul_of_pos_right lt prime.pos) (clean.down dv (by nlinarith))).2 p h
      (least.down dv (dvd_mul_left _ _)) h2 rfl
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero q := ⟨by omega⟩
  intro A size z
  by_contra miss
  obtain ⟨t,P,eq,des⟩ := real_profile (p:=p) (q:=q) (by omega) rfl miss
  have pc : p=3*(p/3)+2 := by omega
  have pk : 1 ≤ p/3 := by omega
  have lower (d : ℕ) (dv : d ∣ q) (dr : d%3=2) :=
    least.minimal (dv.trans (dvd_mul_right q p)) dr
  rcases factor_cases q with none|⟨r,hr⟩
  · have dl (m) (hm : m ∣ q) (pos : 1 < m) :=
      (hq.down hm pos).seven (hq.res_one hm (none.not_res hm))
    have := mass_two_zero P pc pk (dl q (dvd_refl _) big) hq.odd hq.free none.zero_index dl
    omega
  · obtain ⟨D,pd⟩ := hr.1.2.1
    have := mass_two_pos P pc pk q5 hq.odd hq.free (hr.quotient_bound pd)
      ⟨r,lower r hr.1.2.1 hr.1.2.2,hr.1.1,pd,hr.1.2.2⟩ (good_small_divisor hq lower) des step
    omega

theorem coprime_families (n : ℕ) (clean : Clean n) : Families n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro none
      by_cases prime : n.Prime
      · have : Fact n.Prime := ⟨prime⟩
        intro A size t
        exact three_prime clean.at_least (by omega) t
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd clean.big.ne'
      obtain ⟨q,hq⟩ := dv
      rw [mul_comm] at hq
      have qbig : 1 < q := by
        by_contra! small
        rcases (show q=0 ∨ q=1 by omega) with h|h
        · have := clean.big
          simp [h] at hq
          omega
        · simp [h] at hq
          exact prime (hq.symm ▸ hp)
      subst n
      exact step_one clean none hp qbig ih
    · intro p q least qbig eq
      subst n
      exact step_two clean least qbig ih

#print axioms TripleCover.Full.step_one
#print axioms TripleCover.Full.step_two
#print axioms TripleCover.Full.coprime_families

end
end TripleCover.Full
