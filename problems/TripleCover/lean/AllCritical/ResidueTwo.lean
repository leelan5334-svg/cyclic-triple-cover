import AllCritical.ResidueTwoBase

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q k D : ℕ} [NeZero q] {t : ZMod q} (P : Profile p t)

theorem mass_two_zero (pc : p=3*k+2) (hk : 1 ≤ k) (ql : 7 ≤ q) (odd : Odd q)
    (free : ¬3 ∣ q) (ib : IndexBound q 0) (divs : ∀ m, m ∣ q → 1 < m → 7 ≤ m) :
    P.mass ≤ (k+1)*q := by
  by_contra! ex
  have ne := max_two P pc hk (by omega) odd free ex
  have deficit := deficit_two P (by omega) pc hk ib ex
  rw [mul_zero] at deficit
  have e₂ := middle_cap P (i:=k+2) free ib (by omega)
  have e₃ := P.sizes (show k+2 ≤ k+3 by omega)
  obtain ⟨H,σ,m,a,d,u,_⟩ := get_center P pc hk (Or.inr rfl) odd ne (by omega)
  obtain ⟨_,_,eq,bound⟩ := u.sizes
  have large := divs m ⟨_,u.size⟩ u.proper
  have cmp := (Nat.mul_le_mul_right (pts H).card large).trans_eq u.size.symm
  omega

theorem large_index {m h r : ℕ} (p_le : p ≤ r) (pr : r.Prime)
    (pd : q=r*D) (size : q=m*h) (lt : m<p) (pos : 1 < m) : m ≤ D := by
  have dv : r ∣ m*h := by rw [← size,pd]; exact dvd_mul_right _ _
  have right := (pr.dvd_mul.mp dv).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have rh := Nat.le_of_dvd (show 0 < h by
    by_contra! hi
    have := NeZero.ne q
    have : h=0 := by omega
    rw [this,mul_zero] at size
    contradiction) right
  have le := Nat.mul_le_mul_left m rh
  rw [← size,pd,Nat.mul_comm m r] at le
  exact Nat.le_of_mul_le_mul_left le pr.pos

theorem mass_two_pos (pc : p=3*k+2) (hk : 1 ≤ k) (ql : 5 ≤ q) (odd : Odd q)
    (free : ¬3 ∣ q) (ib : IndexBound q D)
    (real : ∃ r, p ≤ r ∧ r.Prime ∧ q=r*D ∧ r%3=2)
    (divs : ∀ m, m ∣ q → 1 < m → m < p → m%3=1 ∧ 7 ≤ m)
    (des : Descends P)
    (small : ∀ h m : ℕ, q=m*h → 2 ≤ h → 1 < m → Upper (h*p) ((k+1)*h)) :
    P.mass ≤ (k+1)*q := by
  by_contra! ex
  obtain ⟨r,le,prime,pd,res⟩ := real
  have dp := (Nat.mul_le_mul_right D le).trans_eq pd.symm
  have dk : p*D=3*(k*D)+2*D := by rw [pc]; ring
  have dpos : 0 < D := by
    by_contra! ne
    rw [show D=0 by omega,mul_zero] at pd
    omega
  have ne := max_two P pc hk ql odd free ex
  have deficit := deficit_two P ql pc hk ib ex
  have e₂ := middle_pos P (i:=k+2) free ib (by omega) ⟨r,pd,res⟩
  have e₃ := P.sizes (show k+2 ≤ k+3 by omega)
  obtain ⟨H,σ,m,a,d,u,two⟩ := get_center P pc hk (Or.inr rfl) odd ne (by omega)
  obtain ⟨_,_,eq,bound⟩ := u.sizes
  have ds : D < σ := by omega
  have lower : q < p*σ := by
    have ge := Nat.mul_le_mul_right (σ-D) hk
    rw [one_mul] at ge
    have cmp := congrArg (k * ·) (show D+(σ-D)=σ by omega)
    rw [Nat.mul_add] at cmp
    rw [show p*σ=3*(k*σ)+2*σ by rw [pc]; ring]
    omega
  have lt : m < p := by
    by_contra! pm
    have cc := (Nat.mul_le_mul pm bound).trans_eq u.size.symm
    omega
  obtain ⟨modm,m7⟩ := divs m ⟨_,u.size⟩ u.proper lt
  have md := large_index le prime pd u.size lt u.proper
  have more := u.extra pc hk odd (by omega)
  have shape : a=d+1 := by
    by_contra notOne
    have := u.rel
    have := u.le
    have cmp := Nat.mul_le_mul_right (pts H).card (show 3*d+3 ≤ m by omega)
    rw [Nat.add_mul,Nat.mul_assoc,← u.size] at cmp
    omega
  have ih := small (pts H).card m u.size (by omega) u.proper
  have descent := u.descend des shape ih
  have eqm : m=3*d+1 := by have := u.rel; omega
  have calcSize : (k+1)*q=d*(pts H).card*p+(k+1)*(pts H).card+d*(pts H).card := by
    calc (k+1)*q
      _ = (k+1)*(m*(pts H).card) := congrArg ((k+1) * ·) u.size
      _ = _ := by rw [eqm,pc]; ring
  omega

#print axioms TripleCover.Full.mass_two_zero
#print axioms TripleCover.Full.mass_two_pos

end
end TripleCover.Full
