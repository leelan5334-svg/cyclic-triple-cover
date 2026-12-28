import AllCritical.ResidueOne

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q k D : ℕ} [NeZero q] {t : ZMod q} (P : Profile p t)

theorem sum_two (hk : 1 ≤ k) (pc : p=3*k+2) :
    P.mass=packets P k 2+P.s k+P.s (k+1)+P.s (k+2)+P.s (k+3)+P.s (2*k+2+1) := by
  rw [split_layers P hk pc,middle]
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  ac_rfl

theorem max_two (pc : p=3*k+2) (hk : 1 ≤ k) (ql : 5 ≤ q) (odd : Odd q)
    (free : ¬3 ∣ q) (exceeds : (k+1)*q < P.mass) : (P.level (2*k+2+1)).Nonempty := by
  obtain ⟨x,_,top⟩ := exists_max_image (univ : Finset (ZMod q)) P.w univ_nonempty
  have mx (y) := top y (mem_univ y)
  rw [Nat.add_one_mul] at exceeds
  by_cases small : P.w x ≤ k+1
  · have lim : P.mass ≤ ∑ _y : ZMod q, (k+1) :=
      sum_le_sum fun y _ => (mx y).trans small
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,ZMod.card,Nat.mul_comm,Nat.add_one_mul] at lim
    omega
  by_cases mid : P.w x ≤ 2*k+1
  · have e := paired_bound P odd (fun y => (mx y).trans mid) (by omega : 0 < P.w x) (by omega)
    rw [show q*(2*k+1)=2*(k*q)+q by ring] at e
    omega
  by_cases large : 2*k+2+1 ≤ P.w x
  · exact ⟨x,Profile.mem_level.mpr large⟩
  have at_top : P.w x=2*k+2 := by omega
  have unique (y) (hy : P.w y=2*k+2) : y+y+y=t := by
    by_contra out
    have e := full_pair P (fun z => (mx z).trans_eq at_top) hy (by omega) (by omega) out
    rw [show q*(2*k+2)=2*(k*q)+2*q by ring] at e
    omega
  have tx := unique x at_top
  have := P.triple x tx
  have k₁ : k=1 := by omega
  have others : ∀ y, y ≠ x → P.w y ≤ 3 := by
    intro y ne
    by_contra! h
    have := mx y
    exact ne (three_inj free ((unique y (by omega)).trans tx.symm))
  have e := five_center P odd (by omega) (by omega : P.w x=4) others tx
  subst k
  omega

theorem two_regular (ql : 5 ≤ q) (pc : p=3*k+2) (hk : 1 ≤ k) (ib : IndexBound q D)
    (exceeds : (k+1)*q < P.mass) : packets P k 2 ≤ (k-1)*(q+D) := by
  rcases packets_bound P pc (Or.inr rfl) ib with h | ⟨e,cap,low⟩
  · exact h
  · have h := sum_two P hk pc
    have p₁ := P.sizes (show k ≤ k+1 by omega)
    have p₂ := P.sizes (show k ≤ k+2 by omega)
    have p₃ := P.sizes (show k ≤ k+3 by omega)
    have p₄ := P.sizes (show k ≤ 2*k+2+1 by omega)
    have step : (k+1)*q=(k-1)*q+2*q := by
      rw [← Nat.add_mul,show k-1+2=k+1 by omega]
    omega

theorem deficit_two (ql : 5 ≤ q) (pc : p=3*k+2) (hk : 1 ≤ k) (ib : IndexBound q D)
    (exceeds : (k+1)*q < P.mass) :
    2*q+D < (P.s k+P.s (k+1)+P.s (2*k+2+1)) + k*D + P.s (k+2)+P.s (k+3) := by
  have bound := two_regular P ql pc hk ib exceeds
  have sum := sum_two P hk pc
  have step : (k-1)*(q+D)+(q+D) = k*q+k*D := by
    rw [← Nat.add_one_mul,show k-1+1=k by omega,Nat.mul_add]
  rw [Nat.add_one_mul] at exceeds
  omega

#print axioms TripleCover.Full.max_two
#print axioms TripleCover.Full.deficit_two

end
end TripleCover.Full
