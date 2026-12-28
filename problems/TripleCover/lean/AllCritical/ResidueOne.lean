import AllCritical.Center

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q k l : ℕ} [NeZero q] {t : ZMod q} (P : Profile p t)

theorem sum_one (hk : 1 ≤ k) (pc : p=3*k+1) :
    P.mass=packets P k 1+P.s k+P.s (k+1)+P.s (k+2)+P.s (2*k+1+1) := by
  rw [split_layers P hk pc,middle]
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  ac_rfl

theorem mass_one (pc : p=3*k+1) (hk : 2 ≤ k) (ql : q=3*l+1) (hl : 2 ≤ l)
    (odd : Odd q) (factors : ∀ d : ℕ, d ∣ q → d%3=1) (des : Descends P)
    (smaller : Upper q (l+2))
    (smaller_factor : ∀ h m : ℕ, q=m*h → 2 ≤ h → 1 < m → Upper (h*p) ((h*p+7)/3)) :
    P.mass ≤ (q*p+7)/3 := by
  have ib : IndexBound q 0 := by
    intro d h e r
    have := factors d ⟨h,e⟩
    omega
  have free : ¬3 ∣ q := by omega
  have target : (q*p+7)/3=k*q+l+2 := by
    rw [show q*p=3*(k*q)+q by rw [pc]; ring]; omega
  have step : (k-1)*q+q=k*q := by
    rw [← Nat.add_one_mul,show k-1+1=k by omega]
  have up₁ := level_induction P pc smaller
  have up₂ := middle_cap P (i:=k+2) free ib (by omega)
  have up₃ := high_cap P (i:=2*k+1+1) ib (by omega)
  obtain ⟨x,_,top⟩ := exists_max_image (univ : Finset (ZMod q)) P.w univ_nonempty
  have maxw (y) := top y (mem_univ y)
  by_cases small : P.w x ≤ k+1
  · have h := small_mass P (k:=k) (fun y => (maxw y).trans small)
    omega
  by_cases low : P.w x ≤ 2*k
  · have h := paired_bound P odd (fun y => (maxw y).trans low) (by omega : 0 < P.w x) (by omega)
    rw [show q*(2*k)=2*(k*q) by ring] at h
    omega
  have sum := sum_one P (by omega) pc
  have o₁ := P.sizes (show k ≤ k+1 by omega)
  have o₂ := P.sizes (show k ≤ k+2 by omega)
  have o₃ := P.sizes (show k ≤ 2*k+1+1 by omega)
  by_contra! exceeds
  have cap : packets P k 1 ≤ (k-1)*q := by
    rcases packets_bound P pc (Or.inl rfl) ib with good|bad
    · simpa using good
    · omega
  have high : q+2 ≤ P.s k+P.s (k+1)+P.s (2*k+1+1) := by omega
  have sum_hi : 2*l+1 ≤ P.s k+P.s (2*k+1+1) := by omega
  have mx : 2*k+1+1 ≤ P.w x := by
    by_contra! lt
    have z : P.s (2*k+1+1)=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun y hy => (not_lt_of_ge (Profile.mem_level.mp hy)) ((maxw y).trans_lt lt))
    exact tail_pair P odd hk pc (by omega) ⟨x,by omega⟩
  obtain ⟨H,σ,m,a,d,u,two⟩ := get_center P pc (by omega) (Or.inl rfl) odd
    ⟨x,Profile.mem_level.mpr mx⟩ high
  obtain ⟨la,ld,_,hσ⟩ := u.sizes
  have modm := factors m ⟨_,u.size⟩
  have shape : a=d+1 := by
    by_contra ne
    have := u.rel
    have := u.le
    have w := Nat.mul_le_mul_right (pts H).card (show 3*(a+d) ≤ 2*m by omega)
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc,← u.size] at w
    omega
  have ih := smaller_factor (pts H).card m u.size (by omega) u.proper
  have descend := u.descend des shape ih
  have eqm : m=3*d+1 := by have := u.rel; omega
  have eq : q*p=3*(d*(pts H).card*p)+(pts H).card*p := by
    calc q*p
      _ = m*(pts H).card*p := congrArg (· * p) u.size
      _ = _ := by rw [eqm]; ring
  omega

#print axioms TripleCover.Full.mass_one

end
end TripleCover.Full
