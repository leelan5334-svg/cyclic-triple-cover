import AllCritical.Induction
import Composite.Answer

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Composite
variable {n p q : ℕ}

theorem interval_lower (big : 5 ≤ n) :
    ∃ A : Finset (ZMod n), A.card+1=(n+7)/3+1 ∧ ¬Covers A := by
  have : NeZero n := ⟨by omega⟩
  let d := (n+7)/3-1
  refine ⟨initial n d,?_,?_⟩
  · rw [initial_size (by dsimp [d]; omega)]
    dsimp [d]
    omega
  intro cover
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,eq⟩ := cover 2
  rw [mem_initial] at hx hy hz
  have nx : x.val ≠ y.val := fun e => xy (ZMod.val_injective n e)
  have ny : x.val ≠ z.val := fun e => xz (ZMod.val_injective n e)
  have nz : y.val ≠ z.val := fun e => yz (ZMod.val_injective n e)
  have small : 3 ≤ x.val+y.val+z.val := by omega
  have high : x.val+y.val+z.val ≤ n+1 := by dsimp [d] at hx hy hz; omega
  let r := x.val+y.val+z.val
  have cast : (r:ZMod n)=((2:ℕ):ZMod n) := by simpa [r] using eq
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show 2<n by omega)] at cast
  by_cases lt : r < n
  · rw [Nat.mod_eq_of_lt lt] at cast
    unfold r at cast
    omega
  · have diff : r-n < n := by unfold r; omega
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ r),Nat.mod_eq_of_lt diff] at cast
    unfold r at cast
    omega

theorem index_lower [NeZero n] [NeZero p] (eq : n=q*p) (res : p%3=2) :
    ∃ A : Finset (ZMod n), A.card+1=(p/3+1)*q+1 ∧ ¬Covers A := by
  let dv : p ∣ n := ⟨q,by rw [eq,mul_comm]⟩
  let f := proj dv
  have size : Fintype.card (ZMod n)=Fintype.card (ZMod p)*q := by
    rw [ZMod.card,ZMod.card,eq,mul_comm]
  let S := initial p (p/3)
  have card : (pull f S).card=(p/3+1)*q := by rw [pull_count (onto dv) size,initial_size (by omega)]
  refine ⟨pull f S,congrArg (· + 1) card,?_⟩
  intro cover
  obtain ⟨t,ht⟩ := onto dv ((p-1:ℕ) : ZMod p)
  obtain ⟨a,ha,b,hb,c,hc,_,_,_,sum⟩ := cover t
  have ba : (f a).val ≤ p/3 := mem_initial.mp (in_pull.mp ha)
  have bb : (f b).val ≤ p/3 := mem_initial.mp (in_pull.mp hb)
  have bc : (f c).val ≤ p/3 := mem_initial.mp (in_pull.mp hc)
  have ce : (((f a).val+(f b).val+(f c).val:ℕ) : ZMod p)=((p-1:ℕ):ZMod p) := by
    rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← map_add,← map_add,sum]
    exact ht
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ce
  omega

theorem interval_exact (big : 5 ≤ n) (up : Upper n ((n+7)/3)) :
    Threshold n ((n+7)/3+1) := ⟨fun S h => up S h,interval_lower big⟩

theorem exact_no_two (h : Clean n) (none : NoTwo n) : Threshold n (secondValue n) := by
  have modn := h.res_one (dvd_refl _) (none.not_res (dvd_refl _))
  have e : secondValue n=(n+7)/3+1 := by unfold secondValue; split_ifs <;> omega
  rw [e]
  exact interval_exact h.at_least ((coprime_families n h).1 none)

theorem exact_with_two (h : Clean n) (least : LeastTwo n p) : Threshold n (firstValue n p) := by
  have pos := h.big
  have big := h.at_least
  have free := h.free
  have pr := least.1.1
  have rem := least.1.2.2
  by_cases ep : n=p
  · subst n
    have : Fact p.Prime := ⟨pr⟩
    have e : firstValue p p=(p+7)/3+1 := by
      rw [firstValue,Nat.div_self pr.pos,one_mul,ite_eq_left (Or.inl rfl)]
      omega
    rw [e]
    exact interval_exact big (fun _ hi => three_prime big (by omega))
  obtain ⟨q,eq⟩ := least.1.2.1
  rw [mul_comm] at eq
  have large : 1 < q := by
    by_contra! small
    rcases (show q=0 ∨ q=1 by omega) with e|e <;> simp [e] at eq <;> omega
  have value : firstValue n p=(p/3+1)*q+1 := by
    have eqd : n/p=q := by rw [eq,Nat.mul_div_cancel _ pr.pos]
    have non : n≠3*p := by intro e; exact free ⟨p,e⟩
    rw [firstValue,eqd,ite_eq_right (by omega),ite_eq_right non,
      show (p+1)/3=p/3+1 by omega,mul_comm]
  rw [value]
  have : NeZero n := ⟨by omega⟩
  have : NeZero p := ⟨pr.ne_zero⟩
  exact ⟨fun _ hi => (coprime_families n h).2 p q least large eq _ hi,index_lower eq rem⟩

#print axioms TripleCover.Full.interval_lower
#print axioms TripleCover.Full.index_lower
#print axioms TripleCover.Full.exact_no_two
#print axioms TripleCover.Full.exact_with_two

end
end TripleCover.Full
