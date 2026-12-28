import AllCritical.Profile
import Mathlib.Algebra.BigOperators.Intervals

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
variable {p q : ℕ} [NeZero q] {t : ZMod q} {i j v k c : ℕ}
variable (P : Profile p t)

theorem mass_sum : P.mass=∑ i ∈ range p, P.s (i+1) := by
  have lev (i : ℕ) : P.s (i+1)=∑ x, if i < P.w x then 1 else 0 := by
    simp only [Profile.s,Profile.level,Nat.succ_le_iff,sum_boole,Nat.cast_id]
  simp_rw [lev]
  rw [sum_comm]
  unfold Profile.mass
  refine sum_congr rfl ?_
  intro x _
  have eq : (range p).filter (fun i => i < P.w x) = range (P.w x) := by
    ext i
    simp only [mem_range,mem_filter]
    have := P.cap x
    omega
  rw [sum_boole,eq,card_range,Nat.cast_id]

def packet (k c i : ℕ) :=
  P.s i + P.s (2*k+c+1-i) + P.s (3*k+c+1-i)

def packets (k c : ℕ) := ∑ i ∈ range (k-1), packet P k c (i+1)

def middle (k c : ℕ) :=
  (∑ i ∈ range (c+2), P.s (k+i)) + P.s (2*k+c+1)

theorem reverse_block (a d : ℕ) :
    (∑ i ∈ range d, P.s (a+i+1)) = ∑ i ∈ range d, P.s (a+d+1-(i+1)) := by
  rw [← sum_range_reflect (fun i => P.s (a+i+1)) d]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  congr 1
  omega

theorem split_layers (hk : 1 ≤ k) (eq : p=3*k+c) :
    P.mass = packets P k c + middle P k c := by
  rw [mass_sum]
  let d := k-1
  have e₁ : p = (2*k+c+1)+d := by dsimp [d]; omega
  have e₂ : 2*k+c = (k+c+1)+d := by dsimp [d]; omega
  have e₃ : k+c+1 = d+(c+2) := by dsimp [d]; omega
  let f := fun i => P.s (i+1)
  have first : (∑ i ∈ range (k+c+1), f i) =
      (∑ i ∈ range d, P.s (i+1)) + ∑ i ∈ range (c+2), P.s (k+i) := by
    rw [e₃,sum_range_add]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i _ => congrArg P.s (show d+i+1=k+i by dsimp [d]; omega)
  have second : (∑ i ∈ range (2*k+c), f i) =
      (∑ i ∈ range (k+c+1), f i) + ∑ i ∈ range d, P.s (2*k+c+1-(i+1)) := by
    conv_lhs => rw [e₂,sum_range_add]
    exact congrArg (_ + ·) (by simpa only [← e₂] using reverse_block P (k+c+1) d)
  change (∑ i ∈ range p, f i) = _
  conv_lhs => rw [e₁,sum_range_add,sum_range_succ,second,first]
  have last : (∑ i ∈ range d, f (2*k+c+1+i)) = ∑ i ∈ range d, P.s (3*k+c+1-(i+1)) := by
    simpa only [← e₁,eq] using reverse_block P (2*k+c+1) d
  rw [last]
  unfold packets packet middle
  rw [sum_add_distrib,sum_add_distrib]
  dsimp [f,d]
  ac_rfl

theorem small_mass (low : ∀ x, P.w x ≤ k+1) :
    P.mass ≤ k*q+P.s (k+1) := by
  have e : P.s (k+1)=∑ x, if k+1 ≤ P.w x then 1 else 0 := by
    simp only [Profile.s,Profile.level,sum_boole,Nat.cast_id]
  rw [e,show k*q=∑ _x : ZMod q, k by simp [mul_comm],← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have := low x
  split_ifs <;> omega

#print axioms TripleCover.Full.mass_sum
#print axioms TripleCover.Full.split_layers

end
end TripleCover.Full
