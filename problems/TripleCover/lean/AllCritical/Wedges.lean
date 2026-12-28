import AllCritical.Coefficient
import Mathlib.FieldTheory.Finite.Basic

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {A B C : Finset F} {a b c i j l N : ℕ}
variable (U : Read A a) (V : Read B b) (W : Read C c) (t : F)

def linearTest (t : F) (N : ℕ) : F → F → F → F :=
  mon t N 1 0 0 - mon t N 0 1 0

def altTest (t : F) (N : ℕ) : F → F → F → F :=
  mon t N 2 1 0 - mon t N 2 0 1 - mon t N 1 2 0 +
  mon t N 1 0 2 + mon t N 0 2 1 - mon t N 0 1 2

theorem linear_apply (N : ℕ) (x y z : F) :
    linearTest t N x y z=(x-y)*(x+y+z-t)^N := by
  simp only [linearTest,Pi.sub_apply,mon]
  ring

theorem alt_apply (N : ℕ) (x y z : F) :
    altTest t N x y z=(x-y)*(x-z)*(y-z)*(x+y+z-t)^N := by
  simp only [altTest,Pi.sub_apply,Pi.add_apply,mon]
  ring

@[simp] theorem fall_zero (a : ℕ) : fall F a 0=1 := by simp [fall]
@[simp] theorem fall_one (a : ℕ) : fall F a 1=(a:F) := by
  rw [show 1=0+1 from rfl,fall_next]
  simp

@[simp] theorem fall_two (a : ℕ) : fall F a 2=((a:F)-1)*a := by
  rw [show 2=1+1 from rfl,fall_next]
  simp

theorem linear_small (lt : 1 < a+b+c) : cube U V W (linearTest t 0) = 0 := by
  rw [linearTest,map_sub,below _ _ _ _ (by omega),below _ _ _ _ (by omega),sub_zero]

theorem linear_top (eq : N+1=a+b+c) :
    scale F a b c*cube U V W (linearTest t N)=(N.factorial:F)*((a:F)-b) := by
  rw [linearTest,map_sub,mul_sub,coefficient _ _ _ _ (by omega),coefficient _ _ _ _ (by omega)]
  simp only [fall_zero,fall_one]
  ring

theorem alt_small (lt : 3 < a+b+c) : cube U V W (altTest t 0) = 0 := by
  simp only [altTest,map_sub,map_add]
  repeat rw [below _ _ _ _ (by omega)]
  ring

theorem alt_top (eq : N+3=a+b+c) :
    scale F a b c*cube U V W (altTest t N) =
      (N.factorial:F)*((a:F)-b)*(a-c)*(b-c) := by
  simp only [altTest,map_sub,map_add,mul_sub,mul_add]
  repeat rw [coefficient _ _ _ _ (by omega)]
  simp only [fall_zero,fall_one,fall_two]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem cast_ne {i j : ℕ} (a : i < p) (b : j < p) (h : i ≠ j) :
    (i : ZMod p)-(j : ZMod p) ≠ 0 := by
  apply sub_ne_zero.mpr
  rw [Ne,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
  exact h

theorem fact_ne {N : ℕ} (lt : N < p) : (N.factorial : ZMod p) ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt

#print axioms TripleCover.Full.linear_top
#print axioms TripleCover.Full.alt_top

end
end TripleCover.Full
