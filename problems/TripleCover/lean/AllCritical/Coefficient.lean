import AllCritical.Moments

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {A B C : Finset F} {a b c i j l N : ℕ}
variable (U : Read A a) (V : Read B b) (W : Read C c) (t : F)

def mon (t : F) (N i j l : ℕ) : F → F → F → F :=
  fun x y z => x^i*y^j*z^l*(x+y+z-t)^N

theorem mon_recur (N i j l : ℕ) :
    cube U V W (mon t (N+1) i j l) =
      cube U V W (mon t N (i+1) j l) + cube U V W (mon t N i (j+1) l) +
      cube U V W (mon t N i j (l+1)) - t * cube U V W (mon t N i j l) := by
  have e : mon t (N+1) i j l =
      mon t N (i+1) j l + mon t N i (j+1) l + mon t N i j (l+1) - t • mon t N i j l := by
    funext x y z
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mon,pow_succ]
    ring
  rw [e,map_sub,map_add,map_add,map_smul,smul_eq_mul]

theorem at_zero (i j l : ℕ) :
    cube U V W (mon t 0 i j l) = U.lin (·^i) * V.lin (·^j) * W.lin (·^l) := by
  unfold mon
  simp only [pow_zero,mul_one]
  exact cube_product U V W (·^i) (·^j) (·^l)

theorem below (lt : N+i+j+l < a+b+c) : cube U V W (mon t N i j l)=0 := by
  induction N generalizing i j l with
  | zero =>
    rw [at_zero]
    rcases (show i<a ∨ j<b ∨ l<c by omega) with h|h|h
    · rw [U.power i h.le,ite_eq_right h.ne,zero_mul,zero_mul]
    · rw [V.power j h.le,ite_eq_right h.ne,mul_zero,zero_mul]
    · rw [W.power l h.le,ite_eq_right h.ne,mul_zero]
  | succ N ih =>
    rw [mon_recur,ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    ring

def scale (F : Type*) [Field F] (a b c : ℕ) : F :=
  (a.factorial : F) * (b.factorial : F) * (c.factorial : F)

def fall (F : Type*) [Field F] (a i : ℕ) : F := (a.descFactorial i : F)

theorem fall_next (a i : ℕ) :
    fall F a (i+1) = ((a : F)-(i : F))*fall F a i := by
  unfold fall
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases h : i ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero,mul_zero]

theorem base_top (eq : i+j+l=a+b+c) :
    scale F a b c*cube U V W (mon t 0 i j l) = fall F a i * fall F b j * fall F c l := by
  by_cases lo : i<a ∨ j<b ∨ l<c
  · have zero : cube U V W (mon t 0 i j l)=0 := by
      rw [at_zero]
      rcases lo with h|h|h
      · rw [U.power i h.le,ite_eq_right h.ne,zero_mul,zero_mul]
      · rw [V.power j h.le,ite_eq_right h.ne,mul_zero,zero_mul]
      · rw [W.power l h.le,ite_eq_right h.ne,mul_zero]
    rw [zero,mul_zero]
    unfold fall
    rcases (show a < i ∨ b < j ∨ c < l by omega) with h|h|h <;>
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  obtain ⟨rfl,rfl,rfl⟩ := (show i=a ∧ j=b ∧ l=c by omega)
  rw [at_zero,U.power _ le_rfl,V.power _ le_rfl,W.power _ le_rfl]
  simp [scale,fall,Nat.descFactorial_self]

theorem coefficient (eq : N+i+j+l=a+b+c) :
    scale F a b c*cube U V W (mon t N i j l) =
      (N.factorial : F) * (fall F a i * fall F b j * fall F c l) := by
  induction N generalizing i j l with
  | zero =>
    rw [base_top U V W t (by omega),Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ N ih =>
    have h := congrArg (Nat.cast : ℕ → F) eq
    push_cast at h
    rw [mon_recur,below U V W t (N:=N) (i:=i) (j:=j) (l:=l) (by omega),
      mul_zero,sub_zero,mul_add,mul_add,ih (by omega),ih (by omega),ih (by omega),
      fall_next,fall_next,fall_next,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    linear_combination - (N.factorial : F) * fall F a i * fall F b j * fall F c l * h

#print axioms TripleCover.Full.below
#print axioms TripleCover.Full.coefficient

end
end TripleCover.Full
