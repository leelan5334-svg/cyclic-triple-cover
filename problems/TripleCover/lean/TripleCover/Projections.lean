import TripleCover.Packing
import Mathlib.Data.ZMod.Basic

/-! Natural quotient maps and the distinguished displacements in a cyclic
group of prime-power order. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {m n d q : ℕ}

def proj (h : m ∣ n) : ZMod n →+ ZMod m := (ZMod.castHom h (ZMod m)).toAddMonoidHom

theorem onto (h : m ∣ n) : Function.Surjective (proj h) := ZMod.castHom_surjective h

theorem proj_val [NeZero n] (h : m ∣ n) (x : ZMod n) : proj h x = (x.val : ZMod m) := by
  change ZMod.castHom h (ZMod m) x = _
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

@[simp] theorem proj_nat (h : m ∣ n) (a : ℕ) : proj h (a : ZMod n) = (a : ZMod m) :=
  map_natCast (ZMod.castHom h (ZMod m)) a

@[simp] theorem proj_id (x : ZMod n) : proj (dvd_refl n) x = x := by
  change ZMod.castHom dvd_rfl (ZMod n) x = x
  rw [ZMod.castHom_self]
  rfl

theorem proj_comp (h : d ∣ m) (k : m ∣ n) (x : ZMod n) :
    proj h (proj k x) = proj (h.trans k) x := by
  change (ZMod.castHom h (ZMod d)).comp (ZMod.castHom k (ZMod m)) x = _
  rw [ZMod.castHom_comp]
  rfl

abbrev down (q : ℕ) := proj (dvd_mul_left q 3)

theorem three_eq [NeZero q] (a b : ZMod (3*q)) :
    3*a=3*b ↔ down q a=down q b := by
  rw [down,proj_val,proj_val,ZMod.natCast_eq_natCast_iff,
    ← Nat.ModEq.mul_left_cancel_iff' (show (3:ℕ) ≠ 0 by decide),← ZMod.natCast_eq_natCast_iff]
  simp

theorem double_inj (ho : Odd n) {x y : ZMod n} (h : x+x=y+y) : x=y := by
  have unit : IsUnit ((2:ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr ho.coprime_two_left
  apply unit.mul_right_inj.mp
  simpa [two_mul] using h

theorem reach_zero (n : ℕ) [NeZero n] : Reach (0 : ZMod n) := by
  intro b _
  refine ⟨(-1 : ZMod n).val,?_⟩
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val]
  ring

theorem reach_third {i : ℕ} {a : ZMod (3^(i+1))}
    (ha : proj (pow_dvd_pow 3 (Nat.le_succ i)) a = 0) : Reach a := by
  rw [proj_val,ZMod.natCast_eq_zero_iff] at ha
  intro b hb
  have proper : Nat.gcd b.val (3^(i+1)) ∣ 3^i := by
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.gcd_dvd_right b.val (3^(i+1)))
    have small : k ≤ i := by
      by_contra! h
      have k₀ : k=i+1 := by omega
      rw [k₀] at e
      have dv : 3^(i+1) ∣ b.val := by
        have dv₀ := Nat.gcd_dvd_left b.val (3^(i+1))
        rwa [e] at dv₀
      exact hb (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr dv)
    rw [e]
    exact pow_dvd_pow _ small
  obtain ⟨k,hk⟩ := proper.trans ha
  let w : ZMod (3^(i+1)) := b⁻¹ * (k : ZMod (3^(i+1)))
  have hw : b*w=a := by
    unfold w
    rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]
  refine ⟨(w-1).val,?_⟩
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,← hw]
  ring

#print axioms TripleCover.three_eq
#print axioms TripleCover.reach_third
end
end TripleCover
