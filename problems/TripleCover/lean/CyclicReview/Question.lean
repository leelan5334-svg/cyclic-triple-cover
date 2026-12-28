import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! An independent question for every positive modulus. A three-set is taken
literally from the power set. All divisions below are natural-number divisions. -/
namespace CyclicReview
open Finset

def threeSums {n : ℕ} (A : Finset (ZMod n)) :=
  (A.powersetCard 3).image fun T => ∑ x ∈ T, x

def gain (n : ℕ) : ℕ :=
  (range (n+1)).sup fun d => if d ∣ n ∧ d%3=2 then n/d else 0

def predicted (n : ℕ) : ℕ :=
  let e := max (if 9 ∣ n ∨ n=10 ∨ n=15 then 9 else 7) (gain n)
  min n ((n+e)/3) + 1

def Exact (n : ℕ) [NeZero n] (m : ℕ) : Prop :=
  (∀ A : Finset (ZMod n), m ≤ A.card → threeSums A = univ) ∧
  ∃ A : Finset (ZMod n), A.card + 1 = m ∧ threeSums A ≠ univ

def Claim : Prop :=
  ∀ (n : ℕ) [NeZero n], Exact n (predicted n)

end CyclicReview
