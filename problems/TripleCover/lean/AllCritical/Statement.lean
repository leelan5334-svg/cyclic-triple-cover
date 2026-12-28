import TripleCover
import Mathlib.Data.Nat.Prime.Basic

/-! Bajnok's Conjecture 17, using the unchanged definition of Threshold.
The conjecture asks for equality in Proposition 15 of arXiv:1412.4058v1.
This file imports no solution modules. -/
namespace TripleCover.Full

def PrimeTwo (n p : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ p%3=2

def NoTwo (n : ℕ) : Prop := ∀ p, ¬PrimeTwo n p

def LeastTwo (n p : ℕ) : Prop :=
  PrimeTwo n p ∧ ∀ r, PrimeTwo n r → p ≤ r

def firstValue (n p : ℕ) : ℕ :=
  (n/p)*((p+1)/3) + if n=p ∨ n=15 then 3 else if n=3*p then 2 else 1

def secondValue (n : ℕ) : ℕ :=
  n/3 + if 9 ∣ n then 4 else 3

def Statement17 : Prop := ∀ n : ℕ, 11 ≤ n →
  (NoTwo n ∧ Threshold n (secondValue n)) ∨
  (∃ p, LeastTwo n p ∧ Threshold n (firstValue n p))

end TripleCover.Full
