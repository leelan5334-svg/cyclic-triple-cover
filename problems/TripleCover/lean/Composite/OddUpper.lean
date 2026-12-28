import Composite.Critical
import TripleCover.Diagonal

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section
variable {q k : ℕ} {A : Finset (ZMod (3*q))} {t : ZMod (3*q)}

theorem clear_of (odd : Odd q) (h₃ : ¬3 ∣ q) (h₅ : ¬5 ∣ q) : Clear (ZMod q) := by
  have a := odd.coprime_two_left
  have b := Nat.prime_three.coprime_iff_not_dvd.mpr h₃
  have c := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h₅
  have unit := (ZMod.isUnit_iff_coprime 120 q).mpr (((a.pow_left 3).mul_left b).mul_left c)
  intro d hd
  apply unit.mul_right_inj.mp
  simpa only [zsmul_eq_mul,Int.cast_ofNat,Nat.cast_ofNat,mul_zero] using hd

theorem clear_triple (ok : Clear (ZMod q)) {x y : ZMod q}
    (eq : x+x+x=y+y+y) : x=y := by
  apply sub_eq_zero.mp
  apply ok
  rw [zsmul_eq_mul]
  push_cast
  linear_combination 40 * eq

variable [NeZero q]

theorem no_diagonal (odd : Odd q) (ok : Clear (ZMod q)) (miss : ¬Represents A t)
    (large : q+3 ≤ A.card) :
    ¬Trio (layer A 1) (layer A 2) (layer A 3) (down q t) := by
  rintro ⟨x,hx,y,hy,w,hw,eq⟩
  obtain ⟨ex,ey⟩ := forced_diagonal odd miss hx hy hw eq
  subst y
  subst x
  have thin : ∀ a ∈ layer A 1, ∀ b ∈ layer A 2, ∀ c ∈ layer A 3, a+b+c=down q t →
      a=w ∧ b=w ∧ c=w := by
    intro a ha b hb c hc e
    obtain ⟨rfl',rfl''⟩ := forced_diagonal odd miss ha hb hc e
    subst b
    subst a
    have := clear_triple ok (e.trans eq.symm)
    exact ⟨this,this,this⟩
  have limit := packing (reach_zero q) hx hy hw (by rw [eq,sub_self]) thin
  rw [ZMod.card,ite_eq_left rfl,level_count] at limit
  omega

theorem weak_xxw (odd : Odd q)
    (h : ∃ x ∈ layer A 1, ∃ y ∈ layer A 1, ∃ w ∈ layer A 3, x ≠ y ∧ x+y+w=down q t) :
    Represents A t := by
  obtain ⟨x,hx,y,hy,w,hw,ne,eq⟩ := h
  by_cases a : x=w
  · exact twice_full odd hy hw (by exact fun e => ne (a.trans e.symm)) (by rw [← eq,a]; abel)
  by_cases b : y=w
  · exact twice_full odd hx hw a (by rwa [b] at eq)
  exact one_one_three ⟨x,hx,y,hy,w,hw,⟨ne,a,b⟩,eq⟩

theorem odd_upper (odd : Odd q) (pad : 2 ≤ k) (good : Clear (ZMod q) ∨ 3 ≤ k)
    (bound : IndexBound q k) (large : q+k+1 ≤ A.card) : Covers A := by
  intro t
  by_contra miss
  have eq := level_count A
  have yx : layer A 2 ⊆ layer A 1 := layers_nested (by decide)
  have wy : layer A 3 ⊆ layer A 2 := layers_nested (by decide)
  have no : ¬Trio (layer A 1) (layer A 2) (layer A 3) (down q t) := by
    rcases good with ok|big
    · exact no_diagonal odd ok miss (by omega)
    · exact no_projected_sum odd miss (by omega)
  have nw : (layer A 3).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,card_empty,add_zero] at eq
    have e := card_le_univ (layer A 1)
    rw [ZMod.card] at e
    have ny : (layer A 2).Nonempty := card_pos.mp (by omega)
    exact miss (one_two_two (three_spare (fun h => double_inj odd h) pad good
      (subset_univ _) yx ny (fun _ _ _ _ => mem_univ _) (by rw [card_univ,ZMod.card]; omega)))
  rcases critical (fun h => double_inj odd h) pad good (by rwa [ZMod.card])
      (by rwa [ZMod.card,eq]) yx wy nw no with case₁|case₂
  · exact miss (weak_xxw odd case₁)
  · exact miss (one_two_two case₂)

#print axioms TripleCover.Composite.odd_upper

end
end TripleCover.Composite
