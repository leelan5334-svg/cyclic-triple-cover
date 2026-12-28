import Composite.ReflectLift

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

variable {X Y W : Finset G} {t : G} {k : ℕ}

def IndexBound (n k : ℕ) := ∀ d h : ℕ, n=d*h → d%3=2 → h ≤ k

theorem unequal (large : Fintype.card G+k+1 ≤ X.card+Y.card+W.card)
    (bound : IndexBound (Fintype.card G) k)
    (total : (fill H X).card+(fill H Y).card+(fill H W).card=Fintype.card G+(pts H).card)
    (yx : Y ⊆ X) (wy : W ⊆ Y) :
    (fill H Y).card < (fill H X).card ∨ (fill H W).card < (fill H Y).card := by
  have yx' := card_le_card (Finset.add_subset_add_right (t:=pts H) yx)
  have wy' := card_le_card (Finset.add_subset_add_right (t:=pts H) wy)
  change (fill H Y).card ≤ (fill H X).card at yx'
  change (fill H W).card ≤ (fill H Y).card at wy'
  have aa := card_le_card (subset_fill X H)
  have bb := card_le_card (subset_fill Y H)
  have cc := card_le_card (subset_fill W H)
  by_contra! both
  have eq : 3*(fill H X).card = Fintype.card G+(pts H).card := by omega
  rw [fill_count,quotient_size H,← Nat.add_one_mul,← Nat.mul_assoc] at eq
  have counts := Nat.eq_of_mul_eq_mul_right (pts_pos H) eq
  have le := bound _ _ (quotient_size H) (by omega)
  omega

theorem critical (inj : ∀ {x y : G}, x+x=y+y → x=y) (pad : 2 ≤ k)
    (good : Clear G ∨ 3 ≤ k) (bound : IndexBound (Fintype.card G) k)
    (large : Fintype.card G+k+1 ≤ X.card+Y.card+W.card)
    (yx : Y ⊆ X) (wy : W ⊆ Y) (nw : W.Nonempty) (miss : ¬Trio X Y W t) :
    (∃ x ∈ X, ∃ y ∈ X, ∃ w ∈ W, x ≠ y ∧ x+y+w=t) ∨ DistinctTrio X Y Y t := by
  let H := per (X+Y+W)
  have ny := nw.mono wy
  have nx := ny.mono yx
  have total := saturated_count (H:=H) rfl nx ny miss (by omega)
  have aa := card_le_card (subset_fill X H)
  have bb := card_le_card (subset_fill Y H)
  have cc := card_le_card (subset_fill W H)
  rcases unequal large bound total yx wy with more|more
  · exact .inl (lift_xxw (H:=H) (by omega) (expand_middle rfl nx nw total more t))
  · exact .inr (lift_xyy (H:=H) inj pad good yx (by omega) (expand_last rfl nx ny total more t))

#print axioms TripleCover.Sumset.critical

end
end TripleCover.Sumset
