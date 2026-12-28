import Composite.SliceBound

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

theorem two_boxes (ha : a ∈ A) (hb : b ∈ B) (dis : Disjoint (orb H a) (orb H b)) :
    2*(pts H).card+(A ∪ B).card ≤ (fill H (A ∪ B)).card +
      ((A ∩ orb H a).card+(B ∩ orb H b).card+
      ((A ∩ orb H b).card+(B ∩ orb H a).card)) := by
  have join : (orb H a ∪ orb H b) ∪ (A ∪ B) ⊆ fill H (A ∪ B) :=
    union_subset (union_subset (orb_sub_fill H (mem_union_left B ha))
      (orb_sub_fill H (mem_union_right A hb))) (subset_fill _ _)
  have split : (orb H a ∪ orb H b) ∩ (A ∪ B) ⊆
      ((A ∩ orb H a) ∪ (B ∩ orb H b)) ∪ ((A ∩ orb H b) ∪ (B ∩ orb H a)) := by
    intro x hx
    simp only [mem_union,mem_inter] at hx ⊢
    tauto
  have main := card_union_add_card_inter (orb H a ∪ orb H b) (A ∪ B)
  rw [card_union_of_disjoint dis,orb_size,orb_size,← two_mul] at main
  rw [← main]
  exact Nat.add_le_add (card_le_card join) ((card_le_card split).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))))

theorem finish_induction (best : Best A B C H) (prev : Earlier A B) : Adequate A B := by
  by_contra bad
  have hp : ¬H ≤ per (A+B) := fun h => bad (best.toCandidate.concludes h)
  obtain ⟨a,ha,b,hb,cut⟩ := outside_partial hp
  have nx : (A ∩ orb H a).Nonempty := ⟨a,mem_inter.mpr ⟨ha,orb_self _ _⟩⟩
  have ny : (B ∩ orb H b).Nonempty := ⟨b,mem_inter.mpr ⟨hb,orb_self _ _⟩⟩
  have one := slice_bound best prev bad nx ny (inside_orb inter_subset_right inter_subset_right)
    (Finset.add_subset_add inter_subset_left inter_subset_left) cut
  obtain ⟨x,hx,ux,outx⟩ := outside_pair one (mem_union_left B ha)
  obtain ⟨y,hy,uy,outy⟩ := outside_pair one (mem_union_right A hb)
  have bx : x ∈ B := (mem_union.mp ux).resolve_left fun h =>
    outx (mem_union_left _ (mem_inter.mpr ⟨h,hx⟩))
  have ay : y ∈ A := (mem_union.mp uy).resolve_right fun h =>
    outy (mem_union_right _ (mem_inter.mpr ⟨h,hy⟩))
  have dis : Disjoint (orb H a) (orb H b) := by
    apply disjoint_left.mpr
    intro z hz hzb
    have eq := (same_orb hz).symm.trans (same_orb hzb)
    exact outx (mem_union_right _ (mem_inter.mpr ⟨bx,eq ▸ hx⟩))
  have mx : (A ∩ orb H b).Nonempty := ⟨y,mem_inter.mpr ⟨ay,hy⟩⟩
  have my : (B ∩ orb H a).Nonempty := ⟨x,mem_inter.mpr ⟨bx,hx⟩⟩
  have two := slice_bound best prev bad mx my (inside_orb inter_subset_right inter_subset_right)
    (Finset.add_subset_add inter_subset_left inter_subset_left)
    (show ¬orb H (b+a) ⊆ A+B by rwa [add_comm b a])
  have := one.bound
  have := two.bound
  have := two_boxes ha hb dis
  omega

theorem weak_kneser (na : A.Nonempty) (nb : B.Nonempty) : Adequate A B := by
  induction s : (A+B).card using Nat.strong_induction_on generalizing A B with
  | ind m outer =>
    induction a : A.card using Nat.strong_induction_on generalizing A B with
    | ind n inner =>
      have prev : Earlier A B := by
        intro X Y nx ny cmp
        rcases cmp with lt|⟨eq,lt⟩
        · exact outer _ (lt.trans_eq s) nx ny rfl
        · exact inner _ (lt.trans_eq a) nx ny (eq.trans s) rfl
      by_contra bad
      obtain ⟨v,he,lt⟩ := find_shift na bad
      obtain ⟨C,H,best⟩ := initial_candidate (earlier_shift prev v) he lt
      exact bad_shift bad v (finish_induction best (earlier_shift prev v))

/-- Kneser's addition theorem for finite abelian groups. -/
theorem kneser (na : A.Nonempty) (nb : B.Nonempty) (hp : H=per (A+B)) :
    (fill H A).card+(fill H B).card ≤ (A+B).card+(pts H).card := by
  have h := weak_kneser (na.mono (subset_fill _ H)) (nb.mono (subset_fill _ H))
  unfold Adequate at h
  rw [both_filled hp.le,← hp] at h
  exact h

#print axioms TripleCover.Sumset.weak_kneser
#print axioms TripleCover.Sumset.kneser

end
end TripleCover.Sumset
