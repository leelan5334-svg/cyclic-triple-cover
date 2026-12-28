import Composite.Candidate

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

variable {X Y : Finset G}

theorem inside_orb (sx : X ⊆ orb H a) (sy : Y ⊆ orb H b) : X+Y ⊆ orb H (a+b) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
  rw [mem_orb,show u+v-(a+b)=u-a+(v-b) by abel]
  exact H.add_mem (mem_orb.mp (sx hu)) (mem_orb.mp (sy hv))

theorem outside_witness (best : Best A B C H) (cut : ¬orb H x ⊆ A+B) :
    Disjoint C (orb H x) := by
  apply disjoint_left.mpr
  intro y hy hi
  exact cut (by rw [← same_orb hi]; exact (whole_orb best.periodic hy).trans best.sub)

theorem strict_stab (ne : S.Nonempty) (inside : S ⊆ orb H x)
    (sub : S ⊆ A+B) (cut : ¬orb H x ⊆ A+B) : per S < H := by
  obtain ⟨y,hy⟩ := ne
  refine lt_of_le_not_ge (per_of_inside ⟨_,hy⟩ inside) ?_
  intro h
  apply cut
  rw [← same_orb (inside hy)]
  exact (whole_orb h hy).trans sub

structure Charge (A B X Y : Finset G) (H L : AddSubgroup G) : Prop where
  le : L ≤ H
  gap : (fill H (A ∪ B)).card+(fill L X).card+(fill L Y).card <
    (fill L (A ∪ B)).card+(pts H).card
  bound : 2*(X.card+Y.card)+(fill H (A ∪ B)).card <
    2*(pts H).card+(A ∪ B).card

theorem slice_bound (best : Best A B C H) (prev : Earlier A B) (bad : ¬Adequate A B)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (inside : X+Y ⊆ orb H x) (sub : X+Y ⊆ A+B) (cut : ¬orb H x ⊆ A+B) :
    Charge A B X Y H (per (X+Y)) := by
  let D := X+Y
  let L := per D
  have lt : L < H := strict_stab (nx.add ny) inside sub cut
  have dis : Disjoint C D := (outside_witness best cut).mono_right inside
  have incl : C ∪ D ⊆ A+B := union_subset best.sub sub
  have sum := card_le_card incl
  rw [card_union_of_disjoint dis] at sum
  have cc := card_pos.mpr best.ne
  have small : D.card < (A+B).card := by omega
  have dl : (fill L X).card+(fill L Y).card ≤ D.card+(pts L).card := by
    have eq : fill L X+fill L Y=D := both_filled (le_refl _)
    have e := prev _ _ (nx.mono (subset_fill _ L)) (ny.mono (subset_fill _ L))
      (Or.inl (by rwa [eq]))
    unfold Adequate at e
    rw [eq] at e
    exact e
  have fails : C.card+D.card+(pts L).card <
      (A ∩ B).card+(fill L (A ∪ B)).card := by
    by_contra! ok
    have good : Candidate A B (C ∪ D) L :=
      ⟨best.ne.mono subset_union_left,incl,per_union (lt.le.trans best.periodic) (le_refl _),
        by rwa [card_union_of_disjoint dis]⟩
    exact (pts_proper lt).not_ge (best.best _ _ good)
  have budget := best.budget
  have smaller := card_le_card (fill_mono lt.le (A ∪ B))
  have strict : D.card+(pts L).card < (pts H).card := by omega
  have extra := count_jump (dvd_add (divides_card (le_refl (per D))) (dvd_refl _))
    (divides_group lt.le) strict
  have xle := card_le_card (subset_fill X L)
  have yle := card_le_card (subset_fill Y L)
  have before := card_union_add_card_inter A B
  unfold Adequate at bad
  change Charge A B X Y H L
  have step : D.card+(pts L).card+(pts L).card ≤ (pts H).card := extra
  exact ⟨lt.le,by omega,by omega⟩

theorem outside_pair (cost : Charge A B X Y H L) (ha : a ∈ A ∪ B) :
    ∃ v ∈ orb H a, v ∈ A ∪ B ∧ v ∉ X ∪ Y := by
  by_contra! all
  let T := fill L (A ∪ B)
  have sub : T ∩ orb H a ⊆ fill L X ∪ fill L Y := by
    intro x hx
    obtain ⟨t,o⟩ := mem_inter.mp hx
    obtain ⟨v,hv,vx⟩ := mem_fill.mp t
    have vo : v ∈ orb H a := by
      have e := H.sub_mem (mem_orb.mp o) (cost.le vx)
      rw [mem_orb,show v-a=(x-a)-(x-v) by abel]
      exact e
    have both := all v vo hv
    rcases mem_union.mp both with u|u
    · exact mem_union_left _ (mem_fill.mpr ⟨v,u,vx⟩)
    · exact mem_union_right _ (mem_fill.mpr ⟨v,u,vx⟩)
  have join : T ∪ orb H a ⊆ fill H (A ∪ B) :=
    union_subset (fill_mono cost.le _) (orb_sub_fill H ha)
  have count := card_union_add_card_inter T (orb H a)
  rw [orb_size] at count
  have i := (card_le_card sub).trans (card_union_le _ _)
  have j := card_le_card join
  have gap : (fill H (A ∪ B)).card+(fill L X).card+(fill L Y).card <
      T.card+(pts H).card := cost.gap
  omega

#print axioms TripleCover.Sumset.slice_bound
#print axioms TripleCover.Sumset.outside_pair

end
end TripleCover.Sumset
