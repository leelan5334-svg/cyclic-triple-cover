import Composite.Quotient

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

/- The proof follows the convergent method of Matt DeVos, arXiv:1303.3539.
We minimize a period of a witness. We do not need to pass to a quotient
in the induction, because a smallest counterexample already works. -/

def Adequate (A B : Finset G) : Prop :=
  A.card + B.card ≤ (A+B).card + (pts (per (A+B))).card

def Earlier (A B : Finset G) : Prop :=
  ∀ X Y : Finset G, X.Nonempty → Y.Nonempty →
    ((X+Y).card < (A+B).card ∨ (X+Y).card = (A+B).card ∧ X.card < A.card) → Adequate X Y

structure Candidate (A B C : Finset G) (H : AddSubgroup G) : Prop where
  ne : C.Nonempty
  sub : C ⊆ A+B
  periodic : H ≤ per C
  budget : (A ∩ B).card + (fill H (A ∪ B)).card ≤ C.card + (pts H).card

structure Best (A B C : Finset G) (H : AddSubgroup G) : Prop extends Candidate A B C H where
  best : ∀ D L, Candidate A B D L → (pts H).card ≤ (pts L).card

theorem minimum_period (h : Candidate A B C H) : ∃ D L, Best A B D L := by
  let sizes := (range (Fintype.card G+1)).filter fun n =>
    ∃ D L, Candidate A B D L ∧ (pts L).card=n
  have mem {D L} (c : Candidate A B D L) : (pts L).card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),D,L,c,rfl⟩
  have ne : sizes.Nonempty := ⟨_,mem h⟩
  obtain ⟨D,L,ok,eq⟩ := (mem_filter.mp (min'_mem sizes ne)).2
  exact ⟨D,L,ok,fun _ _ c => eq.le.trans (min'_le sizes _ (mem c))⟩

theorem Candidate.concludes (h : Candidate A B C H) (le : H ≤ per (A+B)) : Adequate A B := by
  have := card_le_card (pts_mono le)
  have := card_le_card h.sub
  have := card_le_card (subset_fill (A ∪ B) H)
  have := h.budget
  have := card_union_add_card_inter A B
  unfold Adequate
  omega

theorem earlier_shift (h : Earlier A B) (v : G) : Earlier A (B+{v}) := by
  intro X Y hx hy e
  rw [← add_assoc,card_add_singleton] at e
  exact h X Y hx hy e

theorem bad_shift (bad : ¬Adequate A B) (v : G) : ¬Adequate A (B+{v}) := by
  unfold Adequate
  rwa [← add_assoc,card_add_singleton,card_add_singleton,per_shift]

theorem find_shift (na : A.Nonempty) (bad : ¬Adequate A B) :
    ∃ v : G, (A ∩ (B+{v})).Nonempty ∧ (A ∩ (B+{v})).card < A.card := by
  obtain ⟨a,ha⟩ := na
  have many : (orb (per (A+B)) a).card < A.card := by
    rw [orb_size]
    have := sum_second (show A.Nonempty from ⟨a,ha⟩) B
    unfold Adequate at bad
    omega
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card many
  have nper : x-a ∉ per B := by
    intro h
    apply out
    rw [mem_orb,add_comm A B]
    exact per_add B A h
  rw [period_iff] at nper
  push Not at nper
  obtain ⟨b,hb,miss⟩ := nper
  refine ⟨a-b,⟨a,mem_inter.mpr ⟨ha,mem_add.mpr ⟨b,hb,a-b,mem_singleton_self _,by abel⟩⟩⟩,?_⟩
  apply card_lt_card
  refine ⟨inter_subset_left,?_⟩
  intro incl
  obtain ⟨y,hy,c,hc,e⟩ := mem_add.mp (mem_inter.mp (incl hx)).2
  rw [mem_singleton] at hc
  subst c
  apply miss
  rwa [← e,show b+(y+(a-b)-a)=y by abel]

omit [Fintype G] in
theorem union_inter_sum (A B : Finset G) : (A ∩ B)+(A ∪ B) ⊆ A+B := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  obtain ⟨l,r⟩ := mem_inter.mp ha
  rcases mem_union.mp hb with bl|br
  · exact mem_add.mpr ⟨b,bl,a,r,add_comm _ _⟩
  · exact mem_add.mpr ⟨a,l,b,br,rfl⟩

theorem initial_candidate (prev : Earlier A B) (meet : (A ∩ B).Nonempty)
    (lt : (A ∩ B).card < A.card) : ∃ C H, Best A B C H := by
  let C := (A ∩ B)+(A ∪ B)
  let H := per C
  have eq : (A ∩ B)+fill H (A ∪ B)=C := add_filled (le_refl _)
  have ne : (A ∪ B).Nonempty := meet.mono (inter_subset_left.trans subset_union_left)
  have earlier := prev _ _ meet (ne.mono (subset_fill _ H)) (by
    rw [eq]
    have sz : C.card ≤ (A+B).card := card_le_card (union_inter_sum A B)
    omega)
  unfold Adequate at earlier
  rw [eq] at earlier
  exact minimum_period (C:=C) (H:=H) ⟨meet.add ne,union_inter_sum A B,le_rfl,earlier⟩

#print axioms TripleCover.Sumset.initial_candidate

end
end TripleCover.Sumset
