import Composite.KTrios

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

omit [Fintype G] in
theorem locked {X Y U : Finset G} {t : G} (inj : ∀ {x y : G}, x+x=y+y → x=y) (a : G)
    (sub : X ⊆ U) (fits : ∀ y ∈ Y, t-a-y ∈ U)
    (big : U.card+3 ≤ X.card+Y.card)
    (no : ∀ x ∈ X, ∀ y ∈ Y, x+y+a=t → ¬Different x y a) :
    a ∈ X ∧ a ∈ Y ∧ t-a-a ∈ Y ∧ t-a-a ≠ a ∧
      X.card+Y.card=U.card+3 ∧ ∀ c ∈ U, c ∉ X → t-a-c ∈ Y := by
  let P := choices X Y (t-a)
  let r := t-a-a
  have count : 3 ≤ P.card := by
    have := choice_count sub fits
    unfold P
    omega
  have small : ((P.erase a).erase r).card ≤ 1 := by
    by_contra! gt
    obtain ⟨b,hb,ne⟩ := avoid_double inj gt (t-a)
    obtain ⟨nr,hm⟩ := mem_erase.mp hb
    obtain ⟨na,hp⟩ := mem_erase.mp hm
    obtain ⟨bx,cy⟩ := mem_choices.mp hp
    refine no b bx _ cy (by abel) ⟨?_,na,?_⟩
    · intro eq
      exact ne (by nth_rw 2 [eq]; abel)
    · intro eq
      exact nr (by unfold r; rw [sub_eq_iff_eq_add.mp eq]; abel)
  have c₁ : P.card-1 ≤ (P.erase a).card := pred_card_le_card_erase
  have c₂ : (P.erase a).card-1 ≤ ((P.erase a).erase r).card := pred_card_le_card_erase
  have pa : a ∈ P := by
    by_contra bad
    rw [erase_eq_of_notMem bad] at c₂ small
    omega
  have pr : r ∈ P.erase a := by
    by_contra bad
    rw [erase_eq_of_notMem bad] at small
    omega
  have ax := (mem_choices.mp pa).1
  have ry := (mem_choices.mp pa).2
  have ay : a ∈ Y := by
    have e := (mem_choices.mp (mem_of_mem_erase pr)).2
    rwa [show t-a-r=a by unfold r; abel] at e
  let U' := X ∪ Y.image (t-a-·)
  have incl : U' ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact sub h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact fits y hy
  have card : U'.card + P.card = X.card+Y.card := by
    have := card_union_add_card_inter X (Y.image (t-a-·))
    rwa [card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)] at this
  have le := card_le_card incl
  have eq := eq_of_subset_of_card_le incl (by omega)
  refine ⟨ax,ay,ry,(mem_erase.mp pr).1,by omega,?_⟩
  intro c hc out
  have hc' : c ∈ U' := by rwa [eq]
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ((mem_union.mp hc').resolve_left out)
  rwa [sub_sub_cancel]

#print axioms TripleCover.Sumset.locked

end
end TripleCover.Sumset
