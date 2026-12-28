import TripleCover.Three

/-! Exceptional projected diagonals inject into the two nonzero elements
of the kernel. Removing at most one leaves a unique representation. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q] {A : Finset (ZMod (3*q))} {t : ZMod (3*q)}

def diag (A : Finset (ZMod (3*q))) (t : ZMod (3*q)) :=
  (layer A 3).filter fun w => w+w+w=down q t

theorem at_most_two (miss : ¬Represents A t) : (diag A t).card ≤ 2 := by
  let lift : ZMod q → ZMod (3*q) := fun w => (down_sur q w).choose
  have section_eq (w : ZMod q) : down q (lift w) = w := (down_sur q w).choose_spec
  let tag := fun w => 3*lift w-t
  have inj : Function.Injective tag := by
    intro v w e
    have eq : 3*lift v=3*lift w := sub_left_inj.mp e
    rwa [three_eq,section_eq,section_eq] at eq
  let K := cell (down q) univ 0
  have sub : (diag A t).image tag ⊆ K.erase 0 := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨full,eq⟩ := mem_filter.mp hw
    refine mem_erase.mpr ⟨?_,mem_cell.mpr ⟨mem_univ _,?_⟩⟩
    · intro h
      have e : 3*lift w=t := sub_eq_zero.mp h
      obtain ⟨b,c,hb,hc,ab,ac,bc,es⟩ := sum_full (lift w)
      exact miss ⟨lift w,full_lift full (section_eq w),b,full_lift full (hb.trans (section_eq w)),
        c,full_lift full (hc.trans (section_eq w)),ab,ac,bc,es.trans e⟩
    · unfold tag
      rw [show 3*lift w=lift w+lift w+lift w by ring,map_sub,map_add,map_add,section_eq,eq,sub_self]
  have hz : 0 ∈ K := mem_cell.mpr ⟨mem_univ _,map_zero _⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hz,card_image_of_injective _ inj,show K.card=3 from all_three _] at h
  exact h

theorem no_projected_sum (odd : Odd q) (miss : ¬Represents A t) (large : q+4 ≤ A.card) :
    ¬Trio (layer A 1) (layer A 2) (layer A 3) (down q t) := by
  rintro ⟨x,hx,y,hy,w,hw,eq⟩
  obtain ⟨ex,ey⟩ := forced_diagonal odd miss hx hy hw eq
  subst w
  subst y
  have mem : x ∈ diag A t := mem_filter.mpr ⟨hw,eq⟩
  let C := layer A 3 \ (diag A t).erase x
  have hc : x ∈ C := mem_sdiff.mpr ⟨hw,notMem_erase _ _⟩
  have thin : ∀ a ∈ layer A 1, ∀ b ∈ layer A 2, ∀ c ∈ C, a+b+c=down q t →
      a=x ∧ b=x ∧ c=x := by
    intro a ha b hb c h eq'
    obtain ⟨hc₁,hc₂⟩ := mem_sdiff.mp h
    obtain ⟨e₁,e₂⟩ := forced_diagonal odd miss ha hb hc₁ eq'
    have e : c=x := by
      by_contra ne
      exact hc₂ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hc₁,by rwa [e₁,e₂] at eq'⟩⟩)
    exact ⟨e₁.trans e,e₂.trans e,e⟩
  have bound := packing (reach_zero q) hx hy hc (by rw [eq,sub_self]) thin
  rw [ZMod.card,ite_eq_left rfl] at bound
  have size : (layer A 3).card ≤ C.card+((diag A t).erase x).card := card_le_card_sdiff_add_card
  rw [card_erase_of_mem mem] at size
  have := at_most_two miss
  have := level_count A
  omega

#print axioms TripleCover.at_most_two
#print axioms TripleCover.no_projected_sum
end
end TripleCover
