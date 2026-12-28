import Composite.Critical
import AllCritical.Tight

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
open Sumset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {X Y W S : Finset G} {H : AddSubgroup G} {σ : ℕ} {u t : G}

theorem fill_subset (sub : X ⊆ fill H Y) : fill H X ⊆ fill H Y := by
  have e : fill H X ⊆ fill H (fill H Y) := Finset.add_subset_add_right sub
  rwa [fill_eq (per_fill H Y)] at e

theorem fills_equal (sub : X ⊆ Y) (back : Y ⊆ fill H X) : fill H X = fill H Y :=
  Subset.antisymm (Finset.add_subset_add_right sub) (fill_subset back)

namespace Tight

theorem first_equal (h : Tight X Y W t H σ) (large : 2 ≤ σ) (yx : Y ⊆ X)
    (miss : ¬∃ x ∈ X, ∃ y ∈ X, ∃ w ∈ W, x ≠ y ∧ x+y+w=t) :
    fill H X=fill H Y := by
  symm
  apply fills_equal yx
  intro a ha
  by_contra out
  obtain ⟨x,hx,w,hw,e⟩ := h.swap.outside out
  have es : x+a+w=t := by rwa [add_right_comm]
  have fit (v) (hv : v ∈ W ∩ orb H w) : t-a-v ∈ orb H x :=
    block_fits es (orb_self H a) (mem_inter.mp hv).2
  obtain ⟨i,hi,j,hj,ne,eq⟩ := two_different
    (show X ∩ orb H x ⊆ orb H x from inter_subset_right) fit
    (by have := h.swap.room hx hw; omega)
  exact miss ⟨i,(mem_inter.mp hi).1,a,ha,j,(mem_inter.mp hj).1,ne,eq⟩

theorem first_via_full (h : Tight X Y W t H σ) (yx : Y ⊆ X)
    (miss : ¬Trio X X W t) : fill H X=fill H Y := by
  have alt : ¬Trio X W X t := by rwa [trio_iff,add_right_comm,← trio_iff]
  exact (fills_equal yx (h.swap.contains alt)).symm

theorem equal_index (h : Tight X Y W t H σ) {D : ℕ}
    (bound : IndexBound (Fintype.card G) D)
    (e₁ : fill H X=fill H Y) (e₂ : fill H Y=fill H W) : σ ≤ D := by
  have total := h.total
  rw [← e₂,← e₁] at total
  have ts : 3*(fill H X).card=Fintype.card G+(pts H).card := by omega
  rw [fill_count,quotient_size H,← Nat.add_one_mul,← Nat.mul_assoc] at ts
  have := Nat.eq_of_mul_eq_mul_right (pts_pos H) ts
  exact h.upper.trans (bound _ _ (quotient_size H) (by omega))

theorem smaller_image (h : Tight X Y W t H σ)
    (yx : Y ⊆ X) (ne : fill H X ≠ fill H Y)
    (e₂ : fill H Y=fill H W) : 3*(fill H Y).card ≤ Fintype.card G := by
  have strict : (fill H Y).card < (fill H X).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.add_subset_add_right yx,Ne.symm ne⟩)
  have jump := count_jump (divides_card (per_fill H Y)) (divides_card (per_fill H X)) strict
  have total := h.total
  rw [← e₂] at total
  omega

theorem indices (h : Tight X Y W t H σ) :
    ∃ m a b c : ℕ, 1 < m ∧ Fintype.card G=m*(pts H).card ∧
      (fill H X).card=a*(pts H).card ∧ (fill H Y).card=b*(pts H).card ∧
      (fill H W).card=c*(pts H).card ∧ a+b+c=m+1 := by
  let m := Fintype.card (G ⧸ H)
  have eq : Fintype.card G=m*(pts H).card := quotient_size H
  have more : 1 < m := by
    have lt := h.proper
    rw [eq] at lt
    exact Nat.lt_of_mul_lt_mul_right (by rwa [one_mul])
  obtain ⟨a,ha⟩ := divides_card (per_fill H X)
  obtain ⟨b,hb⟩ := divides_card (per_fill H Y)
  obtain ⟨c,hc⟩ := divides_card (per_fill H W)
  rw [Nat.mul_comm] at ha hb hc
  refine ⟨m,a,b,c,more,eq,ha,hb,hc,?_⟩
  have count := h.total
  rw [ha,hb,hc,eq] at count
  apply Nat.eq_of_mul_eq_mul_right (pts_pos H)
  rwa [Nat.add_mul,Nat.add_mul,Nat.add_one_mul]

end Tight

#print axioms TripleCover.Full.Tight.first_equal
#print axioms TripleCover.Full.Tight.equal_index
#print axioms TripleCover.Full.Tight.indices

end
end TripleCover.Full
