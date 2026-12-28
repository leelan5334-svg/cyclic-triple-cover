import Composite.EvenCount

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

abbrev parity (m : ℕ) := proj (dvd_mul_right 2 m)

theorem parity_size (r : ZMod 2) : (cell (parity m) univ r).card=m :=
  uniform (onto _) (by rw [ZMod.card,ZMod.card]) r

theorem even_upper (room : 6 ≤ m) (A : Finset (ZMod (2*m))) (large : m+1 ≤ A.card) :
    Covers A := by
  intro t
  by_contra miss
  let f := parity m
  let U := cell f univ (f t)
  let E := A ∩ U
  let O := A \ U
  have size : U.card=m := parity_size _
  have part : O.card+E.card=A.card := card_sdiff_add_card_inter A U
  have left : E ⊆ U := inter_subset_right
  have out (a) (ha : a ∈ O) : f a ≠ f t :=
    fun h => (mem_sdiff.mp ha).2 (mem_cell.mpr ⟨mem_univ _,h⟩)
  have arith : ∀ u v w : ZMod 2, v ≠ u → w ≠ u → u-v-w=u := by decide
  have reflect (a) (ha : a ∈ O) : reflected_set O t a = U \ E := by
    have sub : reflected_set O t a ⊆ U \ E := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨ba,ob⟩ := mem_erase.mp hb
      have parity' : f (t-a-b)=f t := by
        rw [map_sub,map_sub]
        exact arith _ _ _ (out a ha) (out b ob)
      refine mem_sdiff.mpr ⟨mem_cell.mpr ⟨mem_univ _,parity'⟩,?_⟩
      intro e
      exact miss ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp ob).1,t-a-b,(mem_inter.mp e).1,
        ba.symm,fun eq => out a ha ((congrArg f eq).trans parity'),
        fun eq => out b ob ((congrArg f eq).trans parity'),by abel⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [reflection_card ha,card_sdiff_of_subset left]
    omega
  have small : O.card ≤ 2 := by
    by_contra! gt
    have cnt := same_multiple O (show 0 < O.card-2 by omega)
      (fun a ha b hb => reflection_eq ha hb gt.le ((reflect a ha).trans (reflect b hb).symm))
    omega
  have closed (a) (ha : a ∈ E) (b) (hb : b ∈ E) : t-a-b ∈ U := by
    have af : f a=f t := (mem_cell.mp (left ha)).2
    have bf : f b=f t := (mem_cell.mp (left hb)).2
    refine mem_cell.mpr ⟨mem_univ _,?_⟩
    rw [map_sub,map_sub,af,bf]
    exact (by decide : ∀ z : ZMod 2, z-z-z=z) _
  obtain ⟨x,hx,y,hy,z,hz,ne,eq⟩ := almost_full left (by omega) (by omega) closed
  exact miss ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,z,(mem_inter.mp hz).1,
    ne.1,ne.2.1,ne.2.2,eq⟩

theorem even_lower (m : ℕ) [NeZero m] :
    ∃ A : Finset (ZMod (2*m)), A.card+1=m+1 ∧ ¬Covers A := by
  refine ⟨cell (parity m) univ 0,by rw [parity_size],?_⟩
  intro cover
  obtain ⟨t,ht⟩ := onto (dvd_mul_right 2 m) 1
  obtain ⟨a,ha,b,hb,c,hc,_,_,_,eq⟩ := cover t
  have e := congrArg (parity m) eq
  rw [map_add,map_add,(mem_cell.mp ha).2,(mem_cell.mp hb).2,(mem_cell.mp hc).2,add_zero,
    add_zero,show parity m t=1 from ht] at e
  exact zero_ne_one e

theorem even_threshold (m : ℕ) (room : 6 ≤ m) : Threshold (2*m) (m+1) := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨even_upper room,even_lower m⟩

#print axioms TripleCover.Composite.even_upper
#print axioms TripleCover.Composite.even_threshold

end
end TripleCover.Composite
