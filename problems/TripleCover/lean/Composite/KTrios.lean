import Composite.Kneser
import TripleCover.Collisions

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

variable {X Y W : Finset G} {t : G} {h : ℕ}

omit [Fintype G] in
theorem trio_iff : Trio X Y W t ↔ t ∈ X+Y+W := by
  constructor
  · rintro ⟨x,hx,y,hy,w,hw,rfl⟩
    exact mem_add.mpr ⟨x+y,mem_add.mpr ⟨x,hx,y,hy,rfl⟩,w,hw,rfl⟩
  · intro ht
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
    exact ⟨x,hx,y,hy,w,hw,rfl⟩

theorem fill_three (hp : H=per (X+Y+W)) :
    fill H X+fill H Y+fill H W=X+Y+W := by
  calc
    _ = X+Y+W+(pts H+pts H+pts H) := by unfold fill; ac_rfl
    _ = X+Y+W := by
      rw [← add_assoc,← add_assoc]
      have e : X+Y+W+pts H=X+Y+W := fill_eq hp.le
      rw [e,e,e]

theorem filled_sum (hp : H=per (X+Y+W)) (nx : X.Nonempty) (ny : Y.Nonempty) :
    (fill H X).card+(fill H Y).card ≤ (fill H X+fill H Y).card+(pts H).card := by
  have h := weak_kneser (nx.mono (subset_fill _ H)) (ny.mono (subset_fill _ H))
  have le := per_add (fill H X+fill H Y) (fill H W)
  rw [fill_three hp,← hp] at le
  exact h.trans (Nat.add_le_add_left (card_le_card (pts_mono le)) _)

theorem card_forces_trio (large : Fintype.card G < (X+Y).card+W.card) : Trio X Y W t := by
  obtain ⟨a,ha,b,hb,eq⟩ := pair_exists (t:=t) (subset_univ (X+Y))
    (Y:=W) (fun _ _ => mem_univ _) (by rwa [card_univ])
  exact trio_iff.mpr (mem_add.mpr ⟨a,ha,b,hb,eq⟩)

theorem filled_limit (hp : H=per (X+Y+W)) (nx : X.Nonempty) (ny : Y.Nonempty)
    (miss : ¬Trio X Y W t) :
    (fill H X).card+(fill H Y).card+(fill H W).card ≤ Fintype.card G+(pts H).card := by
  have low := filled_sum hp nx ny
  by_contra! bad
  have h := card_forces_trio (X:=fill H X) (Y:=fill H Y) (W:=fill H W)
    (t:=t) (by omega)
  rw [trio_iff,fill_three hp] at h
  exact miss (trio_iff.mpr h)

theorem per_fill (H : AddSubgroup G) (S : Finset G) : H ≤ per (fill H S) := by
  intro u hu x hx
  obtain ⟨a,ha,e⟩ := mem_fill.mp hx
  exact mem_fill.mpr ⟨a,ha,by rw [add_sub_right_comm]; exact H.add_mem e hu⟩

theorem saturated_count (hp : H=per (X+Y+W)) (nx : X.Nonempty) (ny : Y.Nonempty)
    (miss : ¬Trio X Y W t) (big : Fintype.card G < X.card+Y.card+W.card) :
    (fill H X).card+(fill H Y).card+(fill H W).card = Fintype.card G+(pts H).card := by
  have sizes : Fintype.card G < (fill H X).card+(fill H Y).card+(fill H W).card :=
    big.trans_le (Nat.add_le_add (Nat.add_le_add (card_le_card (subset_fill _ _))
      (card_le_card (subset_fill _ _))) (card_le_card (subset_fill _ _)))
  have dv : (pts H).card ∣ Fintype.card G := by
    rw [quotient_size H]
    exact dvd_mul_left _ _
  exact le_antisymm (filled_limit hp nx ny miss) (count_jump dv
    (dvd_add (dvd_add (divides_card (per_fill _ _)) (divides_card (per_fill _ _)))
      (divides_card (per_fill _ _))) sizes)

theorem expand_last (hp : H=per (X+Y+W)) (nx : X.Nonempty) (ny : Y.Nonempty)
    (total : (fill H X).card+(fill H Y).card+(fill H W).card = Fintype.card G+(pts H).card)
    (more : (fill H W).card < (fill H Y).card) (t : G) :
    Trio (fill H X) (fill H Y) (fill H Y) t :=
  card_forces_trio (by have := filled_sum hp nx ny; omega)

theorem expand_middle (hp : H=per (X+Y+W)) (nx : X.Nonempty) (nw : W.Nonempty)
    (total : (fill H X).card+(fill H Y).card+(fill H W).card = Fintype.card G+(pts H).card)
    (more : (fill H Y).card < (fill H X).card) (t : G) :
    Trio (fill H X) (fill H X) (fill H W) t := by
  have d := filled_sum (show H=per (X+W+Y) by rwa [add_right_comm]) nx nw
  have h := card_forces_trio (X:=fill H X) (Y:=fill H W) (W:=fill H X) (t:=t) (by omega)
  rwa [trio_iff,add_right_comm,← trio_iff] at h

theorem block_room (hx : x ∈ fill H X) :
    (pts H).card+X.card ≤ (fill H X).card+(X ∩ orb H x).card := by
  have sub : X ∪ orb H x ⊆ fill H X := union_subset (subset_fill _ _) (whole_orb (per_fill _ _) hx)
  have e := card_union_add_card_inter X (orb H x)
  rw [orb_size] at e
  have := card_le_card sub
  omega

theorem block_mem (hx : x ∈ fill H X) : (X ∩ orb H x).Nonempty := by
  obtain ⟨a,ha,q⟩ := mem_fill.mp hx
  exact ⟨a,mem_inter.mpr ⟨ha,mem_orb.mpr (by simpa using H.neg_mem q)⟩⟩

theorem block_fits {y w v u : G} (eq : x+y+w=t) (hv : v ∈ orb H y) (hu : u ∈ orb H w) :
    t-v-u ∈ orb H x := by
  rw [mem_orb,← eq,show x+y+w-v-u-x= -((v-y)+(u-w)) by abel]
  exact H.neg_mem (H.add_mem (mem_orb.mp hv) (mem_orb.mp hu))

#print axioms TripleCover.Sumset.saturated_count
#print axioms TripleCover.Sumset.expand_middle
#print axioms TripleCover.Sumset.expand_last

end
end TripleCover.Sumset
