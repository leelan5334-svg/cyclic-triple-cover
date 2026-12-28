import Composite.KTrios
import Composite.ReflectLift

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
open Sumset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {X Y W S : Finset G} {H : AddSubgroup G} {σ : ℕ} {u t : G}

/-- A missing sum for three sets whose total size exceeds the order of G. -/
structure Tight (X Y W : Finset G) (t : G) (H : AddSubgroup G) (σ : ℕ) : Prop where
  nx : X.Nonempty
  ny : Y.Nonempty
  nw : W.Nonempty
  miss : ¬Trio X Y W t
  size : X.card+Y.card+W.card=Fintype.card G+σ
  pos : 0 < σ
  period : H=per (X+Y+W)

namespace Tight

theorem make (nx : X.Nonempty) (ny : Y.Nonempty) (nw : W.Nonempty) (miss : ¬Trio X Y W t)
    (big : Fintype.card G < X.card+Y.card+W.card) :
    ∃ H σ, Tight X Y W t H σ :=
  ⟨_,X.card+Y.card+W.card-Fintype.card G,nx,ny,nw,miss,by omega,by omega,rfl⟩

theorem swap (h : Tight X Y W t H σ) : Tight X W Y t H σ := by
  refine ⟨h.nx,h.nw,h.ny,?_,?_,h.pos,?_⟩
  · rw [trio_iff,add_right_comm,← trio_iff]
    exact h.miss
  · rw [Nat.add_right_comm,h.size]
  · rw [add_right_comm,h.period]

theorem total (h : Tight X Y W t H σ) :
    (fill H X).card+(fill H Y).card+(fill H W).card=Fintype.card G+(pts H).card :=
  saturated_count h.period h.nx h.ny h.miss (by rw [h.size]; exact Nat.lt_add_of_pos_right h.pos)

theorem upper (h : Tight X Y W t H σ) : σ ≤ (pts H).card := by
  have := card_le_card (subset_fill X H)
  have := card_le_card (subset_fill Y H)
  have := card_le_card (subset_fill W H)
  have := h.size
  have := h.total
  omega

theorem proper (h : Tight X Y W t H σ) : (pts H).card < Fintype.card G := by
  obtain ⟨u,hu⟩ := (h.nx.add h.ny).add h.nw
  have sub := whole_orb h.period.le hu
  have not := h.miss
  rw [trio_iff] at not
  have v := card_le_univ (insert t (X+Y+W))
  rw [card_insert_of_notMem not] at v
  have e := card_le_card sub
  rw [orb_size] at e
  omega

theorem filled_miss (h : Tight X Y W t H σ) : ¬Trio (fill H X) (fill H Y) (fill H W) t := by
  rw [trio_iff,fill_three h.period,← trio_iff]
  exact h.miss

theorem outside (h : Tight X Y W t H σ) (out : u ∉ fill H W) :
    ∃ x ∈ fill H X, ∃ y ∈ fill H Y, x+y+u=t := by
  have sh := filled_sum h.period h.nx h.ny
  have tot := h.total
  obtain ⟨x,hx,y,hy,z,hz,eq⟩ := card_forces_trio (X:=fill H X) (Y:=fill H Y)
    (W:=insert u (fill H W)) (t:=t) (by rw [card_insert_of_notMem out]; omega)
  rcases mem_insert.mp hz with rfl|old
  · exact ⟨x,hx,y,hy,eq⟩
  · exact (h.filled_miss ⟨x,hx,y,hy,z,old,eq⟩).elim

theorem room (h : Tight X Y W t H σ) {x y : G} (hx : x ∈ fill H X) (hy : y ∈ fill H Y) :
    (orb H x).card+σ ≤ (X ∩ orb H x).card+(Y ∩ orb H y).card := by
  have := h.total
  have := h.size
  have := block_room hx
  have := block_room hy
  have := card_le_card (subset_fill W H)
  rw [orb_size]
  omega

theorem lift_out (h : Tight X Y W t H σ) (out : u ∉ fill H W) :
    ∃ x ∈ X, ∃ y ∈ Y, x+y+u=t := by
  obtain ⟨x,hx,y,hy,e⟩ := h.outside out
  have es : x+u+y=t := by rwa [add_right_comm]
  have fit (v) (hv : v ∈ Y ∩ orb H y) : t-u-v ∈ orb H x :=
    block_fits es (orb_self H u) (mem_inter.mp hv).2
  obtain ⟨a,ha,b,hb,r⟩ := pair_exists (show X ∩ orb H x ⊆ orb H x from inter_subset_right)
    fit (by have := h.pos; have := h.room hx hy; omega)
  exact ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,by rw [r]; abel⟩

theorem contains (h : Tight X Y W t H σ) (miss : ¬Trio X Y S t) : S ⊆ fill H W := by
  intro u hu
  by_contra out
  obtain ⟨x,hx,y,hy,eq⟩ := h.lift_out out
  exact miss ⟨x,hx,y,hy,u,hu,eq⟩

theorem contains_separate (h : Tight X Y W t H σ) (inj : ∀ {x y : G}, x+x=y+y → x=y)
    (large : 4 ≤ σ) (miss : ¬DistinctTrio X Y S t) : S ⊆ fill H W := by
  intro u hu
  by_contra out
  obtain ⟨x,hx,y,hy,e⟩ := h.outside out
  have es : x+u+y=t := by rwa [add_right_comm]
  have fit (v) (hv : v ∈ Y ∩ orb H y) : t-u-v ∈ orb H x :=
    block_fits es (orb_self H u) (mem_inter.mp hv).2
  obtain ⟨a,ha,b,hb,ne,r⟩ := avoid_three inj u
    (show X ∩ orb H x ⊆ orb H x from inter_subset_right) fit (by have := h.room hx hy; omega)
  exact miss ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,u,hu,ne,r⟩

end Tight

#print axioms TripleCover.Full.Tight.outside
#print axioms TripleCover.Full.Tight.contains
#print axioms TripleCover.Full.Tight.contains_separate

end
end TripleCover.Full
