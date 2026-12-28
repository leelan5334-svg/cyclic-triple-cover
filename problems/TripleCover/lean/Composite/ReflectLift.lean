import Composite.Orbits

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

variable {X Y W U : Finset G} {t : G} {k : ℕ}

omit [Fintype G] in
theorem three_spare (inj : ∀ {x y : G}, x+x=y+y → x=y)
    (pad : 2 ≤ k) (good : Clear G ∨ 3 ≤ k)
    (sub : X ⊆ U) (yx : Y ⊆ X) (ny : Y.Nonempty)
    (closed : ∀ a ∈ Y, ∀ b ∈ Y, t-a-b ∈ U)
    (big : U.card+k+1 ≤ X.card+Y.card) :
    DistinctTrio X Y Y t := by
  by_contra bad
  have bound (a) (ha : a ∈ Y) :=
    locked inj a sub (closed a ha) (by omega) (fun x hx y hy eq ne =>
      bad ⟨x,hx,y,hy,a,ha,ne,eq⟩)
  obtain ⟨a,ha⟩ := ny
  have sum := (bound a ha).2.2.2.2.1
  have ok : Clear G := good.resolve_right (by omega)
  have dis : Disjoint Y (U \ X) :=
    disjoint_left.mpr fun _ hy hc => (mem_sdiff.mp hc).2 (yx hy)
  have counts : Y.card=(U \ X).card+3 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  refine reflect_impossible ok Y (U \ X) (t:=t) ⟨a,ha⟩ dis counts ?_ ?_
  · intro v hv
    have e := (bound v hv).2.2
    exact ⟨e.1,e.2.1⟩
  · intro v hv c hc
    obtain ⟨l,r⟩ := mem_sdiff.mp hc
    exact (bound v hv).2.2.2.2.2 c l r

omit [Fintype G] in
theorem two_different (sub : X ⊆ U) (fits : ∀ w ∈ W, t-a-w ∈ U)
    (big : U.card+2 ≤ X.card+W.card) : ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ x+a+w=t := by
  have count := choice_count sub fits
  obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset G).card < (choices X W (t-a)).card by rw [card_singleton]; omega)
  obtain ⟨h₁,h₂⟩ := mem_choices.mp hx
  exact ⟨x,h₁,t-a-x,h₂,mt mem_singleton.mpr ne,by abel⟩

theorem lift_xxw (small : (fill H X).card+(fill H W).card+2 ≤ (pts H).card+X.card+W.card)
    (prod : Trio (fill H X) (fill H X) (fill H W) t) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ w ∈ W, x ≠ y ∧ x+y+w=t := by
  obtain ⟨x,hx,y,hy,w,hw,eq⟩ := prod
  obtain ⟨a,ha⟩ := block_mem hy
  have big : (orb H x).card+2 ≤ (X ∩ orb H x).card+(W ∩ orb H w).card := by
    rw [orb_size]
    have := block_room hx
    have := block_room hw
    omega
  obtain ⟨i,hi,j,hj,ne,es⟩ := two_different (inter_subset_right (s₁:=X) (s₂:=orb H x))
    (fun _ h => block_fits eq (mem_inter.mp ha).2 (mem_inter.mp h).2) big
  exact ⟨i,(mem_inter.mp hi).1,a,(mem_inter.mp ha).1,j,(mem_inter.mp hj).1,ne,es⟩

theorem lift_xyy (inj : ∀ {x y : G}, x+x=y+y → x=y) (pad : 2 ≤ k) (good : Clear G ∨ 3 ≤ k)
    (yx : Y ⊆ X)
    (small : (fill H X).card+(fill H Y).card+k+1 ≤ (pts H).card+X.card+Y.card)
    (prod : Trio (fill H X) (fill H Y) (fill H Y) t) :
    DistinctTrio X Y Y t := by
  obtain ⟨x,hx,y,hy,w,hw,eq⟩ := prod
  obtain ⟨a,ha⟩ := block_mem hy
  have big : (orb H x).card+k+1 ≤ (X ∩ orb H x).card+(Y ∩ orb H w).card := by
    rw [orb_size]
    have := block_room hx
    have := block_room hw
    omega
  have fit (b) (hb : b ∈ Y ∩ orb H w) : t-a-b ∈ orb H x :=
    block_fits eq (mem_inter.mp ha).2 (mem_inter.mp hb).2
  by_contra bad
  obtain ⟨a₁,a₂,_⟩ := locked inj a (show X ∩ orb H x ⊆ orb H x from inter_subset_right)
    fit (by omega) (fun i hi j hj es ne =>
      bad ⟨i,(mem_inter.mp hi).1,j,(mem_inter.mp hj).1,a,(mem_inter.mp ha).1,ne,es⟩)
  have ox := same_orb (mem_inter.mp a₁).2
  have oy := same_orb (mem_inter.mp ha).2
  have ow := same_orb (mem_inter.mp a₂).2
  have stay (v) (hv : v ∈ Y ∩ orb H w) (u) (hu : u ∈ Y ∩ orb H w) : t-v-u ∈ orb H x := by
    exact block_fits eq (by rw [← oy,ow]; exact (mem_inter.mp hv).2) (mem_inter.mp hu).2
  have sub : Y ∩ orb H w ⊆ X ∩ orb H x := by
    rw [← ow,ox]
    exact inter_subset_inter_right yx
  obtain ⟨i,hi,j,hj,c,hc,ne,es⟩ := three_spare inj pad good inter_subset_right sub
    ⟨a,a₂⟩ stay big
  exact bad ⟨i,(mem_inter.mp hi).1,j,(mem_inter.mp hj).1,c,(mem_inter.mp hc).1,ne,es⟩

#print axioms TripleCover.Sumset.three_spare
#print axioms TripleCover.Sumset.lift_xyy

end
end TripleCover.Sumset
