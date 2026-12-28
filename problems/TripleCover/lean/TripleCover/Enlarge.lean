import TripleCover.Reduction
import TripleCover.Collisions

/-! At the first gap the three images have total size exactly one more
than the quotient. Two levels together have few enough holes to lift
a projected representation with pairwise distinct entries. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
variable {f : G →+ K} {h : ℕ} {X Y W : Finset G} {t : G}

theorem total_holes (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (large : Fintype.card G+4 ≤ X.card+Y.card+W.card)
    (near : Near (X.image f) (Y.image f) (W.image f) (f t))
    (miss : ¬Trio (X.image f) (Y.image f) (W.image f) (f t)) :
    (X.image f).card+(Y.image f).card+(W.image f).card=Fintype.card K+1 ∧
    loss f h X+loss f h Y+loss f h W+4 ≤ h := by
  have eq₁ := loss_id sur size X
  have eq₂ := loss_id sur size Y
  have eq₃ := loss_id sur size W
  have le := near_bound near miss
  have strict : Fintype.card K < (X.image f).card+(Y.image f).card+(W.image f).card := by
    by_contra! bad
    have b := Nat.mul_le_mul_right h bad
    rw [Nat.add_mul,Nat.add_mul] at b
    omega
  have eq : (X.image f).card+(Y.image f).card+(W.image f).card=Fintype.card K+1 := by omega
  have e := congrArg (· * h) eq
  simp only [Nat.add_mul,one_mul] at e
  exact ⟨eq,by omega⟩

theorem lift_distinct (inj : ∀ {x y : G}, x+x=y+y → x=y)
    (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (small : loss f h X+loss f h W+4 ≤ h)
    (has : Trio (X.image f) (Y.image f) (W.image f) (f t)) :
    DistinctTrio X Y W t := by
  obtain ⟨i,hi,j,hj,k,hk,eq⟩ := has
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  have sub : cell f X i ⊆ cell f univ i := fun _ hx => mem_cell.mpr ⟨mem_univ _,(mem_cell.mp hx).2⟩
  have fit (w) (hw : w ∈ cell f W k) : t-a-w ∈ cell f univ i := by
    refine mem_cell.mpr ⟨mem_univ _,?_⟩
    rw [map_sub,map_sub,(mem_cell.mp hw).2,← eq]
    abel
  have big : (cell f univ i).card + 4 ≤ (cell f X i).card + (cell f W k).card := by
    rw [uniform sur size]
    have := enough sur size hi
    have := enough sur size hk
    omega
  obtain ⟨x,hx,w,hw,⟨xw,xa,wa⟩,e⟩ := avoid_three inj a sub fit big
  exact ⟨x,(mem_cell.mp hx).1,a,ha,w,(mem_cell.mp hw).1,
    ⟨xa,xw,wa.symm⟩,by rw [← e]; abel⟩

theorem enlarge (inj : ∀ {x y : G}, x+x=y+y → x=y)
    (sur : Function.Surjective f) (size : Fintype.card G=Fintype.card K*h)
    (three : 3 ∣ Fintype.card K)
    (large : Fintype.card G+4 ≤ X.card+Y.card+W.card)
    (yx : Y ⊆ X) (wy : W ⊆ Y)
    (near : Near (X.image f) (Y.image f) (W.image f) (f t))
    (miss : ¬Trio (X.image f) (Y.image f) (W.image f) (f t)) :
    DistinctTrio X X W t ∨ DistinctTrio X Y Y t := by
  obtain ⟨eq,holes⟩ := total_holes sur size large near miss
  have yx' : Y.image f ⊆ X.image f := image_mono f yx
  have wy' : W.image f ⊆ Y.image f := image_mono f wy
  have le := card_le_card yx'
  have le' := card_le_card wy'
  by_cases gt : (Y.image f).card < (X.image f).card
  · left
    apply lift_distinct inj sur size (by omega)
    by_contra no
    have := near_bound (near.mono (Subset.refl _) yx' (Subset.refl _)) no
    omega
  · right
    apply lift_distinct inj sur size (by omega)
    by_contra no
    have := near_bound (near.mono (Subset.refl _) (Subset.refl _) wy') no
    omega

#print axioms TripleCover.total_holes
#print axioms TripleCover.lift_distinct
#print axioms TripleCover.enlarge
end
end TripleCover
