import TripleCover.Projections

/-! Pass down through the quotients until the missing target first appears
one level farther down. The displacements at this level satisfy Reach. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] {X Y W X' Y' W' : Finset G} {t : G}

def Near (X Y W : Finset G) (t : G) :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ w ∈ W, Reach (t-(x+y+w))

theorem Near.mono (h : Near X Y W t) (a : X ⊆ X') (b : Y ⊆ Y') (c : W ⊆ W') :
    Near X' Y' W' t := by
  obtain ⟨x,hx,y,hy,w,hw,reach⟩ := h
  exact ⟨x,a hx,y,b hy,w,c hw,reach⟩

theorem near_bound [Fintype G] (near : Near X Y W t) (miss : ¬Trio X Y W t) :
    X.card+Y.card+W.card ≤ Fintype.card G + 1 := by
  obtain ⟨x,hx,y,hy,w,hw,reach⟩ := near
  have ne : t-(x+y+w) ≠ 0 := fun e => miss ⟨x,hx,y,hy,w,hw,(sub_eq_zero.mp e).symm⟩
  have h := packing reach hx hy hw rfl
    (fun a ha b hb c hc eq => (miss ⟨a,ha,b,hb,c,hc,eq⟩).elim)
  rwa [ite_eq_right ne,add_zero] at h

theorem image_proj_id {n : ℕ} (A : Finset (ZMod n)) :
    A.image (proj (dvd_refl n)) = A := by
  ext x
  simp

theorem image_proj_comp {d m n : ℕ} (hm : d ∣ m) (hn : m ∣ n) (A : Finset (ZMod n)) :
    (A.image (proj hn)).image (proj hm) = A.image (proj (hm.trans hn)) := by
  rw [image_image]
  exact image_congr fun a _ => proj_comp _ _ a

theorem first_gap {k : ℕ} {X Y W : Finset (ZMod (3^k))} {t : ZMod (3^k)}
    (nx : X.Nonempty) (ny : Y.Nonempty) (nw : W.Nonempty) (miss : ¬Trio X Y W t) :
    ∃ (j : ℕ) (h : 3^(j+1) ∣ 3^k),
      Near (X.image (proj h)) (Y.image (proj h)) (W.image (proj h)) (proj h t) ∧
      ¬Trio (X.image (proj h)) (Y.image (proj h)) (W.image (proj h)) (proj h t) := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := nx
    obtain ⟨y,hy⟩ := ny
    obtain ⟨w,hw⟩ := nw
    let : Subsingleton (ZMod (3^0)) := by rw [pow_zero]; infer_instance
    exact (miss ⟨x,hx,y,hy,w,hw,Subsingleton.elim _ _⟩).elim
  | succ k ih =>
    let h := pow_dvd_pow 3 (Nat.le_succ k)
    by_cases has : Trio (X.image (proj h)) (Y.image (proj h)) (W.image (proj h)) (proj h t)
    · obtain ⟨a,ha,b,hb,c,hc,eq⟩ := has
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      refine ⟨k,dvd_refl _,?_⟩
      rw [image_proj_id,image_proj_id,image_proj_id,proj_id]
      refine ⟨⟨x,hx,y,hy,w,hw,reach_third ?_⟩,miss⟩
      rw [map_sub,map_add,map_add,sub_eq_zero]
      exact eq.symm
    · obtain ⟨j,d,near,bad⟩ := ih (nx.image _) (ny.image _) (nw.image _) has
      rw [image_proj_comp,image_proj_comp,image_proj_comp,proj_comp] at near bad
      exact ⟨j,d.trans h,near,bad⟩

#print axioms TripleCover.near_bound
#print axioms TripleCover.first_gap
end
end TripleCover
