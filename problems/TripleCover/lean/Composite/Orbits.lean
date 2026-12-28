import Composite.Locked

namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}
variable [Fintype G]

/-- No element of order two, three, or five. -/
def Clear (G : Type*) [AddCommGroup G] := ∀ d : G, (120:ℤ) • d=0 → d=0

omit [Fintype G] in
theorem many_points (clear : Clear G) {d : G} (hd : d ≠ 0) (x : G)
    (I : Finset ℤ) (arith : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (i-j) ∣ (120:ℤ))
    (inside : ∀ i ∈ I, x+i • d ∈ S) : I.card ≤ S.card := by
  let f := fun i : ℤ => x+i • d
  have mono : Set.InjOn f (I : Set ℤ) := by
    intro i hi j hj eq
    by_contra ne
    have e : (i-j) • d=0 := by
      rw [sub_smul,sub_eq_zero]
      exact add_left_cancel eq
    obtain ⟨k,hk⟩ := arith i hi j hj ne
    apply hd
    apply clear
    rw [hk,mul_comm,mul_smul,e,smul_zero]
  have le : I.image f ⊆ S := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact inside i hi
  exact (card_image_of_injOn mono).ge.trans (card_le_card le)

omit [Fintype G] in
theorem five_points (clear : Clear G) {t : G} (ne : S.Nonempty)
    (closed : ∀ a ∈ S, t-a-a ∈ S ∧ t-a-a ≠ a) : 5 ≤ S.card := by
  obtain ⟨x,hx⟩ := ne
  let d := t-x-x-x
  have nd : d ≠ 0 := sub_ne_zero.mpr (closed x hx).2
  have a := (closed x hx).1
  have b := (closed _ a).1
  have c := (closed _ b).1
  have e := (closed _ c).1
  let I : Finset ℤ := {0,1,-1,3,-5}
  have size : I.card=5 := by decide
  rw [← size]
  refine many_points clear nd x I (by decide) ?_
  intro i hi
  simp only [I,mem_insert,mem_singleton] at hi
  unfold d
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · simpa
  · convert a using 1; abel
  · convert b using 1; abel
  · convert c using 1; abel
  · convert e using 1; abel

omit [Fintype G] in
theorem seven_points (clear : Clear G) {d : G} (nd : d ≠ 0) (ne : S.Nonempty)
    (closed : ∀ a ∈ S, a+d ∈ S) : 7 ≤ S.card := by
  obtain ⟨x,hx⟩ := ne
  have every (i : ℕ) : x+(i:ℤ) • d ∈ S := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [Int.natCast_succ,add_smul,one_smul,← add_assoc]
      exact closed _ ih
  let I : Finset ℤ := {0,1,2,3,4,5,6}
  have size : I.card=7 := by decide
  rw [← size]
  refine many_points clear nd x I (by decide) ?_
  intro i hi
  have e : 0 ≤ i := by
    simp only [I,mem_insert,mem_singleton] at hi
    omega
  simpa [Int.toNat_of_nonneg e] using every i.toNat

omit [Fintype G] in
theorem reflected (Y C : Finset G) {t : G} (ref : ∀ y ∈ Y, ∀ c ∈ C, t-y-c ∈ Y)
    {a b : G} (ha : a ∈ C) (hb : b ∈ C) (y) (hy : y ∈ Y) : y+(a-b) ∈ Y := by
  convert ref _ (ref y hy a ha) b hb using 1
  abel

omit [Fintype G] in
theorem reflect_impossible (clear : Clear G) (Y C : Finset G) {t : G}
    (non : Y.Nonempty) (dis : Disjoint Y C) (counts : Y.card=C.card+3)
    (closed : ∀ a ∈ Y, t-a-a ∈ Y ∧ t-a-a ≠ a)
    (ref : ∀ y ∈ Y, ∀ c ∈ C, t-y-c ∈ Y) : False := by
  have five := five_points clear non closed
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  have seven := seven_points clear (sub_ne_zero.mpr ne) non (reflected Y C ref ha hb)
  obtain ⟨y,hy⟩ := non
  let v := t-y-a
  have hv : v ∈ Y := ref y hy a ha
  let P := fun z => C.image (fun c => t-z-c)
  have count (z) : (P z).card=C.card :=
    card_image_of_injective _ fun _ _ h => sub_right_inj.mp h
  have incl (z) (hz : z ∈ Y) : P z ⊆ Y := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact ref z hz _ hc
  have cap := card_le_card (union_subset (incl y hy) (incl v hv))
  have meet := card_union_add_card_inter (P y) (P v)
  rw [count,count] at meet
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (P y ∩ P v).card by omega)
  obtain ⟨l,rh⟩ := mem_inter.mp hr
  obtain ⟨i,hi,ei⟩ := mem_image.mp l
  obtain ⟨j,hj,ej⟩ := mem_image.mp rh
  have step : j-i=y-v := by
    have eq : t-y-i=t-v-j := ei.trans ej.symm
    calc
      _ = (y-v) + ((t-y-i)-(t-v-j)) := by abel
      _ = _ := by rw [eq,sub_self,add_zero]
  have back := reflected Y C ref hj hi _ (closed y hy).1
  rw [step,show t-y-y+(y-v)=a by unfold v; abel] at back
  exact disjoint_left.mp dis back ha

#print axioms TripleCover.Sumset.reflect_impossible

end
end TripleCover.Sumset
