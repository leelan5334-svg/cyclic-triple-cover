import Mathlib.Tactic

/-! A pointed form of the sumset bound, by the elementary union/intersection
transform. The specified displacement is preserved at every step. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {A B C : Finset G} {t δ : G}

def Trio (A B C : Finset G) (t : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a+b+c=t

def Reach (δ : G) : Prop := ∀ b : G, b ≠ 0 → ∃ j : ℕ, j • b + b = δ

omit [Fintype G] in
theorem pivot (h : Reach δ) (a₀ : 0 ∈ A) (c₀ : 0 ∈ C)
    (thin : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a+b+c=δ → a=0 ∧ b=0 ∧ c=0)
    (many : 1 < B.card) : ∃ e ∈ A, ∃ b ∈ B, b+e ∉ A := by
  by_contra! no
  obtain ⟨b,hb,nb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset G).card < B.card by simpa)
  have nz := mt mem_singleton.mpr nb
  obtain ⟨j,hj⟩ := h b nz
  have closed (i : ℕ) : i • b ∈ A := by
    induction i with
    | zero => rwa [zero_smul]
    | succ i ih => rw [succ_nsmul,add_comm]; exact no _ ih b hb
  exact nz (thin _ (closed j) b hb _ c₀ (by rwa [add_zero])).2.1

theorem packing_core (h : Reach δ) (a₀ : 0 ∈ A) (b₀ : 0 ∈ B) (c₀ : 0 ∈ C)
    (thin : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a+b+c=δ → a=0 ∧ b=0 ∧ c=0) :
    A.card+B.card+C.card ≤ Fintype.card G + 1 + (if δ=0 then 1 else 0) := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases many : 1 < B.card
    · obtain ⟨e,he,b,hb,bad⟩ := pivot h a₀ c₀ thin many
      let B' := B.filter fun x => x+e ∈ A
      let U := B.image (· + e)
      have sub : B' ⊂ B :=
        ⟨filter_subset _ _,fun incl => bad (mem_filter.mp (incl hb)).2⟩
      have zero : 0 ∈ B' := mem_filter.mpr ⟨b₀,by simpa⟩
      have ok : ∀ a ∈ A ∪ U, ∀ d ∈ B', ∀ c ∈ C, a+d+c=δ → a=0 ∧ d=0 ∧ c=0 := by
        intro a ha d hd c hc eq
        obtain ⟨hd,hed⟩ := mem_filter.mp hd
        by_cases old : a ∈ A
        · exact thin _ old _ hd _ hc eq
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_left old)
        have q := thin _ hed _ hx _ hc (by rw [← eq]; abel)
        exact (old (by simpa [q.2.1] using he)).elim
      have smaller := ih B' sub (mem_union_left U a₀) zero ok
      have eq : B'.image (· + e) = A ∩ U := by
        ext y
        simp only [mem_image,B',mem_filter,mem_inter,U]
        constructor
        · rintro ⟨x,⟨hx,h⟩,rfl⟩
          exact ⟨h,x,hx,rfl⟩
        · rintro ⟨h,x,hx,rfl⟩
          exact ⟨x,⟨hx,h⟩,rfl⟩
      have count := card_union_add_card_inter A U
      rw [← eq,card_image_of_injective _ (fun _ _ a => add_right_cancel a)] at count
      have size : U.card=B.card := card_image_of_injective _ fun _ _ a => add_right_cancel a
      omega
    · let T := C.image (δ - ·)
      have card : T.card=C.card := card_image_of_injective _ fun _ _ a => sub_right_inj.mp a
      have eq (a) (ha : a ∈ A ∩ T) : a=0 ∧ δ=0 := by
        obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
        obtain ⟨c,hc,rfl⟩ := mem_image.mp h₂
        have q := thin _ h₁ _ b₀ _ hc (by abel)
        exact ⟨q.1,by simpa [q.2.2] using q.1⟩
      have bound : (A ∩ T).card ≤ (if δ=0 then 1 else 0) := by
        split_ifs with hd
        · exact card_le_one.mpr fun a ha b hb => (eq a ha).1.trans (eq b hb).1.symm
        · have empty : A ∩ T = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => hd (eq a ha).2
          simp [empty]
      have := card_union_add_card_inter A T
      have := card_le_univ (A ∪ T)
      omega

theorem packing (h : Reach δ) {x y z : G} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (ev : t-(x+y+z)=δ)
    (thin : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a+b+c=t → a=x ∧ b=y ∧ c=z) :
    A.card+B.card+C.card ≤ Fintype.card G + 1 + (if δ=0 then 1 else 0) := by
  have zero {S : Finset G} {e} (he : e ∈ S) : 0 ∈ S.image (· - e) :=
    mem_image.mpr ⟨e,he,sub_self e⟩
  have thin' : ∀ a ∈ A.image (· - x), ∀ b ∈ B.image (· - y),
      ∀ c ∈ C.image (· - z), a+b+c=δ → a=0 ∧ b=0 ∧ c=0 := by
    intro a ha b hb c hc eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    have step : u+v+w=t := sub_left_inj.mp (show (u+v+w) - (x+y+z) = t-(x+y+z) by
      rw [ev,← eq]; abel)
    obtain ⟨rfl,rfl,rfl⟩ := thin _ hu _ hv _ hw step
    simp
  have bound := packing_core h (zero hx) (zero hy) (zero hz) thin'
  simp only [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at bound
  exact bound

#print axioms TripleCover.packing_core
#print axioms TripleCover.packing
end
end TripleCover
