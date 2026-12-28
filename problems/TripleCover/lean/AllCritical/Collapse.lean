import AllCritical.TightSize

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
open Sumset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {X Y W S : Finset G} {H : AddSubgroup G} {σ : ℕ} {u t : G}

namespace Tight

/-- If both large sets have the same collection of occupied cosets, two
choices suffice to exclude a common summand. -/
theorem support (h : Tight X Y W t H σ) (inj : ∀ {x y : G}, x+x=y+y → x=y)
    (large : 2 ≤ σ) (first : fill H X=fill H Y) (wx : W ⊆ X)
    (miss : ¬DistinctTrio S X W t) : S ⊆ fill H X := by
  intro a ha
  by_contra out
  have nay : a ∉ fill H Y := by rwa [← first]
  obtain ⟨x,hx,w,hw,e⟩ := h.swap.outside nay
  have es : x+a+w=t := by rwa [add_right_comm]
  have fit (v) (hv : v ∈ W ∩ orb H w) : t-a-v ∈ orb H x :=
    block_fits es (orb_self H a) (mem_inter.mp hv).2
  have many := choice_count (show X ∩ orb H x ⊆ orb H x from inter_subset_right) fit
  have room := h.swap.room hx hw
  obtain ⟨u,hu,nu⟩ := avoid_double inj
    (show 1 < (choices (X ∩ orb H x) (W ∩ orb H w) (t-a)).card by omega) (t-a)
  obtain ⟨ux,vw⟩ := mem_choices.mp hu
  have ax : a ∉ X := fun ax => out (subset_fill X H ax)
  refine miss ⟨a,ha,u,(mem_inter.mp ux).1,_,(mem_inter.mp vw).1,⟨?_,?_,?_⟩,by abel⟩
  · intro eq
    exact ax (by rw [eq]; exact (mem_inter.mp ux).1)
  · intro eq
    exact ax (eq.symm ▸ wx (mem_inter.mp vw).1)
  · intro eq
    exact nu (by nth_rw 2 [eq]; abel)

theorem shape (h : Tight X Y W t H σ) (e : fill H X=fill H Y) (wx : W ⊆ X) :
    ∃ m a c : ℕ, 1 < m ∧ Fintype.card G=m*(pts H).card ∧
      (fill H X).card=a*(pts H).card ∧ (fill H W).card=c*(pts H).card ∧
      2*a+c=m+1 ∧ c ≤ a := by
  obtain ⟨m,a,b,c,hm,s,hx,hy,hw,total⟩ := h.indices
  have ab : a=b := by
    apply Nat.eq_of_mul_eq_mul_right (pts_pos H)
    rw [← hx,← hy,e]
  have le : fill H W ⊆ fill H X := Finset.add_subset_add_right wx
  have cmp := card_le_card le
  rw [hw,hx] at cmp
  exact ⟨m,a,c,hm,s,hx,hw,by omega,Nat.le_of_mul_le_mul_right cmp (pts_pos H)⟩

theorem collapse (h : Tight X Y W t H σ) (e : fill H X=fill H Y) (wx : W ⊆ X)
    (one : (fill H X).card=(fill H W).card+(pts H).card) :
    ∃ b, fill H X ⊆ fill H W ∪ orb H b ∧
      quotientMap H b+quotientMap H b+quotientMap H b=quotientMap H t := by
  have sub : fill H W ⊆ fill H X := Finset.add_subset_add_right wx
  have pos := pts_pos H
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (fill H W).card < (fill H X).card by omega)
  have single : fill H X \ fill H W = orb H b := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      refine mem_sdiff.mpr ⟨whole_orb (per_fill H X) hb hv,?_⟩
      intro inW
      exact out (whole_orb (per_fill H W) inW (by rw [same_orb hv]; exact orb_self _ _))
    · rw [orb_size,card_sdiff_of_subset sub]; omega
  refine ⟨b,?_,?_⟩
  · rw [← single]
    intro v hv
    simp only [mem_union,mem_sdiff]
    tauto
  obtain ⟨x,hx,y,hy,es⟩ := h.outside out
  have xout : x ∉ fill H W := fun xw =>
    h.filled_miss ⟨b,hb,y,hy,x,xw,by rw [← es]; abel⟩
  have yout : y ∉ fill H W := fun yw =>
    h.filled_miss ⟨x,hx,b,by rwa [← e],y,yw,by rw [← es]; abel⟩
  have px : quotientMap H x=quotientMap H b :=
    qeq.mpr (mem_orb.mp (by rw [← single]; exact mem_sdiff.mpr ⟨hx,xout⟩))
  have py : quotientMap H y=quotientMap H b :=
    qeq.mpr (mem_orb.mp (by rw [← single]; exact mem_sdiff.mpr ⟨by rwa [e],yout⟩))
  rw [← es,map_add,map_add,px,py]

end Tight
#print axioms TripleCover.Full.Tight.support
#print axioms TripleCover.Full.Tight.collapse

end
end TripleCover.Full
