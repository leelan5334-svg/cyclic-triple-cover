import CyclicReview.Question
import AllCritical.Answer

namespace CyclicReview
open Finset TripleCover TripleCover.Full
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem sums_iff {A : Finset (ZMod n)} {t : ZMod n} :
    t ∈ threeSums A ↔ Represents A t := by
  rw [threeSums,mem_image]
  constructor
  · rintro ⟨T,hT,eq⟩
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hT
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
    refine ⟨x,sub (by simp),y,sub (by simp),z,sub (by simp),xy,xz,yz,?_⟩
    simpa [xy,xz,yz,add_assoc] using eq
  · rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz,rfl⟩
    refine ⟨{x,y,z},mem_powersetCard.mpr ⟨?_,card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩⟩,?_⟩
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption
    · simp [xy,xz,yz,add_assoc]

theorem covers_iff [NeZero n] (A : Finset (ZMod n)) : threeSums A=univ ↔ Covers A := by
  rw [eq_univ_iff_forall]
  exact forall_congr' fun _ => sums_iff

theorem exact_iff [NeZero n] (m : ℕ) : Exact n m ↔ Threshold n m := by
  simp only [Exact,Threshold,Ne,covers_iff]

#print axioms CyclicReview.sums_iff
#print axioms CyclicReview.exact_iff

end
end CyclicReview
