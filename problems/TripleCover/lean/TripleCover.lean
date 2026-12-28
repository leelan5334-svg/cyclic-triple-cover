import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-! Restricted three-term sums in a cyclic group.
PowerTarget records the question and does not assert its truth. -/

namespace TripleCover
variable {n : ℕ}

def Represents (A : Finset (ZMod n)) (z : ZMod n) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c = z

def Covers (A : Finset (ZMod n)) : Prop := ∀ z, Represents A z

def Threshold (n m : ℕ) : Prop :=
  (∀ A : Finset (ZMod n), m ≤ A.card → Covers A) ∧
  (∃ A : Finset (ZMod n), A.card + 1 = m ∧ ¬ Covers A)

def PowerTarget : Prop :=
  ∀ r : ℕ, 3 ≤ r → Threshold (3^r) (3^(r-1) + 4)

theorem translate_iff (A : Finset (ZMod n)) (t z : ZMod n) :
    Represents (A.image (fun x => x + t)) (z + 3*t) ↔ Represents A z := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hs⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨x,hx,y,hy,w,hw,fun e => hab (congrArg (· + t) e),
      fun e => hac (congrArg (· + t) e),fun e => hbc (congrArg (· + t) e),?_⟩
    exact add_right_cancel (show x+y+w+3*t = z+3*t by rw [← hs]; ring)
  · rintro ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw,rfl⟩
    refine ⟨x+t,Finset.mem_image_of_mem _ hx,y+t,Finset.mem_image_of_mem _ hy,
      w+t,Finset.mem_image_of_mem _ hw,fun e => hxy (add_right_cancel e),
      fun e => hxw (add_right_cancel e),fun e => hyw (add_right_cancel e),?_⟩
    ring

theorem translate_card (A : Finset (ZMod n)) (t : ZMod n) :
    (A.image (fun x => x + t)).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

#print axioms translate_iff
#print axioms translate_card
end TripleCover
