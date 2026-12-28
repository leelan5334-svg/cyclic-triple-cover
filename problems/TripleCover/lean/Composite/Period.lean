import TripleCover.Fibers

/-! Periods and finite unions of cosets. -/
namespace TripleCover.Sumset
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G]
variable {A B C S T : Finset G} {H K L : AddSubgroup G} {a b x : G}

def per (S : Finset G) : AddSubgroup G where
  carrier := {u | ∀ x ∈ S, x+u ∈ S}
  zero_mem' := fun x hx => by simpa using hx
  add_mem' {u v} hu hv x hx := by rw [← add_assoc]; exact hv _ (hu x hx)
  neg_mem' {u} hu x hx := by
    have sub : S.image (· + u) ⊆ S := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact hu a ha
    have eq := eq_of_subset_of_card_le sub
      (card_image_of_injective _ (fun _ _ h => add_right_cancel h)).ge
    obtain ⟨a,ha,e⟩ := mem_image.mp (show x ∈ S.image (· + u) by rwa [eq])
    rw [← e,add_neg_cancel_right]
    exact ha

theorem period_iff : a ∈ per S ↔ ∀ x ∈ S, x+a ∈ S := Iff.rfl

theorem per_add (S T : Finset G) : per S ≤ per (S+T) := by
  intro u hu z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact mem_add.mpr ⟨x+u,period_iff.mp hu x hx,y,hy,by abel⟩

theorem per_union (h : L ≤ per S) (k : L ≤ per T) : L ≤ per (S ∪ T) := by
  intro u hu x hx
  rcases mem_union.mp hx with s|t
  · exact mem_union_left T (period_iff.mp (h hu) x s)
  · exact mem_union_right S (period_iff.mp (k hu) x t)

theorem per_shift (S : Finset G) (b : G) : per (S+{b})=per S := by
  refine le_antisymm ?_ (per_add _ _)
  intro a ha x hx
  have hh := period_iff.mp ha (x+b) (mem_add.mpr ⟨x,hx,b,mem_singleton_self _,rfl⟩)
  obtain ⟨y,hy,c,hc,eq⟩ := mem_add.mp hh
  rw [mem_singleton] at hc
  subst c
  have : y=x+a := add_right_cancel (show y+b=x+a+b by rw [eq]; abel)
  rwa [← this]

variable [Fintype G]

def pts (H : AddSubgroup G) := univ.filter fun x => x ∈ H
def orb (H : AddSubgroup G) (a : G) := pts H + {a}
def fill (H : AddSubgroup G) (S : Finset G) := S + pts H

@[simp] theorem mem_pts : x ∈ pts H ↔ x ∈ H := by simp [pts]
theorem pts_pos (H : AddSubgroup G) : 0 < (pts H).card :=
  card_pos.mpr ⟨0,mem_pts.mpr H.zero_mem⟩

@[simp] theorem mem_orb : x ∈ orb H a ↔ x-a ∈ H := by
  rw [orb,mem_add]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    rw [mem_singleton] at hz
    subst z
    rwa [add_sub_cancel_right,← mem_pts]
  · exact fun h => ⟨x-a,mem_pts.mpr h,a,mem_singleton_self _,sub_add_cancel _ _⟩

@[simp] theorem orb_self (H : AddSubgroup G) (a : G) : a ∈ orb H a := by simp
@[simp] theorem orb_size (H : AddSubgroup G) (a : G) : (orb H a).card=(pts H).card :=
  card_add_singleton _ _

theorem mem_fill : x ∈ fill H S ↔ ∃ a ∈ S, x-a ∈ H := by
  rw [fill,mem_add]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,by rwa [add_sub_cancel_left,← mem_pts]⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,x-a,mem_pts.mpr h,by abel⟩

theorem subset_fill (S : Finset G) (H : AddSubgroup G) : S ⊆ fill H S :=
  fun x hx => mem_fill.mpr ⟨x,hx,by simp⟩

theorem orb_sub_fill (H : AddSubgroup G) (ha : a ∈ S) : orb H a ⊆ fill H S :=
  fun _ hx => mem_fill.mpr ⟨a,ha,mem_orb.mp hx⟩

theorem fill_mono (h : L ≤ H) (S : Finset G) : fill L S ⊆ fill H S := by
  intro x hx
  obtain ⟨a,ha,q⟩ := mem_fill.mp hx
  exact mem_fill.mpr ⟨a,ha,h q⟩

theorem fill_eq (h : H ≤ per S) : fill H S=S := by
  refine Subset.antisymm ?_ (subset_fill _ _)
  intro x hx
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_add.mp hx
  exact period_iff.mp (h (mem_pts.mp hu)) a ha

theorem filled_add (h : H ≤ per (A+B)) : fill H A+B=A+B := by
  rw [fill,add_right_comm]
  exact fill_eq h

theorem add_filled (h : H ≤ per (A+B)) : A+fill H B=A+B := by
  rw [fill,← add_assoc]
  exact fill_eq h

theorem both_filled (h : H ≤ per (A+B)) : fill H A+fill H B=A+B := by
  change fill H A+(B+pts H) = A+B
  rw [← add_assoc,filled_add h]
  exact fill_eq h

theorem per_of_inside (he : S.Nonempty) (sub : S ⊆ orb H a) : per S ≤ H := by
  obtain ⟨x,hx⟩ := he
  intro u hu
  have h := H.sub_mem (mem_orb.mp (sub (period_iff.mp hu x hx))) (mem_orb.mp (sub hx))
  rwa [sub_sub_sub_cancel_right,add_sub_cancel_left] at h

theorem same_orb (ha : a ∈ orb H b) : orb H a=orb H b := by
  rw [mem_orb] at ha
  ext x
  rw [mem_orb,mem_orb]
  exact ⟨fun u => by simpa using H.add_mem u ha,fun v => by
    simpa using H.sub_mem v ha⟩

theorem per_orb (H : AddSubgroup G) (a : G) : H ≤ per (orb H a) := by
  intro u hu x hx
  rw [mem_orb] at hx ⊢
  rw [add_sub_right_comm]
  exact H.add_mem hx hu

theorem whole_orb (h : H ≤ per S) (ha : a ∈ S) : orb H a ⊆ S := by
  have := orb_sub_fill H ha
  rwa [fill_eq h] at this

end
end TripleCover.Sumset
