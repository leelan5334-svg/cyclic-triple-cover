import Composite.OddUpper
import TripleCover.Example

namespace TripleCover.Composite
open Finset Sumset
open scoped Classical
noncomputable section

variable {q d k : ℕ}

def Fails (q k : ℕ) := ∃ A : Finset (ZMod (3*q)), A.card=q+k ∧ ¬Covers A

theorem fails_interval (q : ℕ) [NeZero q] : Fails q 2 := by
  have pos := NeZero.pos q
  refine ⟨initial (3*q) (q+1),initial_size (by omega),?_⟩
  intro h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,eq⟩ := h 1
  rw [mem_initial] at ha hb hc
  have ab' : a.val ≠ b.val := mt (ZMod.val_injective _).eq_iff.mp ab
  have ac' : a.val ≠ c.val := mt (ZMod.val_injective _).eq_iff.mp ac
  have bc' : b.val ≠ c.val := mt (ZMod.val_injective _).eq_iff.mp bc
  have cast : ((a.val+b.val+c.val:ℕ) : ZMod (3*q))=((1:ℕ):ZMod (3*q)) := by simpa using eq
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show 1 < 3*q by omega)] at cast
  rcases lt_or_eq_of_le (show a.val+b.val+c.val ≤ 3*q by omega) with lt|endpt
  · rw [Nat.mod_eq_of_lt lt] at cast
    omega
  · rw [endpt,Nat.mod_self] at cast
    contradiction

theorem fails_three [NeZero q] (h : 3 ∣ q) : Fails q 3 := by
  obtain ⟨d,hd⟩ := h
  exact ⟨exampleSet q d,example_size hd,fun cover => misses_twice hd (cover _)⟩

theorem fails_fifteen : Fails 5 3 := by
  let A : Finset (ZMod 15) := {1,2,4,7,8,11,13,14}
  have ok : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a+b+c ≠ 0 := by
    decide
  refine ⟨A,by decide,?_⟩
  intro cover
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,e⟩ := cover 0
  exact ok _ ha _ hb _ hc ab ac bc e

section Pull
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
def pull (f : G →+ K) (S : Finset K) := univ.filter fun x => f x ∈ S

omit [Fintype K] in
@[simp] theorem in_pull {f : G →+ K} {S : Finset K} {x} :
    x ∈ pull f S ↔ f x ∈ S := by simp [pull]

theorem pull_count {f : G →+ K} (sur : Function.Surjective f) {h : ℕ}
    (size : Fintype.card G=Fintype.card K*h) (S : Finset K) :
    (pull f S).card=S.card*h := by
  have maps : (pull f S : Set G).MapsTo f S := fun _ hx => in_pull.mp hx
  have each (i) (hi : i ∈ S) : ((pull f S).filter (fun x => f x=i)).card=h := by
    have eq : (pull f S).filter (fun x => f x=i) = cell f univ i := by
      ext x
      rw [mem_filter,mem_cell,in_pull]
      exact ⟨fun e => ⟨mem_univ _,e.2⟩,fun e => ⟨by rw [e.2]; exact hi,e.2⟩⟩
    rw [eq,uniform sur size]
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id]
end Pull

theorem fails_index [NeZero q] (h : q=d*k) (r : d%3=2) : Fails q k := by
  let _ : NeZero d := ⟨by omega⟩
  let hd : d ∣ 3*q := dvd_mul_of_dvd_right (show d ∣ q from ⟨k,h⟩) _
  let f := proj hd
  have size : Fintype.card (ZMod (3*q))=Fintype.card (ZMod d)*(3*k) := by
    rw [ZMod.card,ZMod.card,h]
    ring
  let S := initial d (d/3)
  have cs : S.card=d/3+1 := initial_size (by omega)
  have card : (pull f S).card=q+k := by
    rw [pull_count (onto hd) size,cs,h]
    have id := congrArg (· * k) (show d=3*(d/3)+2 by omega)
    nlinarith only [id]
  refine ⟨pull f S,card,?_⟩
  intro cover
  obtain ⟨t,ht⟩ := onto hd ((d-1:ℕ) : ZMod d)
  obtain ⟨a,ha,b,hb,c,hc,_,_,_,eq⟩ := cover t
  have ba : (f a).val ≤ d/3 := mem_initial.mp (in_pull.mp ha)
  have bb : (f b).val ≤ d/3 := mem_initial.mp (in_pull.mp hb)
  have bc : (f c).val ≤ d/3 := mem_initial.mp (in_pull.mp hc)
  have ce : (((f a).val+(f b).val+(f c).val:ℕ) : ZMod d)=((d-1:ℕ):ZMod d) := by
    rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← map_add,← map_add,eq]
    exact ht
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ce
  omega

#print axioms TripleCover.Composite.fails_interval
#print axioms TripleCover.Composite.fails_fifteen
#print axioms TripleCover.Composite.fails_index

end
end TripleCover.Composite
