import TripleCover.Fibers
import TripleCover

/-! Partition the input into fibers of size at most three. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q] {A : Finset (ZMod (3*q))} {w : ZMod q}

def layer (A : Finset (ZMod (3*q))) (i : ℕ) :=
  (univ : Finset (ZMod q)).filter fun x => i ≤ (cell (down q) A x).card

@[simp] theorem mem_layer {i : ℕ} :
    w ∈ layer A i ↔ i ≤ (cell (down q) A w).card := by simp [layer]

theorem layers_nested {i j : ℕ} (h : i ≤ j) : layer A j ⊆ layer A i :=
  fun _ hx => mem_layer.mpr (h.trans (mem_layer.mp hx))

theorem level_count (A : Finset (ZMod (3*q))) :
    (layer A 1).card+(layer A 2).card+(layer A 3).card=A.card := by
  let f := fun w => (cell (down q) A w).card
  have eq : A.card = ∑ w, f w := total_cells (down q) A
  have count (i : ℕ) : (layer A i).card = ∑ w, if i ≤ f w then 1 else 0 := by
    simp only [layer,f,sum_boole,Nat.cast_id]
  rw [eq,count,count,count,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have cap : f w ≤ 3 := cell_bound (down_sur q) (down_size q) A w
  split_ifs <;> omega

theorem one_lift (h : w ∈ layer A 1) : ∃ a ∈ A, down q a = w := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (cell (down q) A w).card from mem_layer.mp h)
  exact ⟨a,mem_cell.mp ha⟩

theorem two_lifts (h : w ∈ layer A 2) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ down q a=w ∧ down q b=w := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (cell (down q) A w).card from mem_layer.mp h)
  exact ⟨a,(mem_cell.mp ha).1,b,(mem_cell.mp hb).1,ne,(mem_cell.mp ha).2,(mem_cell.mp hb).2⟩

theorem full_lift (h : w ∈ layer A 3) {a : ZMod (3*q)} (e : down q a=w) : a ∈ A := by
  have sub : cell (down q) A w ⊆ cell (down q) univ w :=
    fun _ hi => mem_cell.mpr ⟨mem_univ _,(mem_cell.mp hi).2⟩
  have eq := eq_of_subset_of_card_le sub ((all_three w).le.trans (mem_layer.mp h))
  have ha : a ∈ cell (down q) A w := eq.symm ▸ (mem_cell.mpr ⟨mem_univ _,e⟩)
  exact (mem_cell.mp ha).1

theorem sum_full (a : ZMod (3*q)) :
    ∃ b c, down q b=down q a ∧ down q c=down q a ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c=3*a := by
  let u : ZMod (3*q) := (q : ℕ)
  have nu : u ≠ 0 := by
    unfold u
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro dv
    have pos := NeZero.pos q
    have := Nat.le_of_dvd pos dv
    omega
  have nil : 3*u=0 := by
    unfold u
    exact_mod_cast (ZMod.natCast_self (3*q))
  have du : down q u=0 := by rw [show u=(q:ZMod (3*q)) from rfl,down,proj_nat,ZMod.natCast_self]
  refine ⟨a+u,a-u,by rw [map_add,du,add_zero],by rw [map_sub,du,sub_zero],
    by simpa using nu,fun e => nu (by linear_combination e),?_,by ring⟩
  intro e
  have twice : u+u=0 := by linear_combination e
  exact nu (by linear_combination nil - twice)

theorem triple_in_cell {a b c : ZMod (3*q)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : down q b=down q a) (hc : down q c=down q a) :
    a+b+c=3*a := by
  let T := cell (down q) univ (down q a)
  have eq {u v : ZMod (3*q)} (hu : down q u=down q a) (hv : down q v=down q a)
      (au : a ≠ u) (av : a ≠ v) (uv : u ≠ v) : ∑ i ∈ T, i = a+u+v := by
    have sub : {a,u,v} ⊆ T := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp only [T,mem_cell,mem_univ,true_and] <;> assumption
    have card : ({a,u,v} : Finset _).card = 3 := by simp [au,av,uv]
    have e : ({a,u,v} : Finset _) = T :=
      eq_of_subset_of_card_le sub ((all_three _).le.trans card.ge)
    rw [← e]
    simp [au,av,uv,add_assoc]
  obtain ⟨u,v,hu,hv,au,av,uv,es⟩ := sum_full a
  exact (eq hb hc hab hac hbc).symm.trans ((eq hu hv au av uv).trans es)

#print axioms TripleCover.level_count
#print axioms TripleCover.sum_full
#print axioms TripleCover.triple_in_cell
end
end TripleCover
