import TripleCover.LevelSets
import TripleCover.Collisions

/-! When three projected positions give a representation in the original group. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q] {A : Finset (ZMod (3*q))} {t a b c : ZMod (3*q)}
variable {x y w : ZMod q}

omit [NeZero q] in
theorem separate (ha : down q a=x) (hb : down q b=y) (h : x ≠ y) : a ≠ b :=
  fun e => h (ha.symm.trans ((congrArg (down q) e).trans hb))

omit [NeZero q] in
theorem project_last (ha : down q a=x) (hb : down q b=y)
    (h : x+y+w=down q t) : down q (t-a-b)=w := by
  rw [map_sub,map_sub,ha,hb,← h]
  abel

theorem finish_full (hw : w ∈ layer A 3) (h : x+y+w=down q t)
    (nx : x ≠ w) (ny : y ≠ w)
    (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b)
    (pa : down q a=x) (pb : down q b=y) : Represents A t := by
  have pc := project_last pa pb h
  exact ⟨a,ha,b,hb,t-a-b,full_lift hw pc,ne,separate pa pc nx,separate pb pc ny,by abel⟩

theorem one_one_three (h : DistinctTrio (layer A 1) (layer A 1) (layer A 3) (down q t)) :
    Represents A t := by
  obtain ⟨x,hx,y,hy,w,hw,⟨xy,xw,yw⟩,eq⟩ := h
  obtain ⟨a,ha,pa⟩ := one_lift hx
  obtain ⟨b,hb,pb⟩ := one_lift hy
  exact finish_full hw eq xw yw ha hb (separate pa pb xy) pa pb

theorem one_two_two (h : DistinctTrio (layer A 1) (layer A 2) (layer A 2) (down q t)) :
    Represents A t := by
  obtain ⟨x,hx,y,hy,w,hw,⟨xy,xw,yw⟩,eq⟩ := h
  obtain ⟨a,ha,pa⟩ := one_lift hx
  have sub : cell (down q) A y ⊆ cell (down q) univ y :=
    fun _ hi => mem_cell.mpr ⟨mem_univ _,(mem_cell.mp hi).2⟩
  have fit (c) (hc : c ∈ cell (down q) A w) : t-a-c ∈ cell (down q) univ y :=
    mem_cell.mpr ⟨mem_univ _,project_last pa (mem_cell.mp hc).2 (by rw [← eq]; abel)⟩
  have size := mem_layer.mp hy
  have size' := mem_layer.mp hw
  obtain ⟨b,hb,c,hc,es⟩ := pair_exists sub fit (by rw [all_three]; omega)
  obtain ⟨hb,pb⟩ := mem_cell.mp hb
  obtain ⟨hc,pc⟩ := mem_cell.mp hc
  exact ⟨a,ha,b,hb,c,hc,separate pa pb xy,separate pa pc xw,separate pb pc yw,by
    rw [add_assoc,es]; abel⟩

theorem twice_full (odd : Odd q) (hx : x ∈ layer A 1) (hw : w ∈ layer A 3)
    (ne : x ≠ w) (eq : x+w+w=down q t) : Represents A t := by
  obtain ⟨a,ha,pa⟩ := one_lift hx
  have ho : Odd (3*q) := (by decide : Odd 3).mul odd
  obtain ⟨b,hb,good⟩ := avoid_double (G:=ZMod (3*q)) (fun h => double_inj ho h)
    (show 1 < (cell (down q) univ w).card by rw [all_three]; decide) (t-a)
  have pb := (mem_cell.mp hb).2
  have pc := project_last pa pb eq
  refine ⟨a,ha,b,full_lift hw pb,t-a-b,full_lift hw pc,
    separate pa pb ne,separate pa pc ne,?_,by abel⟩
  intro e
  exact good (by nth_rw 2 [e]; abel)

theorem forced_diagonal (odd : Odd q) (miss : ¬Represents A t)
    (hx : x ∈ layer A 1) (hy : y ∈ layer A 2) (hw : w ∈ layer A 3)
    (eq : x+y+w=down q t) : x=w ∧ y=w := by
  by_cases a : x=w
  · refine ⟨a,?_⟩
    by_contra ne
    exact miss (twice_full odd (layers_nested (by decide : 1 ≤ 2) hy) hw ne
      (by rw [← eq,a]; abel))
  by_cases b : y=w
  · exact (miss (twice_full odd hx hw a (by rwa [b] at eq))).elim
  by_cases e : x=y
  · subst y
    obtain ⟨a₁,h₁,b₁,h₂,ne,p₁,p₂⟩ := two_lifts hy
    exact (miss (finish_full hw eq a b h₁ h₂ ne p₁ p₂)).elim
  exact (miss (one_one_three ⟨x,hx,y,layers_nested (by decide : 1 ≤ 2) hy,
    w,hw,⟨e,a,b⟩,eq⟩)).elim

theorem third_nonempty (odd : Odd q) (miss : ¬Represents A t) (large : q+4 ≤ A.card) :
    (layer A 3).Nonempty := by
  by_contra empty
  have count := level_count A
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty,add_zero] at count
  have sx := card_le_univ (layer A 1)
  rw [ZMod.card] at sx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (layer A 2).card by omega)
  have fit (y) (_ : y ∈ layer A 2) : down q t-a-y ∈ (univ : Finset (ZMod q)) := mem_univ _
  obtain ⟨x,hx,y,hy,ne,eq⟩ := avoid_three (fun h => double_inj odd h) a
    (subset_univ (layer A 1)) fit (by rw [card_univ,ZMod.card]; omega)
  exact miss (one_two_two ⟨x,hx,y,hy,a,ha,ne,eq⟩)

#print axioms TripleCover.one_one_three
#print axioms TripleCover.one_two_two
#print axioms TripleCover.forced_diagonal
#print axioms TripleCover.third_nonempty
end
end TripleCover
