import AllCritical.Local
import AllCritical.TightSize

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q k c D i : ℕ} [NeZero q] {t : ZMod q} (P : Profile p t)

theorem twice_large {X Y : Finset (ZMod q)} (big : q < X.card+Y.card)
    (t : ZMod q) : Trio X Y Y t := by
  have e := card_le_univ X
  rw [ZMod.card] at e
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨x,hx,y,hy,r⟩ := pair_exists (t:=t-a) (subset_univ X) (Y:=Y)
    (fun _ _ => mem_univ _) (by rwa [card_univ,ZMod.card])
  exact ⟨x,hx,y,hy,a,ha,by rw [r]; abel⟩

theorem packet_bound (pc : p=3*k+c) (cc : c=1 ∨ c=2)
    (ib : IndexBound q D) (hi : 1 ≤ i) (ik : i < k) :
    packet P k c i ≤ q+D ∨
    (D=0 ∧ i ≤ 2 ∧ packet P k c i ≤ q+1 ∧ 3*P.s (i+1) ≤ q) := by
  let j := 2*k+c+1-i
  let v := 3*k+c+1-i
  have jj : i+1 ≤ j := by dsimp [j]; omega
  have jv : j ≤ v := by dsimp [j,v]; omega
  have low : p+2 ≤ 2*i+v := by dsimp [v]; omega
  have high : p+4 ≤ i+2*j := by dsimp [j]; omega
  have last : p+8 ≤ 3*j := by dsimp [j]; omega
  have xx := no_two_low P hi (show i ≤ v by omega) low (by omega)
  have xj := no_mixed P hi (show i ≤ j by omega) jv (by omega) (by omega) (by omega) (by omega)
  have yy := no_mixed P hi (show i ≤ j by omega) le_rfl (by omega) (by omega) high last
  have xy := no_mixed P hi (show i ≤ i+1 by omega) (jj.trans jv) (by omega)
    (by omega) (by omega) (by omega)
  have lim : P.s i + P.s j ≤ q := le_of_not_gt fun bad => yy (twice_large bad _)
  by_cases small : packet P k c i ≤ q+D
  · exact .inl small
  right
  change ¬P.s i + P.s j + P.s v ≤ q+D at small
  have nw : (P.level v).Nonempty := card_pos.mp (show 0 < P.s v by omega)
  have yx : P.level j ⊆ P.level i := Profile.nested (by omega)
  have wy : P.level v ⊆ P.level j := Profile.nested jv
  have ny := nw.mono wy
  obtain ⟨H,σ,h⟩ := Tight.make (ny.mono yx) ny nw xj (by
    rw [ZMod.card]
    exact (show q < P.s i+P.s j+P.s v by omega))
  have size : P.s i+P.s j+P.s v=q+σ := by
    have := h.size
    rwa [ZMod.card] at this
  have e₂ : fill H (P.level j) = fill H (P.level v) := (fills_equal wy (h.contains yy)).symm
  have ne : fill H (P.level i) ≠ fill H (P.level j) := by
    intro e₁
    have := h.equal_index (D:=D) (by rwa [ZMod.card]) e₁ e₂
    omega
  have ls : σ ≤ 1 := le_of_not_gt fun gt => ne (h.first_equal gt yx xx)
  have small_i : i ≤ 2 := by
    by_contra! big
    exact ne (h.first_via_full yx
      (no_mixed P hi le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)))
  have inside := h.swap.contains (S:=P.level (i+1)) (by
    rintro ⟨x,hx,z,hz,y,hy,eq⟩
    exact xy ⟨x,hx,y,hy,z,hz,by rwa [add_right_comm]⟩)
  have le : P.s (i+1) ≤ (fill H (P.level j)).card := card_le_card inside
  have third := h.smaller_image yx ne e₂
  rw [ZMod.card] at third
  change D=0 ∧ i ≤ 2 ∧ P.s i+P.s j+P.s v ≤ q+1 ∧ 3*P.s (i+1) ≤ q
  omega

theorem packets_bound (pc : p=3*k+c) (cc : c=1 ∨ c=2)
    (ib : IndexBound q D) :
    packets P k c ≤ (k-1)*(q+D) ∨
      (D=0 ∧ packets P k c ≤ (k-1)*q+2 ∧ 3*P.s k ≤ q) := by
  by_cases good : ∀ i ∈ range (k-1), packet P k c (i+1) ≤ q+D
  · left
    exact (sum_le_sum good).trans_eq (by simp)
  right
  push Not at good
  obtain ⟨i,hi,high⟩ := good
  have li := mem_range.mp hi
  obtain ⟨d,_,_,s⟩ := (packet_bound P pc cc ib (i:=i+1) (by omega) (by omega)).resolve_left
    (not_le.mpr high)
  subst D
  have sz := P.sizes (show i+1+1 ≤ k by omega)
  refine ⟨rfl,?_,by omega⟩
  have part (j) (hj : j ∈ range (k-1)) :
      packet P k c (j+1) ≤ q+(if j<2 then 1 else 0) := by
    have := mem_range.mp hj
    have := packet_bound P pc cc ib (i:=j+1) (by omega) (by omega)
    split_ifs <;> omega
  refine (sum_le_sum part).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_range,sum_boole,Nat.cast_id]
  have sub : (range (k-1)).filter (fun j => j<2) ⊆ range 2 :=
    fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  exact Nat.add_le_add_left ((card_le_card sub).trans_eq (card_range _)) _

#print axioms TripleCover.Full.packet_bound
#print axioms TripleCover.Full.packets_bound

end
end TripleCover.Full
