import AllCritical.Layers

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
variable {p q : ℕ} [NeZero q] {t : ZMod q} {i j v k c : ℕ}
variable (P : Profile p t)

theorem no_mixed (pos : 1 ≤ i) (mid : i ≤ j) (_hi : j ≤ v)
    (all : p+2 ≤ i+j+v) (first : p+4 ≤ 2*j+v) (last : p+4 ≤ i+2*v)
    (diag : p+8 ≤ 3*v) : ¬Trio (P.level i) (P.level j) (P.level v) t := by
  rintro ⟨x,hx,y,hy,z,hz,eq⟩
  rw [Profile.mem_level] at hx hy hz
  by_cases xy : x=y
  · subst y
    by_cases xz : x=z
    · subst z
      have := P.triple x eq
      omega
    have := P.double x z (by omega) xz eq
    omega
  by_cases xz : x=z
  · subst z
    have := P.double x y (by omega) xy (by rw [← eq]; abel)
    omega
  by_cases yz : y=z
  · subst z
    have := P.double y x (by omega) (Ne.symm xy) (by rw [← eq]; abel)
    omega
  have := P.distinct x y z (by omega) (by omega) (by omega) ⟨xy,xz,yz⟩ eq
  omega

theorem no_two_low (pos : 1 ≤ i) (hi : i ≤ v)
    (all : p+2 ≤ 2*i+v) (last : p+4 ≤ i+2*v) :
    ¬∃ x ∈ P.level i, ∃ y ∈ P.level i, ∃ z ∈ P.level v, x ≠ y ∧ x+y+z=t := by
  rintro ⟨x,hx,y,hy,z,hz,xy,eq⟩
  rw [Profile.mem_level] at hx hy hz
  by_cases xz : x=z
  · subst z
    have := P.double x y (by omega) xy (by rw [← eq]; abel)
    omega
  by_cases yz : y=z
  · subst z
    have := P.double y x (by omega) (Ne.symm xy) (by rw [← eq]; abel)
    omega
  have := P.distinct x y z (by omega) (by omega) (by omega) ⟨xy,xz,yz⟩ eq
  omega

theorem no_separate (pi : 1 ≤ i) (pj : 1 ≤ j) (pv : 1 ≤ v) (all : p+2 ≤ i+j+v) :
    ¬ DistinctTrio (P.level i) (P.level j) (P.level v) t := by
  rintro ⟨x,hx,y,hy,z,hz,ne,eq⟩
  rw [Profile.mem_level] at hx hy hz
  have := P.distinct x y z (by omega) (by omega) (by omega) ne eq
  omega

theorem only_diag (dense : p+4 ≤ 3*i) {x y z : ZMod q}
    (hx : x ∈ P.level i) (hy : y ∈ P.level i) (hz : z ∈ P.level i)
    (eq : x+y+z=t) : x=z ∧ y=z := by
  rw [Profile.mem_level] at hx hy hz
  by_cases e : x=y
  · subst y
    by_cases b : x=z
    · exact ⟨b,b⟩
    have := P.double x z (by omega) b eq
    omega
  by_cases b : x=z
  · subst z
    have := P.double x y (by omega) e (by rw [← eq]; abel)
    omega
  by_cases c : y=z
  · subst z
    have := P.double y x (by omega) (Ne.symm e) (by rw [← eq]; abel)
    omega
  have := P.distinct x y z (by omega) (by omega) (by omega) ⟨e,b,c⟩ eq
  omega

theorem tail_pair (odd : Odd q) (hk : 2 ≤ k) (eq : p=3*k+1)
    (large : q+1 < 2*P.s k) (endpt : ∃ a, P.w a=2*k+1) : False := by
  obtain ⟨a,ha⟩ := endpt
  have av : a ∈ P.level (2*k+1) := Profile.mem_level.mpr ha.ge
  have le := choice_count (t:=t-a) (X:=P.level k) (Y:=P.level k)
    (subset_univ _) (fun _ _ => mem_univ _)
  rw [card_univ,ZMod.card] at le
  unfold Profile.s at large
  obtain ⟨x,hx,e⟩ := avoid_double (fun h => double_inj odd h)
    (show 1 < (choices (P.level k) (P.level k) (t-a)).card by omega) (t-a)
  obtain ⟨xk,yk⟩ := mem_choices.mp hx
  have ne : x ≠ t-a-x := by
    intro he
    exact e (by nth_rw 2 [he]; abel)
  exact no_two_low P (i:=k) (v:=2*k+1) (by omega) (by omega) (by omega) (by omega)
    ⟨x,xk,_,yk,a,av,ne,by abel⟩

#print axioms TripleCover.Full.no_mixed
#print axioms TripleCover.Full.no_two_low
#print axioms TripleCover.Full.only_diag

end
end TripleCover.Full
