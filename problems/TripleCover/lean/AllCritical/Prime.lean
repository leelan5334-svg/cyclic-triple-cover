import AllCritical.Wedges
import TripleCover.Projections
import TripleCover

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} {t : ZMod p}

def PairThen (A B : Finset (ZMod p)) (t : ZMod p) :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ B, x ≠ y ∧ x+y+z=t

theorem ordinary_prime (nx : A.Nonempty) (ny : B.Nonempty) (nz : C.Nonempty)
    (big : p+2 ≤ A.card+B.card+C.card) (t : ZMod p) : Trio A B C t := by
  have pp := (Fact.out : p.Prime).two_le
  have sx := card_pos.mpr nx
  have sy := card_pos.mpr ny
  have sz := card_pos.mpr nz
  let a := min (p-1) (A.card-1)
  let b := min (p-1-a) (B.card-1)
  let c := p-1-a-b
  obtain ⟨U⟩ := read_exists (A:=A) (a:=a) (by unfold a; omega)
  obtain ⟨V⟩ := read_exists (A:=B) (a:=b) (by unfold b; omega)
  obtain ⟨W⟩ := read_exists (A:=C) (a:=c) (by dsimp [c,b,a]; omega)
  have eq : a+b+c=p-1 := by dsimp [c,b,a]; omega
  by_contra miss
  have same : cube U V W (mon t (p-1) 0 0 0) = cube U V W (mon t 0 0 0 0) := by
    apply cube_agree
    intro x hx y hy z hz
    have ne : x+y+z-t ≠ 0 := sub_ne_zero.mpr (fun e => miss ⟨x,hx,y,hy,z,hz,e⟩)
    simp only [mon,ZMod.pow_card_sub_one_eq_one ne,pow_zero]
  have top := coefficient U V W t (N:=p-1) (i:=0) (j:=0) (l:=0) (by omega)
  rw [same,below _ _ _ _ (by omega),mul_zero] at top
  exact fact_ne (show p-1 < p by omega) (by simpa using top.symm)

theorem two_prime (nz : B.Nonempty) (big : p+4 ≤ 2*A.card+B.card) (t : ZMod p) :
    PairThen A B t := by
  have ca := card_le_univ A
  have cb := card_le_univ B
  rw [ZMod.card] at ca cb
  have cc := card_pos.mpr nz
  let a := A.card-1
  let b := min (A.card-2) (p-a)
  let c := p-a-b
  have ea : a < A.card := by dsimp [a]; omega
  have eb : b < a := by dsimp [b,a]; omega
  have ec : c < B.card := by dsimp [c,b,a]; omega
  have eq : a+b+c=p := by dsimp [c,b,a]; omega
  obtain ⟨U⟩ := read_exists ea
  obtain ⟨V⟩ := read_exists (eb.trans ea)
  obtain ⟨W⟩ := read_exists ec
  by_contra miss
  have same : cube U V W (linearTest t (p-1)) = cube U V W (linearTest t 0) := by
    apply cube_agree
    intro x hx y hy z hz
    rw [linear_apply,linear_apply,pow_zero]
    by_cases e : x=y
    · rw [e,sub_self,zero_mul,zero_mul]
    · have ne : x+y+z-t ≠ 0 := sub_ne_zero.mpr (fun h => miss ⟨x,hx,y,hy,z,hz,e,h⟩)
      rw [ZMod.pow_card_sub_one_eq_one ne]
  have top := linear_top U V W t (N:=p-1) (by omega)
  rw [same,linear_small _ _ _ _ (by omega),mul_zero] at top
  exact mul_ne_zero (fact_ne (show p-1 < p by omega))
    (cast_ne (ea.trans_le ca) (eb.trans (ea.trans_le ca)) eb.ne') top.symm

theorem three_prime (hp : 5 ≤ p) (big : p+8 ≤ 3*A.card) (t : ZMod p) : Represents A t := by
  let a := (p+7)/3
  let b := a-1
  let c := p+2-a-b
  have ea : a < A.card := by unfold a; omega
  have eb : b < a := by dsimp [b,a]; omega
  have ec : c < b := by dsimp [c,b,a]; omega
  have eq : a+b+c=p+2 := by dsimp [c,b,a]; omega
  have pa : a < p := by unfold a; omega
  have pb := eb.trans pa
  have pc := ec.trans pb
  obtain ⟨U⟩ := read_exists ea
  obtain ⟨V⟩ := read_exists (eb.trans ea)
  obtain ⟨W⟩ := read_exists (ec.trans (eb.trans ea))
  by_contra miss
  have same : cube U V W (altTest t (p-1)) = cube U V W (altTest t 0) := by
    apply cube_agree
    intro x hx y hy z hz
    rw [alt_apply,alt_apply,pow_zero]
    by_cases e : x=y
    · simp [e]
    by_cases f : x=z
    · simp [f]
    by_cases g : y=z
    · simp [g]
    have ne : x+y+z-t ≠ 0 := sub_ne_zero.mpr (fun h => miss ⟨x,hx,y,hy,z,hz,e,f,g,h⟩)
    rw [ZMod.pow_card_sub_one_eq_one ne]
  have top := alt_top U V W t (N:=p-1) (by omega)
  rw [same,alt_small _ _ _ _ (by omega),mul_zero] at top
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fact_ne (show p-1 < p by omega))
    (cast_ne pa pb eb.ne')) (cast_ne pa pc (ec.trans eb).ne')) (cast_ne pb pc ec.ne') top.symm

#print axioms TripleCover.Full.ordinary_prime
#print axioms TripleCover.Full.two_prime
#print axioms TripleCover.Full.three_prime

end
end TripleCover.Full
