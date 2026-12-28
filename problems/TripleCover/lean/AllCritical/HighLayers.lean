import AllCritical.Packets

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q i D k : ℕ} {t : ZMod q}

theorem three_inj (free : ¬3 ∣ q) {x y : ZMod q} (eq : x+x+x=y+y+y) : x=y := by
  have h := (ZMod.isUnit_iff_coprime 3 q).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr free)
  apply h.mul_right_inj.mp
  rw [Nat.cast_ofNat]
  linear_combination eq

variable [NeZero q] (P : Profile p t)

theorem ordinary_small (ib : IndexBound q D) {S : Finset (ZMod q)} (miss : ¬Trio S S S t) :
    3*S.card ≤ q+D := by
  by_contra! high
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨H,σ,h⟩ := Tight.make ne ne ne miss (by rw [ZMod.card]; omega)
  have := h.equal_index (D:=D) (by rwa [ZMod.card]) rfl rfl
  have size := h.size
  rw [ZMod.card] at size
  omega

theorem high_cap (ib : IndexBound q D) (high : p+8 ≤ 3*i) :
    3*P.s i ≤ q+D :=
  ordinary_small (t:=t) ib (no_mixed P (i:=i) (by omega) le_rfl le_rfl
    (by omega) (by omega) (by omega) high)

theorem middle_cap (free : ¬3 ∣ q) (ib : IndexBound q D) (high : p+4 ≤ 3*i) :
    3*P.s i ≤ q+max 2 D := by
  by_cases hit : Trio (P.level i) (P.level i) (P.level i) t
  · obtain ⟨x,hx,y,hy,w,hw,eq⟩ := hit
    obtain ⟨ex,ey⟩ := only_diag P high hx hy hw eq
    subst x
    subst y
    have thin : ∀ a ∈ P.level i, ∀ b ∈ P.level i, ∀ c ∈ P.level i, a+b+c=t →
        a=w ∧ b=w ∧ c=w := by
      intro a ha b hb c hc e
      obtain ⟨ac,bc⟩ := only_diag P high ha hb hc e
      subst a
      subst b
      have := three_inj free (e.trans eq.symm)
      exact ⟨this,this,this⟩
    have small := packing (reach_zero q) hw hw hw (by rw [eq,sub_self]) thin
    rw [ZMod.card,ite_eq_left rfl] at small
    unfold Profile.s
    omega
  have := ordinary_small ib hit
  unfold Profile.s
  omega

theorem middle_pos (free : ¬3 ∣ q) (ib : IndexBound q D) (high : p+4 ≤ 3*i)
    (real : ∃ d, q=d*D ∧ d%3=2) : 3*P.s i ≤ q+D := by
  have h := middle_cap P free ib high
  obtain ⟨d,e,r⟩ := real
  have nq := NeZero.ne q
  rcases (show D=0 ∨ D=1 ∨ 2 ≤ D by omega) with x|x|x
  · simp [x] at e
    contradiction
  · rw [x,mul_one] at e
    omega
  · omega

theorem level_induction (pc : p=3*k+1)
    {f : ℕ} (ih : ∀ S : Finset (ZMod q), f < S.card → Covers S) :
    P.s (k+1) ≤ f := by
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,eq⟩ := ih (P.level (k+1)) gt t
  exact no_separate P (i:=k+1) (j:=k+1) (v:=k+1) (by omega) (by omega) (by omega) (by omega)
    ⟨x,hx,y,hy,z,hz,⟨xy,xz,yz⟩,eq⟩

#print axioms TripleCover.Full.middle_pos
#print axioms TripleCover.Full.level_induction

end
end TripleCover.Full
