import AllCritical.Chart
import TripleCover.Collisions

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
variable {p q : ℕ} {t : ZMod q}

structure Profile (p : ℕ) (t : ZMod q) where
  w : ZMod q → ℕ
  cap : ∀ x, w x ≤ p
  distinct : ∀ x y z, 0 < w x → 0 < w y → 0 < w z → Different x y z →
    x+y+z=t → w x+w y+w z ≤ p+1
  double : ∀ x y, 0 < w y → x ≠ y → x+x+y=t → 2*w x+w y ≤ p+3
  triple : ∀ x, x+x+x=t → 3*w x ≤ p+7

namespace Profile
variable [NeZero q]
def mass (P : Profile p t) := ∑ x, P.w x
def level (P : Profile p t) (i : ℕ) := univ.filter fun x => i ≤ P.w x
def s (P : Profile p t) (i : ℕ) := (P.level i).card

variable {P : Profile p t} {i j : ℕ} {x : ZMod q}

@[simp] theorem mem_level : x ∈ P.level i ↔ i ≤ P.w x := by simp [level]
theorem nested (h : i ≤ j) : P.level j ⊆ P.level i :=
  fun _ e => mem_level.mpr (h.trans (mem_level.mp e))
theorem sizes (P : Profile p t) {i j : ℕ} (h : i ≤ j) : P.s j ≤ P.s i :=
  card_le_card (nested h)
theorem size_le (P : Profile p t) (i : ℕ) : P.s i ≤ q :=
  (card_le_univ _).trans_eq (ZMod.card _)
end Profile

section
variable {n : ℕ} [Fact p.Prime] {u : ZMod n} {A : Finset (ZMod n)}
variable {f : ZMod n →+ ZMod q} (L : Chart f p)
variable (miss : ¬Represents A u)

include miss L in
theorem distinct_bound {x y z : ZMod q}
    (hx : 0 < (cell f A x).card) (hy : 0 < (cell f A y).card)
    (hz : 0 < (cell f A z).card) (ne : Different x y z) (eq : x+y+z=f u) :
    (cell f A x).card+(cell f A y).card+(cell f A z).card ≤ p+1 := by
  by_contra! gt
  rw [← L.counts] at hx hy hz
  rw [← L.counts,← L.counts,← L.counts] at gt
  obtain ⟨d,add⟩ := L.target eq
  obtain ⟨a,ha,b,hb,c,hc,hs⟩ :=
    ordinary_prime (card_pos.mp hx) (card_pos.mp hy) (card_pos.mp hz) (by omega) d
  exact miss ⟨_,L.entry.mp ha,_,L.entry.mp hb,_,L.entry.mp hc,L.diff ne.1 a b,
    L.diff ne.2.1 a c,L.diff ne.2.2 b c,add _ _ _ hs⟩

include miss L in
theorem double_bound {x y : ZMod q} (hy : 0 < (cell f A y).card)
    (ne : x ≠ y) (eq : x+x+y=f u) :
    2*(cell f A x).card+(cell f A y).card ≤ p+3 := by
  by_contra! gt
  rw [← L.counts] at hy
  rw [← L.counts,← L.counts] at gt
  obtain ⟨d,add⟩ := L.target eq
  obtain ⟨a,ha,b,hb,c,hc,nab,hs⟩ :=
    two_prime (A:=L.entries A x) (card_pos.mp hy) (by omega) d
  exact miss ⟨_,L.entry.mp ha,_,L.entry.mp hb,_,L.entry.mp hc,fun e => nab (L.injective x e),
    L.diff ne a c,L.diff ne b c,add _ _ _ hs⟩

include miss L in
theorem triple_bound (hp : 5 ≤ p) {x : ZMod q} (eq : x+x+x=f u) :
    3*(cell f A x).card ≤ p+7 := by
  by_contra! gt
  rw [← L.counts] at gt
  obtain ⟨d,add⟩ := L.target eq
  obtain ⟨a,ha,b,hb,c,hc,nab,nac,nbc,hs⟩ := three_prime hp (A:=L.entries A x) (by omega) d
  exact miss ⟨_,L.entry.mp ha,_,L.entry.mp hb,_,L.entry.mp hc,fun e => nab (L.injective x e),
    fun e => nac (L.injective x e),fun e => nbc (L.injective x e),add _ _ _ hs⟩

theorem profile_exists [NeZero n] [NeZero q] (hp : 5 ≤ p) (sur : Function.Surjective f)
    (sz : n=q*p) (hm : ¬Represents A u) :
    ∃ P : Profile p (f u), P.mass=A.card ∧ ∀ x, P.w x=(cell f A x).card := by
  have size : Fintype.card (ZMod n)=Fintype.card (ZMod q)*p := by
    rwa [ZMod.card,ZMod.card]
  obtain ⟨J⟩ := chart_exists sur size
  exact ⟨⟨fun x => (cell f A x).card,cell_bound sur size A,
    fun _ _ _ => distinct_bound J hm,fun _ _ => double_bound J hm,fun _ => triple_bound J hm hp⟩,
    (total_cells f A).symm,fun _ => rfl⟩
end

#print axioms TripleCover.Full.profile_exists

end
end TripleCover.Full
