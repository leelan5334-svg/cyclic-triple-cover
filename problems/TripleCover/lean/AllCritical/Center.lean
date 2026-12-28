import AllCritical.Descend
import AllCritical.Pairing

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {p q k c σ m a d : ℕ} [NeZero q] {t : ZMod q}
variable {P : Profile p t} {H : AddSubgroup (ZMod q)}

structure Center (P : Profile p t) (k c : ℕ) (H : AddSubgroup (ZMod q)) (σ m a d : ℕ) : Prop where
  tight : Tight (P.level k) (P.level (k+1)) (P.level (2*k+c+1)) t H σ
  eq : fill H (P.level k)=fill H (P.level (k+1))
  support : P.level 1 ⊆ fill H (P.level k)
  size : q=m*(pts H).card
  proper : 1 < m
  nleft : (fill H (P.level k)).card=a*(pts H).card
  nright : (fill H (P.level (2*k+c+1))).card=d*(pts H).card
  rel : 2*a+d=m+1
  le : d ≤ a

theorem get_center (P : Profile p t) (pc : p=3*k+c) (hk : 1 ≤ k) (cc : c=1 ∨ c=2)
    (odd : Odd q) (non : (P.level (2*k+c+1)).Nonempty)
    (high : q+2 ≤ P.s k+P.s (k+1)+P.s (2*k+c+1)) :
    ∃ H σ m a d, Center P k c H σ m a d ∧ 2 ≤ σ := by
  let b := 2*k+c+1
  have miss := no_mixed P (i:=k) (j:=k+1) (v:=b) hk (by omega) (by unfold b; omega)
    (by unfold b; omega) (by unfold b; omega) (by unfold b; omega) (by unfold b; omega)
  have yx : P.level (k+1) ⊆ P.level k := Profile.nested (by omega)
  have wy : P.level b ⊆ P.level (k+1) := Profile.nested (by unfold b; omega)
  have ny := non.mono wy
  obtain ⟨H,σ,h⟩ := Tight.make (ny.mono yx) ny non miss (by
    rw [ZMod.card]; unfold Profile.s at high; omega)
  have two : 2 ≤ σ := by
    have u := h.size
    rw [ZMod.card] at u
    unfold Profile.s at high
    omega
  have same := h.first_equal two yx (no_two_low P hk (by omega) (by omega) (by omega))
  have sup := h.support (S:=P.level 1) (fun e => double_inj odd e) two same (wy.trans yx)
    (no_separate P (by omega) hk (by omega) (by omega))
  obtain ⟨m,a,d,lt,sz,u,v,l,e⟩ := h.shape same (wy.trans yx)
  rw [ZMod.card] at sz
  exact ⟨H,σ,m,a,d,⟨h,same,sup,sz,lt,u,v,l,e⟩,two⟩

namespace Center
theorem sizes (u : Center P k c H σ m a d) :
    P.s k ≤ a*(pts H).card ∧ P.s (2*k+c+1) ≤ d*(pts H).card ∧
    P.s k+P.s (k+1)+P.s (2*k+c+1)=q+σ ∧ σ ≤ (pts H).card := by
  have size := u.tight.size
  rw [ZMod.card] at size
  exact ⟨(card_le_card (subset_fill _ _)).trans_eq u.nleft,
    (card_le_card (subset_fill _ _)).trans_eq u.nright,size,u.tight.upper⟩

theorem extra (u : Center P k 2 H σ m a d) (pc : p=3*k+2)
    (hk : 1 ≤ k) (odd : Odd q) (large : 4 ≤ σ) :
    P.s (k+3) ≤ d*(pts H).card := by
  have sub := u.tight.contains_separate (S:=P.level (k+3)) (fun e => double_inj odd e)
    large (no_separate P hk (by omega) (by omega) (by omega))
  exact (card_le_card sub).trans_eq u.nright

theorem descend (u : Center P k c H σ m a d) (des : Descends P)
    (shape : a=d+1) {b : ℕ} (ih : Upper ((pts H).card*p) b) :
    P.mass ≤ d*(pts H).card*p+b := by
  have one : (fill H (P.level k)).card =
      (fill H (P.level (2*k+c+1))).card+(pts H).card := by
    rw [u.nleft,u.nright,shape,Nat.add_one_mul]
  have h := collapse_count des u.tight u.eq (Profile.nested (by omega)) one u.support ih
  rwa [u.nright] at h

end Center

#print axioms TripleCover.Full.get_center
#print axioms TripleCover.Full.Center.extra
#print axioms TripleCover.Full.Center.descend

end
end TripleCover.Full
