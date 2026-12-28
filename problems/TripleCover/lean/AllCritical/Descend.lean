import AllCritical.Collapse
import AllCritical.Local
import Composite.Witnesses

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

open Sumset
variable {n p q : ℕ} {K : Type*} [AddCommGroup K]

def Upper (n b : ℕ) := ∀ S : Finset (ZMod n), b < S.card → Covers S

theorem restrict_one [NeZero n] [NeZero p] [Fintype K] {f : ZMod n →+ K}
    (sur : Function.Surjective f) (size : Fintype.card (ZMod n)=Fintype.card K*p)
    {A : Finset (ZMod n)} {u : ZMod n} (miss : ¬Represents A u)
    {a : K} (eq : a+a+a=f u) {b : ℕ} (small : Upper p b) :
    (cell f A a).card ≤ b := by
  obtain ⟨L⟩ := chart_exists sur size
  by_contra! gt
  rw [← L.counts] at gt
  obtain ⟨d,e⟩ := L.target eq
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk,s⟩ := small _ gt d
  exact miss ⟨_,L.entry.mp hi,_,L.entry.mp hj,_,L.entry.mp hk,
    fun h => ij (L.injective a h),fun h => ik (L.injective a h),
    fun h => jk (L.injective a h),e _ _ _ s⟩

variable [NeZero q] {t : ZMod q}

def Descends (P : Profile p t) :=
  ∀ (H : AddSubgroup (ZMod q)) (S : Finset (ZMod q)) (a : ZMod q) (b : ℕ),
    P.level 1 ⊆ S ∪ orb H a →
    quotientMap H a+quotientMap H a+quotientMap H a=quotientMap H t →
    Upper ((pts H).card*p) b → P.mass ≤ S.card*p+b

theorem real_profile [NeZero n] [Fact p.Prime] {u : ZMod n} {A : Finset (ZMod n)}
    (hp : 5 ≤ p) (sz : n=q*p) (miss : ¬Represents A u) :
    ∃ t : ZMod q, ∃ P : Profile p t, P.mass=A.card ∧ Descends P := by
  let f := proj (show q ∣ n from ⟨p,sz⟩)
  have sur : Function.Surjective f := onto _
  obtain ⟨P,pm,weights⟩ := profile_exists hp sur sz miss
  refine ⟨f u,P,pm,?_⟩
  intro H S a b sub point ih
  let g := (quotientMap H).comp f
  have onto' : Function.Surjective g := (qsur H).comp sur
  have sz₁ : Fintype.card (ZMod n)=Fintype.card (ZMod q)*p := by
    rwa [ZMod.card,ZMod.card]
  have sz₂ : Fintype.card (ZMod n)=Fintype.card (ZMod q ⧸ H)*((pts H).card*p) := by
    rw [sz₁,quotient_size H,Nat.mul_assoc]
  have : NeZero ((pts H).card*p) := ⟨Nat.ne_of_gt (Nat.mul_pos (pts_pos H) (by omega))⟩
  have bound := restrict_one onto' sz₂ miss (a:=quotientMap H a) point ih
  have incl : A ⊆ Composite.pull f S ∪ cell g A (quotientMap H a) := by
    intro x hx
    have hx' : f x ∈ P.level 1 := by
      rw [Profile.mem_level,weights]
      exact card_pos.mpr ⟨x,mem_cell.mpr ⟨hx,rfl⟩⟩
    rcases mem_union.mp (sub hx') with left|right
    · exact mem_union_left _ (Composite.in_pull.mpr left)
    · exact mem_union_right _ (mem_cell.mpr ⟨hx,qeq.mpr (mem_orb.mp right)⟩)
  have count := (card_le_card incl).trans (card_union_le _ _)
  rw [Composite.pull_count sur sz₁] at count
  omega

theorem collapse_count {P : Profile p t} (des : Descends P)
    {H : AddSubgroup (ZMod q)} {X Y W : Finset (ZMod q)} {σ b : ℕ}
    (h : Tight X Y W t H σ) (same : fill H X=fill H Y) (wx : W ⊆ X)
    (one : (fill H X).card=(fill H W).card+(pts H).card)
    (support : P.level 1 ⊆ fill H X) (ih : Upper ((pts H).card*p) b) :
    P.mass ≤ (fill H W).card*p+b := by
  obtain ⟨a,sub,point⟩ := h.collapse same wx one
  refine des H _ a _ (support.trans ?_) point ih
  convert sub using 1; congr 2; exact Subsingleton.elim _ _

#print axioms TripleCover.Full.real_profile
#print axioms TripleCover.Full.collapse_count

end
end TripleCover.Full
