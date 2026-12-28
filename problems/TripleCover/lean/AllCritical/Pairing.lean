import AllCritical.HighLayers

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

variable {p q k R : ℕ} [NeZero q] {t x : ZMod q} (P : Profile p t)

theorem paired_mass (x : ZMod q) :
    2*P.mass=∑ y, (P.w y+P.w (t-x-y)) := by
  have e : (∑ y, P.w (t-x-y)) = ∑ y, P.w y := by
    refine sum_bij' (fun y _ => t-x-y) (fun y _ => t-x-y)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ => sub_sub_cancel _ _
    · exact fun _ _ => sub_sub_cancel _ _
  rw [sum_add_distrib,e,two_mul]
  rfl

theorem once {P : ZMod q → Prop} [DecidablePred P]
    (unique : ∀ a b, P a → P b → a=b) :
    (∑ y, if P y then (1:ℕ) else 0) ≤ 1 := by
  rw [sum_boole,Nat.cast_id]
  exact card_le_one.mpr fun a ha b hb => unique a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

omit [NeZero q] in
theorem pair_estimate (cap : ∀ y, P.w y ≤ R) (pos : 0 < P.w x) (low : p+1 ≤ R+P.w x)
    {y z : ZMod q} (eq : x+y+z=t) : P.w y+P.w z ≤ R+
      2*(if x=y then 1 else 0)+2*(if x=z then 1 else 0)+2*(if y=z then 1 else 0) := by
  have cy := cap y
  have cz := cap z
  by_cases py : 0 < P.w y
  · by_cases pz : 0 < P.w z
    · by_cases a : x=y
      · subst y
        by_cases b : x=z
        · subst z
          have := P.triple _ eq
          simp only [ite_true]
          omega
        have := P.double _ _ pz b eq
        simp only [ite_true,ite_eq_right b]
        omega
      by_cases b : x=z
      · subst z
        have := P.double _ _ py a (by rw [← eq]; abel)
        simp only [ite_true]
        omega
      by_cases c : y=z
      · subst z
        have := P.double _ _ pos (Ne.symm a) (by rw [← eq]; abel)
        simp only [ite_true]
        omega
      have := P.distinct _ _ _ pos py pz ⟨a,b,c⟩ eq
      omega
    · omega
  · omega

theorem paired_bound (odd : Odd q) (cap : ∀ y, P.w y ≤ R) (pos : 0 < P.w x)
    (low : p+1 ≤ R+P.w x) : 2*P.mass ≤ q*R+6 := by
  have step (y) (_ : y ∈ (univ : Finset (ZMod q))) := pair_estimate P cap pos low
    (y:=y) (z:=t-x-y) (by abel)
  rw [paired_mass P x]
  refine (sum_le_sum step).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id]
  have one := once (P:=fun y : ZMod q => x=y) (fun _ _ a b => a.symm.trans b)
  have two := once (P:=fun y : ZMod q => x=t-x-y)
    (fun _ _ a b => sub_right_inj.mp (a.symm.trans b))
  have three := once (P:=fun y : ZMod q => y=t-x-y) (fun a b ha hb =>
    double_inj odd (by
      have ea : a+a=t-x := by nth_rw 2 [ha]; abel
      have eb : b+b=t-x := by nth_rw 2 [hb]; abel
      rw [ea,eb]))
  omega

theorem full_pair (cap : ∀ y, P.w y ≤ R) (val : P.w x=R) (pos : 0<R) (low : p+3 ≤ 2*R)
    (far : x+x+x ≠ t) : 2*P.mass ≤ q*R := by
  have bound (y z : ZMod q) (eq : x+y+z=t) : P.w y+P.w z ≤ R := by
    have cy := cap y
    have cz := cap z
    by_cases py : 0 < P.w y
    · by_cases pz : 0 < P.w z
      · by_cases a : x=y
        · subst y
          have b : x ≠ z := fun e => far (by rwa [← e] at eq)
          have := P.double _ _ pz b eq
          omega
        by_cases b : x=z
        · subst z
          have := P.double _ _ py a (by rw [← eq]; abel)
          omega
        by_cases c : y=z
        · subst z
          have := P.double _ _ (show 0 < P.w x by omega) (Ne.symm a) (by rw [← eq]; abel)
          omega
        have := P.distinct _ _ _ (by omega) py pz ⟨a,b,c⟩ eq
        omega
      · omega
    · omega
  rw [paired_mass P x]
  refine (sum_le_sum (s:=univ) (fun y _ => bound y (t-x-y) (by abel))).trans_eq ?_
  simp

theorem five_center (odd : Odd q) (five : p=5) (hi : P.w x=4)
    (others : ∀ y, y ≠ x → P.w y ≤ 3) (eq : x+x+x=t) : 2*P.mass ≤ q*3+5 := by
  have estimate (y : ZMod q) (_ : y ∈ (univ : Finset (ZMod q))) :
      P.w y+P.w (t-x-y) ≤ 3+5*(if x=y then 1 else 0) := by
    by_cases xy : x=y
    · subst y
      rw [show t-x-x=x by rw [← eq]; abel,hi,ite_eq_left rfl]
    rw [ite_eq_right xy]
    let z := t-x-y
    have e : x+y+z=t := by dsimp [z]; abel
    have xz : x ≠ z := by
      intro h
      have ce : x+y+x=x+x+x := by rwa [← h,← eq] at e
      exact xy (add_left_cancel (add_right_cancel ce)).symm
    have yz : y ≠ z := by
      intro h
      rw [← h,← eq,add_assoc,add_assoc] at e
      exact xy (double_inj odd (add_left_cancel e)).symm
    have cy := others y (Ne.symm xy)
    have cz := others z (Ne.symm xz)
    change P.w y+P.w z ≤ _
    by_cases py : 0 < P.w y
    · by_cases pz : 0 < P.w z
      · have := P.distinct _ _ _ (by omega) py pz ⟨xy,xz,yz⟩ e
        omega
      · omega
    · omega
  rw [paired_mass P x]
  refine (sum_le_sum estimate).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id]
  have := once (P:=fun y : ZMod q => x=y) (fun _ _ a b => a.symm.trans b)
  omega

#print axioms TripleCover.Full.paired_bound
#print axioms TripleCover.Full.full_pair
#print axioms TripleCover.Full.five_center

end
end TripleCover.Full
