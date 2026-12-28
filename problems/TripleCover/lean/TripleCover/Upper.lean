import TripleCover.Diagonal
import TripleCover.Enlarge

/-! The covering bound for every power of three. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 900000 in
theorem power_step (k : ℕ) (A : Finset (ZMod (3*3^k))) (large : 3^k+4 ≤ A.card) :
    Covers A := by
  intro t
  by_contra miss
  have odd : Odd ((3:ℕ)^k) := (by decide : Odd (3:ℕ)).pow
  have bad := no_projected_sum odd miss large
  have nw := third_nonempty odd miss large
  have yx : layer A 2 ⊆ layer A 1 := layers_nested (by decide)
  have wy : layer A 3 ⊆ layer A 2 := layers_nested (by decide)
  have ny := nw.mono wy
  obtain ⟨j,h,near,gap⟩ := first_gap (k:=k) (ny.mono yx) ny nw bad
  obtain ⟨d,hd⟩ := (show ∃ d, 3^k=3^(j+1)*d from h)
  have size : Fintype.card (ZMod (3^k)) = Fintype.card (ZMod (3^(j+1))) * d := by
    rwa [ZMod.card,ZMod.card]
  have enough : Fintype.card (ZMod (3^k))+4 ≤
      (layer A 1).card+(layer A 2).card+(layer A 3).card := by
    rwa [ZMod.card,level_count]
  have three : 3 ∣ Fintype.card (ZMod (3^(j+1))) := by
    rw [ZMod.card,pow_succ]
    exact dvd_mul_left _ _
  rcases enlarge (f:=proj h) (t:=down (3^k) t) (X:=layer A 1) (Y:=layer A 2)
      (W:=layer A 3) (h:=d) (fun e => double_inj odd e) (onto h) size three enough yx wy
      (by convert near using 1 <;> congr 1 <;> exact Subsingleton.elim _ _)
      (by convert gap using 2 <;> congr 1 <;> exact Subsingleton.elim _ _) with a|b
  · exact miss (one_one_three a)
  · exact miss (one_two_two b)

theorem power_upper (r : ℕ) (hr : 1 ≤ r) (A : Finset (ZMod (3^r)))
    (h : 3^(r-1)+4 ≤ A.card) : Covers A := by
  cases r with
  | zero => omega
  | succ k =>
    have step : ∀ B : Finset (ZMod (3^(k+1))), 3^k+4 ≤ B.card → Covers B := by
      rw [pow_succ']
      exact power_step k
    exact step A h

#print axioms TripleCover.power_step
#print axioms TripleCover.power_upper
end
end TripleCover
