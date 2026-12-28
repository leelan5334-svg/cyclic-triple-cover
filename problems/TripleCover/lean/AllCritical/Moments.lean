import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section
open Polynomial
variable {F : Type*} [Field F] {A B C : Finset F} {a b c : ℕ}

/-- Extract the coefficient of degree a, consulting only the values on A. -/
structure Read (A : Finset F) (a : ℕ) where
  lin : (F → F) →ₗ[F] F
  agree : ∀ f g : F → F, (∀ x ∈ A, f x=g x) → lin f=lin g
  power : ∀ i : ℕ, i ≤ a → lin (fun x => x^i) = if i=a then 1 else 0

theorem read_exists (h : a < A.card) : Nonempty (Read A a) := by
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show a+1 ≤ A.card from h)
  let lin := (Polynomial.lcoeff F a).comp (Lagrange.interpolate S id)
  refine ⟨lin,?_,?_⟩
  · intro f g eq
    exact congrArg (Polynomial.lcoeff F a)
      (Lagrange.interpolate_eq_of_values_eq_on f g (fun i hi => eq i (sub hi)))
  · intro i hi
    have deg : (X^i : F[X]).degree < S.card := by
      rw [degree_X_pow,sz]
      exact_mod_cast (show i < a+1 by omega)
    have he : (X^i : F[X]) = Lagrange.interpolate S id (fun x => x^i) :=
      Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) deg (by intro x _; simp)
    unfold lin
    simp only [LinearMap.comp_apply,← he,Polynomial.lcoeff_apply,coeff_X_pow,eq_comm]

variable (U : Read A a) (V : Read B b) (W : Read C c)

def cube : (F → F → F → F) →ₗ[F] F where
  toFun P := U.lin (fun x => V.lin (fun y => W.lin (P x y)))
  map_add' P Q := by
    change U.lin (fun x => V.lin (fun y => W.lin (P x y + Q x y))) = _
    simp only [map_add]
    simp_rw [← Pi.add_def,map_add]
    exact map_add U.lin (fun x => V.lin fun y => W.lin (P x y)) (fun x => V.lin fun y => W.lin (Q x y))
  map_smul' d P := by
    change U.lin (fun x => V.lin (fun y => W.lin (d • P x y))) = _
    simp only [map_smul]
    simp_rw [← Pi.smul_def,map_smul]
    exact map_smul U.lin d (fun x => V.lin fun y => W.lin (P x y))

theorem cube_apply (P : F → F → F → F) :
    cube U V W P=U.lin (fun x => V.lin (fun y => W.lin (P x y))) := rfl

theorem cube_agree {P Q : F → F → F → F}
    (same : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, P x y z=Q x y z) :
    cube U V W P=cube U V W Q :=
  U.agree _ _ fun x hx => V.agree _ _ fun y hy => W.agree _ _ (same x hx y hy)

theorem cube_product (f g h : F → F) :
    cube U V W (fun x y z => f x*g y*h z) = U.lin f * V.lin g * W.lin h := by
  have step {S : Finset F} {k : ℕ} (T : Read S k) (f : F → F) (d : F) :
      T.lin (fun x => f x*d) = T.lin f*d := by
    rw [show (fun x => f x*d) = d • f by funext x; simp [mul_comm],map_smul,smul_eq_mul,mul_comm]
  have aux (x y : F) : W.lin (fun z => f x*g y*h z) = f x*g y*W.lin h :=
    map_smul W.lin (f x*g y) h
  have mid (x : F) : V.lin (fun y => f x*g y*W.lin h) = f x*(V.lin g*W.lin h) := by
    rw [show (fun y => f x*g y*W.lin h)=f x • (fun y => g y*W.lin h) by
      funext y; simp [mul_assoc],map_smul,smul_eq_mul,step]
  rw [cube_apply]
  simp_rw [aux,mid]
  rw [step,mul_assoc]

#print axioms TripleCover.Full.read_exists
#print axioms TripleCover.Full.cube_product

end
end TripleCover.Full
