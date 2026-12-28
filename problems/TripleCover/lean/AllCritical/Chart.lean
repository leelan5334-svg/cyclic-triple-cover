import AllCritical.Prime
import Composite.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace TripleCover.Full
open Finset
open scoped Classical
noncomputable section

variable {n p : ℕ} {K : Type*} [AddCommGroup K] {f : ZMod n →+ K}

structure Chart (f : ZMod n →+ K) (p : ℕ) where
  base : K → ZMod n
  right : ∀ x, f (base x)=x
  inc : ZMod p →+ ZMod n
  inj : Function.Injective inc
  exact_ker : ∀ u, f u=0 ↔ ∃ i, inc i=u

theorem chart_exists [NeZero n] [Fintype K] (sur : Function.Surjective f)
    (size : Fintype.card (ZMod n)=Fintype.card K*p) : Nonempty (Chart f p) := by
  have num : Nat.card f.ker=p := by
    have e : cell f univ 0 = Sumset.pts f.ker := by
      ext a
      simp only [mem_cell,mem_univ,true_and,Sumset.mem_pts,AddMonoidHom.mem_ker]
    have h := uniform sur size 0
    rw [e] at h
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {x : ZMod n // x ∈ f.ker} = p
    rw [Fintype.card_subtype]
    exact h
  let e : ZMod p ≃+ f.ker := by
    rw [← num]
    exact zmodAddCyclicAddEquiv inferInstance
  let inc := (f.ker.subtype).comp e.toAddMonoidHom
  refine ⟨fun x => (sur x).choose,fun x => (sur x).choose_spec,inc,
    fun _ _ h => e.injective (Subtype.ext h),?_⟩
  intro u
  constructor
  · intro hu
    obtain ⟨i,eq⟩ := e.surjective ⟨u,hu⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

namespace Chart
variable (L : Chart f p)

def atPoint (x : K) (i : ZMod p) := L.base x+L.inc i

@[simp] theorem projection (x : K) (i : ZMod p) : f (L.atPoint x i)=x := by
  have zero := (L.exact_ker _).mpr ⟨i,rfl⟩
  rw [atPoint,map_add,L.right,zero,add_zero]

theorem injective (x : K) : Function.Injective (L.atPoint x) :=
  fun _ _ h => L.inj (add_left_cancel h)

theorem diff {x y : K} (h : x ≠ y) (i j : ZMod p) : L.atPoint x i ≠ L.atPoint y j := by
  intro he
  have := congrArg f he
  rw [projection,projection] at this
  contradiction

theorem target {x y z : K} {t : ZMod n} (eq : x+y+z=f t) :
    ∃ d : ZMod p, ∀ i j l, i+j+l=d → L.atPoint x i+L.atPoint y j+L.atPoint z l=t := by
  have in_ker : f (t-(L.base x+L.base y+L.base z))=0 := by
    rw [map_sub,map_add,map_add,L.right,L.right,L.right,eq,sub_self]
  obtain ⟨d,hd⟩ := (L.exact_ker _).mp in_ker
  refine ⟨d,?_⟩
  intro i j l es
  rw [← es,map_add,map_add] at hd
  unfold atPoint
  calc
    _ = (L.inc i+L.inc j+L.inc l)+(L.base x+L.base y+L.base z) := by abel
    _ = _ := by rw [hd,sub_add_cancel]

variable [NeZero p]

def entries (A : Finset (ZMod n)) (x : K) :=
  univ.filter fun i => L.atPoint x i ∈ A

@[simp] theorem entry {A : Finset (ZMod n)} {x : K} {i : ZMod p} :
    i ∈ L.entries A x ↔ L.atPoint x i ∈ A := by simp [entries]

theorem counts (A : Finset (ZMod n)) (x : K) :
    (L.entries A x).card = (cell f A x).card := by
  have eq : (L.entries A x).image (L.atPoint x)=cell f A x := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_cell.mpr ⟨L.entry.mp hi,L.projection x i⟩
    · intro ha
      obtain ⟨hi,hx⟩ := mem_cell.mp ha
      obtain ⟨i,e⟩ := (L.exact_ker (a-L.base x)).mp (by rw [map_sub,hx,L.right,sub_self])
      have he : L.atPoint x i=a := by rw [atPoint,e]; abel
      exact mem_image.mpr ⟨i,L.entry.mpr (by rwa [he]),he⟩
  rw [← eq,card_image_of_injective _ (L.injective x)]

end Chart
#print axioms TripleCover.Full.chart_exists
#print axioms TripleCover.Full.Chart.counts

end
end TripleCover.Full
