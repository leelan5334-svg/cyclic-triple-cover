import TripleCover.LevelSets

/-! The lower example contains all three lifts of each of the first d+1
residues modulo q=3d. It misses 2q modulo 3q. -/
namespace TripleCover
open Finset
open scoped Classical
noncomputable section
variable {q d : ℕ} [NeZero q]

def initial (q d : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter fun x => x.val ≤ d
def exampleSet (q d : ℕ) [NeZero q] :=
  (univ : Finset (ZMod (3*q))).filter fun a => down q a ∈ initial q d

@[simp] theorem mem_initial {x : ZMod q} : x ∈ initial q d ↔ x.val ≤ d := by simp [initial]

@[simp] theorem mem_example {a : ZMod (3*q)} : a ∈ exampleSet q d ↔ (down q a).val ≤ d := by
  simp [exampleSet]

theorem initial_size (hd : d < q) : (initial q d).card=d+1 := by
  have h : (initial q d).image ZMod.val = range (d+1) := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Nat.lt_succ_iff.mpr (mem_initial.mp hx)
    · intro h
      have eq : (i : ZMod q).val=i := ZMod.val_natCast_of_lt (by omega)
      exact ⟨i,mem_initial.mpr (by omega),eq⟩
  have c := congrArg Finset.card h
  rwa [card_image_of_injective _ (ZMod.val_injective _),card_range] at c

theorem example_size (hd : q=3*d) : (exampleSet q d).card=q+3 := by
  have pos := NeZero.pos q
  have maps : (exampleSet q d : Set (ZMod (3*q))).MapsTo (down q) (initial q d) :=
    fun _ ha => (mem_filter.mp ha).2
  have each (i) (hi : i ∈ initial q d) :
      ((exampleSet q d).filter (fun a => down q a=i)).card=3 := by
    have eq : (exampleSet q d).filter (fun a => down q a=i) = cell (down q) univ i := by
      ext a
      rw [mem_filter,mem_cell]
      exact ⟨fun h => ⟨mem_univ _,h.2⟩,
        fun h => ⟨mem_filter.mpr ⟨h.1,by rw [h.2]; exact hi⟩,h.2⟩⟩
    rw [eq,all_three]
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id,
    initial_size (by omega)]
  omega

theorem small_diagonal (hd : q=3*d) {x y w : ZMod q} (hx : x.val ≤ d)
    (hy : y.val ≤ d) (hw : w.val ≤ d) (hs : x+y+w=0) : y=x ∧ w=x := by
  have dv : q ∣ x.val+y.val+w.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hs
  have ends : x.val+y.val+w.val=0 ∨ x.val+y.val+w.val=q := by
    by_cases z : x.val+y.val+w.val=0
    · exact .inl z
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv
      omega
  exact ⟨ZMod.val_injective _ (by omega),ZMod.val_injective _ (by omega)⟩

theorem misses_twice (hd : q=3*d) :
    ¬Represents (exampleSet q d) ((2*q : ℕ) : ZMod (3*q)) := by
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,sum⟩
  have projected : down q a+down q b+down q c=0 := by
    rw [← map_add,← map_add,sum,down,proj_nat,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_left _ _
  have ha := mem_example.mp ha
  obtain ⟨pb,pc⟩ := small_diagonal hd ha (mem_example.mp hb) (mem_example.mp hc) projected
  have trip := triple_in_cell ab ac bc pb pc
  have lift : 3*((down q a).val : ZMod (3*q))=3*a := by
    rw [three_eq]
    rw [down,proj_nat,ZMod.natCast_zmod_val]
  have e : ((3*(down q a).val : ℕ) : ZMod (3*q))=((2*q : ℕ) : ZMod (3*q)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,lift,← trip,sum]
  have pos := NeZero.pos q
  have compare := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at compare
  omega

theorem lower_example (hd : q=3*d) :
    ∃ A : Finset (ZMod (3*q)), A.card+1=q+4 ∧ ¬Covers A := by
  refine ⟨exampleSet q d,by rw [example_size hd],?_⟩
  exact fun cover => misses_twice hd (cover _)

#print axioms TripleCover.example_size
#print axioms TripleCover.misses_twice
#print axioms TripleCover.lower_example
end
end TripleCover
