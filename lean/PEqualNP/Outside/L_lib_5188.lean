import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5188

abbrev Lab5188Point := Fin 7 → Bool

def lab5188Point (n : Nat) : Lab5188Point := fun i => n.testBit i.val

def lab5188Bit (b : Bool) : ZMod 4 := if b then 1 else 0

def lab5188Support : Finset Lab5188Point := {lab5188Point 0, lab5188Point 2, lab5188Point 3}

def lab5188Coeff (p : Lab5188Point) : ZMod 4 :=
  if p = lab5188Point 0 then 1 else if p = lab5188Point 2 then 3 else if p = lab5188Point 3 then 1 else 0

lemma coeff_off_support {p : Lab5188Point} (hp : p ∉ lab5188Support) : lab5188Coeff p = 0 := by
  simp only [lab5188Support, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [lab5188Coeff, hp.1, hp.2.1, hp.2.2]

theorem coefficientSums (R : Finset Lab5188Point) (h0 : lab5188Point 0 ∈ R) (h2 : lab5188Point 2 ∈ R) (h3 : lab5188Point 3 ∈ R) :
    (∑ p ∈ R, lab5188Coeff p) = 1 ∧
      ∀ i, (∑ p ∈ R, lab5188Coeff p * lab5188Bit (p i)) = lab5188Bit (lab5188Point 1 i) := by
  have subset : lab5188Support ⊆ R := by
    simpa [lab5188Support, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro h0 (And.intro h2 h3)
  constructor
  · rw [← Finset.sum_subset (f := lab5188Coeff) subset (fun _ _ hp => coeff_off_support hp)]
    decide
  · intro i
    rw [← Finset.sum_subset (f := fun p => lab5188Coeff p * lab5188Bit (p i)) subset
      (fun _ _ hp => by rw [coeff_off_support hp, zero_mul])]
    fin_cases i <;> decide

def lab5188Relation : Finset Lab5188Point :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

theorem pointMembership :
    lab5188Point 0 ∈ lab5188Relation ∧ lab5188Point 2 ∈ lab5188Relation ∧
    lab5188Point 3 ∈ lab5188Relation ∧ lab5188Point 1 ∉ lab5188Relation := by
  simp only [lab5188Relation, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

def lab5188InHull (x : Lab5188Point) : Prop :=
  ∃ c : Lab5188Point → ZMod 4,
    (∑ p ∈ lab5188Relation, c p) = 1 ∧
    ∀ i, (∑ p ∈ lab5188Relation, c p * lab5188Bit (p i)) = lab5188Bit (x i)

noncomputable def lab5188Hull : Finset Lab5188Point :=
  @Finset.filter _ lab5188InHull (fun _ => Classical.propDecidable _) Finset.univ

theorem explicitHullPoint : lab5188Point 1 ∈ lab5188Hull := by
  have h : lab5188InHull (lab5188Point 1) := ⟨lab5188Coeff,
    coefficientSums lab5188Relation pointMembership.1 pointMembership.2.1 pointMembership.2.2.1⟩
  exact (@Finset.mem_filter _ lab5188InHull (fun _ => Classical.propDecidable _)
    Finset.univ (lab5188Point 1)).mpr ⟨Finset.mem_univ _, h⟩

end PEqualNP.Outside.L_lib_5188

open PEqualNP.Outside.L_lib_5188

theorem PEqualNP.Outside.L_lib_5188 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  change ¬ lab5188Relation = lab5188Hull
  intro h
  exact pointMembership.2.2.2
    ((congrArg (fun T : Finset Lab5188Point => lab5188Point 1 ∈ T) h).mpr explicitHullPoint)
