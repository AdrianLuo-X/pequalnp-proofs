import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5014_aux

def point (mask : ℕ) : Fin 7 → Bool := fun i => mask.testBit i.val

def code (p : Fin 7 → Bool) : ℕ := ∑ i : Fin 7, if p i = true then 2 ^ i.val else 0

def inHull (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 4,
    (∑ p ∈ R, c p) = 1 ∧
    ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0)) = (if x i then 1 else 0)

noncomputable def hull (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (inHull R) (fun x => Classical.propDecidable (inHull R x))
    Finset.univ

set_option maxRecDepth 4000 in
theorem separates (R : Finset (Fin 7 → Bool)) (mem₀ : point 0 ∈ R) (mem₁ : point 1 ∈ R)
    (mem₂ : point 2 ∈ R) (absent : point 3 ∉ R) : ¬ (R = hull R) := by
  classical
  let p₀ := point 0
  let p₁ := point 1
  let p₂ := point 2
  let p₃ := point 3
  have code₀ : code p₀ = 0 := by decide +kernel
  have code₁ : code p₁ = 1 := by decide +kernel
  have code₂ : code p₂ = 2 := by decide +kernel
  have ne₀₁ : p₀ ≠ p₁ := fun e => by
    have ec := congrArg code e
    rw [code₀, code₁] at ec
    exact (by decide : (0 : ℕ) ≠ 1) ec
  have ne₀₂ : p₀ ≠ p₂ := fun e => by
    have ec := congrArg code e
    rw [code₀, code₂] at ec
    exact (by decide : (0 : ℕ) ≠ 2) ec
  have ne₁₂ : p₁ ≠ p₂ := fun e => by
    have ec := congrArg code e
    rw [code₁, code₂] at ec
    exact (by decide : (1 : ℕ) ≠ 2) ec
  let support : Finset (Fin 7 → Bool) := {p₀, p₁, p₂}
  let coeff (p : Fin 7 → Bool) : ZMod 4 :=
    if p = p₀ then 3 else if p = p₁ ∨ p = p₂ then 1 else 0
  have coeff₀ : coeff p₀ = 3 := by simp [coeff]
  have coeff₁ : coeff p₁ = 1 := by simp [coeff, Ne.symm ne₀₁]
  have coeff₂ : coeff p₂ = 1 := by simp [coeff, Ne.symm ne₀₂]
  have coeff_off (p : Fin 7 → Bool) (out : p ∉ support) : coeff p = 0 := by
    have e₀ : p ≠ p₀ := fun h => out (by simp [support, h])
    have e₁ : p ≠ p₁ := fun h => out (by simp [support, h])
    have e₂ : p ≠ p₂ := fun h => out (by simp [support, h])
    simp [coeff, e₀, e₁, e₂]
  have subset : support ⊆ R := by
    intro p hp
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem₀
    · exact mem₁
    · exact mem₂
  have weighted (w : (Fin 7 → Bool) → ZMod 4) :
      (∑ p ∈ R, coeff p * w p) = 3 * w p₀ + (w p₁ + w p₂) := by
    calc
      (∑ p ∈ R, coeff p * w p) = ∑ p ∈ support, coeff p * w p :=
        (Finset.sum_subset subset (fun p _ out => by rw [coeff_off p out, zero_mul])).symm
      _ = 3 * w p₀ + (w p₁ + w p₂) := by
        have first : p₀ ∉ ({p₁, p₂} : Finset (Fin 7 → Bool)) := by simp [ne₀₁, ne₀₂]
        have second : p₁ ∉ ({p₂} : Finset (Fin 7 → Bool)) := by simp [ne₁₂]
        change (∑ p ∈ insert p₀ (insert p₁ {p₂}), coeff p * w p) = _
        rw [Finset.sum_insert first, Finset.sum_insert second, Finset.sum_singleton,
          coeff₀, coeff₁, coeff₂, one_mul, one_mul]
  have inHull₃ : inHull R p₃ := by
    refine ⟨coeff, ?_, ?_⟩
    · calc
        (∑ p ∈ R, coeff p) = (3 : ZMod 4) + (1 + 1) := by
          simpa only [mul_one] using weighted (fun _ => 1)
        _ = 1 := by decide +kernel
    · intro i
      rw [weighted (fun p => if p i then 1 else 0)]
      fin_cases i <;> decide +kernel
  have inside : p₃ ∈ hull R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inHull₃⟩
  intro h
  exact absent (h.symm ▸ inside)

end PEqualNP.Outside.L_lib_5014_aux

set_option maxRecDepth 4000 in
theorem PEqualNP.Outside.L_lib_5014 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 28, 36, 38, 39, 44, 48, 50, 51, 54, 56, 71, 73, 76, 77, 79, 83, 88, 89, 91, 99, 102, 103, 105, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  refine PEqualNP.Outside.L_lib_5014_aux.separates _ ?_ ?_ ?_ ?_
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide +kernel⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide +kernel⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide +kernel⟩
  · intro inRel
    have inList := (Finset.mem_filter.mp inRel).2.mpr rfl
    exact (by decide +kernel : ¬ _) inList
