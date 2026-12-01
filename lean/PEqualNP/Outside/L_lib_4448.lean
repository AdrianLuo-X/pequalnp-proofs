import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4448 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  let code (p : Fin 4 → Bool) : ℕ :=
    ∑ i : Fin 4, if p i = true then 2 ^ i.val else 0
  let relation : Finset (Fin 4 → Bool) := Finset.univ.filter
    (fun p => (code p ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset ℕ) ↔ (1 : ℕ) = 1))
  let bit (b : Bool) : ZMod 3 := if b then 1 else 0
  let inHull (p : Fin 4 → Bool) : Prop :=
    ∃ c : (Fin 4 → Bool) → ZMod 3,
      (∑ q ∈ relation, c q) = 1 ∧ ∀ i, (∑ q ∈ relation, c q * bit (q i)) = bit (p i)
  let hullSet : Finset (Fin 4 → Bool) :=
    @Finset.filter _ inHull (fun p => Classical.propDecidable (inHull p)) Finset.univ
  change ¬ (relation = hullSet)
  let point (n : ℕ) : Fin 4 → Bool := fun i => n.testBit i.val
  let p₀ := point 0
  let p₂ := point 2
  let p₆ := point 6
  let x := point 4
  have p₀mem : p₀ ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have p₂mem : p₂ ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have p₆mem : p₆ ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have absent : x ∉ relation := by
    intro h
    exact (by decide +kernel : ¬ (code x ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset ℕ)))
      ((Finset.mem_filter.mp h).2.mpr rfl)
  have ne₀₂ : p₀ ≠ p₂ := by decide +kernel
  have ne₀₆ : p₀ ≠ p₆ := by decide +kernel
  have ne₂₆ : p₂ ≠ p₆ := by decide +kernel
  classical
  let support : Finset (Fin 4 → Bool) := {p₀, p₂, p₆}
  let coeff (p : Fin 4 → Bool) : ZMod 3 :=
    if p = p₀ then 1 else if p = p₂ then 2 else if p = p₆ then 1 else 0
  have coeff₀ : coeff p₀ = 1 := by simp [coeff]
  have coeff₂ : coeff p₂ = 2 := by simp [coeff, Ne.symm ne₀₂]
  have coeff₆ : coeff p₆ = 1 := by simp [coeff, Ne.symm ne₀₆, Ne.symm ne₂₆]
  have subset : support ⊆ relation := by
    intro q hq
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact p₀mem
    · exact p₂mem
    · exact p₆mem
  have weight (w : (Fin 4 → Bool) → ZMod 3) :
      (∑ p ∈ relation, coeff p * w p) = w p₀ + (2 * w p₂ + w p₆) := by
    calc
      (∑ p ∈ relation, coeff p * w p) = ∑ p ∈ support, coeff p * w p := by
        symm
        apply Finset.sum_subset subset
        intro p _ out
        have h₀ : p ≠ p₀ := fun e => out (by simp [support, e])
        have h₂ : p ≠ p₂ := fun e => out (by simp [support, e])
        have h₆ : p ≠ p₆ := fun e => out (by simp [support, e])
        simp [coeff, h₀, h₂, h₆]
      _ = _ := by
        have first : p₀ ∉ ({p₂, p₆} : Finset (Fin 4 → Bool)) := by simp [ne₀₂, ne₀₆]
        have second : p₂ ∉ ({p₆} : Finset (Fin 4 → Bool)) := by simp [ne₂₆]
        change (∑ p ∈ insert p₀ (insert p₂ {p₆}), coeff p * w p) = _
        rw [Finset.sum_insert first, Finset.sum_insert second, Finset.sum_singleton,
          coeff₀, coeff₂, coeff₆, one_mul, one_mul]
  have inside : x ∈ hullSet := by
    apply (@Finset.mem_filter (Fin 4 → Bool) inHull
      (fun p => Classical.propDecidable (inHull p)) Finset.univ x).mpr
    refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
    · calc
        (∑ p ∈ relation, coeff p) = (1 : ZMod 3) + (2 * 1 + 1) := by
          simpa only [mul_one] using (weight (fun _ => 1))
        _ = 1 := by decide +kernel
    · intro i
      rw [weight (fun p => bit (p i))]
      revert i
      decide +kernel
  intro same
  exact absent (same.symm ▸ inside)
