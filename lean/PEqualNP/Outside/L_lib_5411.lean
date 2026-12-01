import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5411_aux

def chosen : Finset (Fin 6 → Fin 3) :=
  {
    ![0, 0, 1, 2, 0, 0],
    ![0, 0, 0, 2, 1, 0],
    ![1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 1, 0, 1],
    ![2, 2, 1, 0, 1, 1],
    ![2, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 2, 2],
    ![0, 2, 0, 0, 1, 2],
    ![0, 2, 1, 0, 2, 1],
    ![1, 1, 0, 2, 2, 1],
    ![2, 1, 1, 1, 0, 1],
    ![0, 1, 2, 2, 1, 1]
  }

theorem chosen_card : chosen.card ≤ 12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem chosen_spec (code : (Fin 6 → Bool) → Nat)
    (same : code = fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) :
    ∀ x : Fin 6 → Bool,
      Nat.testBit ((2165149723 : Nat) + (1291700568 : Nat) * 4294967296) (code x) = true ↔
        ∃ cube ∈ chosen, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
  subst code
  decide +kernel

end PEqualNP.Outside.L_lib_5411_aux

theorem PEqualNP.Outside.L_lib_5411 : (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2165149723 : Nat) + (1291700568 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_5411_aux.chosen, PEqualNP.Outside.L_lib_5411_aux.chosen_card, ?_⟩
  exact PEqualNP.Outside.L_lib_5411_aux.chosen_spec _ rfl
