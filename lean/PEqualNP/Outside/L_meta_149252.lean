import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149252

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149252

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_149252 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967953574641856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_149252.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149252.witness]
  · decide
  · decide +kernel
