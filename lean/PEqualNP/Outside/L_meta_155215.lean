import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155215

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155215

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_155215 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17330115801352544256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155215.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155215.witness]
  · decide
  · decide +kernel
