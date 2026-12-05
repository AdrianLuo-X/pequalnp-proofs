import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164681

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164681

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_164681 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754004313567969472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_164681.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164681.witness]
  · decide
  · decide +kernel
