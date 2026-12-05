import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148696

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (1084821113298489088 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_148696

theorem PEqualNP.Outside.L_meta_148696 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821113298489088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148696.circuit, PEqualNP.Outside.L_meta_148696.fanIn,
    by decide, PEqualNP.Outside.L_meta_148696.evaluates⟩
