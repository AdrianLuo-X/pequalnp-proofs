import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152166

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (15924972227347406080 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_152166

theorem PEqualNP.Outside.L_meta_152166 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924972227347406080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152166.circuit, PEqualNP.Outside.L_meta_152166.fanIn,
    by decide, PEqualNP.Outside.L_meta_152166.evaluates⟩
