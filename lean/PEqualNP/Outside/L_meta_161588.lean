import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161588 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446612136609176917 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
