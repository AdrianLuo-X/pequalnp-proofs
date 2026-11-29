import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80212 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9059111183 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 14]⟩,
    ⟨.and, [17, 6]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [16, 8]⟩,
    ⟨.and, [19, 9]⟩, ⟨.and, [18, 10]⟩, ⟨.and, [13, 11]⟩,
    ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 27]⟩, ⟨.or, [28, 29]⟩], 30⟩, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
