import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80120 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25310281183 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 12]⟩,
    ⟨.or, [13, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [12, 16]⟩,
    ⟨.or, [1, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [17, 19]⟩,
    ⟨.and, [8, 15]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 18]⟩,
    ⟨.and, [11, 14]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 25]⟩,
    ⟨.or, [23, 26]⟩, ⟨.or, [24, 27]⟩], 28⟩, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp
  · decide
  · decide +kernel
