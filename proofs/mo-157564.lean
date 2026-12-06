import OMAStatements.S_mo_157564

-- Problem: MO 157564 (reindexing by a permutation of ℕ preserves absolute summability
-- and the value of the sum)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  constructor
  · exact (σ.summable_iff).mpr h.of_norm
  · exact σ.tsum_eq a
