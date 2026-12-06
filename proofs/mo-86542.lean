import OMAStatements.S_mo_86542

-- Problem: MO 86542 (a nonempty compact set has an extreme point)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_86542.main := by
  intro E _ _ s hs hne
  exact hs.extremePoints_nonempty hne
