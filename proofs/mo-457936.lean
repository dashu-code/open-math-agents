import OMAStatements.S_mo_457936

-- Problem: MO 457936 (Dyck words of semilength n are counted by catalan n)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_457936.main := by
  intro n
  exact DyckWord.card_dyckWord_semilength_eq_catalan n