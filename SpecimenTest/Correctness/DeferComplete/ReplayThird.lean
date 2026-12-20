import SpecimenTest.Correctness.DeferComplete.ReplayAgain

/-! Nothing is left: each command declares nothing, where it used to fail with `already declared`. -/

#specimen_prove_all_but []
#specimen_prove_setup
#specimen_prove_split_finish
#specimen_prove_stmts gen DeferCompleteTest.Ev [0]
#specimen_prove_slice gen DeferCompleteTest.Ev [0] 0 of 1
#specimen_prove_finish gen DeferCompleteTest.Ev [0]
