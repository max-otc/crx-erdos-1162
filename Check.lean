import Erdos1162b.Main

/-! Pins each main theorem to its statement by type and prints the axioms it depends on. -/

theorem erdos1162b_check : type_of% @Erdos1162b.theorem1 := Erdos1162b.theorem1

example : Erdos1162b.Theorem1 := Erdos1162b.theorem1

#print axioms Erdos1162b.theorem1

theorem erdos1162b_check_noKP : type_of% @Erdos1162b.theorem1_noKP := Erdos1162b.theorem1_noKP

example : Erdos1162b.Theorem1_noKP := Erdos1162b.theorem1_noKP

#print axioms Erdos1162b.theorem1_noKP
