import Std

/- The displayed n values have explicit integer witnesses. The file verifies
the Diophantine equalities without assuming a completeness theorem. -/
namespace NakaoChecks

def Represents (n : Nat) : Prop :=
  ∃ A B C D : Int, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : Int) ^ 2 * D ^ 4

-- nakao.txt
theorem witness_1001 : Represents 1001 := by
  exact ⟨78328741, 161914552, 255218835, 7056101, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_1003 : Represents 1003 := by
  exact ⟨357153561, 441486806, 522795199, 15911377, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_1007 : Represents 1007 := by
  exact ⟨18754633151703759081272317852581751270809408588853, 24040798893695666175180959976981448725994130618754, 276962098995579830477463625832507108420988928415519, 7339332340035270076957220087297502594586408542833, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_1013 : Represents 1013 := by
  exact ⟨4023, 15176, 15421, 481, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1023 : Represents 1023 := by
  exact ⟨14, 3407, 9739, 257, by decide, by decide +kernel⟩

-- hits-curve-1031.txt
theorem witness_1031 : Represents 1031 := by
  exact ⟨2172635029, 35071877247, 85989439990, 2267368267, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1043 : Represents 1043 := by
  exact ⟨227, 726, 757, 23, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1049 : Represents 1049 := by
  exact ⟨1808, 4247, 5625, 157, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1059 : Represents 1059 := by
  exact ⟨1951, 4694, 9655, 253, by decide, by decide +kernel⟩

-- hits-curve-1061.txt
theorem witness_1061 : Represents 1061 := by
  exact ⟨7210724915, 18637309492, 19319978823, 584441737, by decide, by decide +kernel⟩

-- hits-curve-1079.txt
theorem witness_1079 : Represents 1079 := by
  exact ⟨851390, 1797057, 7147451, 183163, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1121 : Represents 1121 := by
  exact ⟨196, 355, 483, 13, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1133 : Represents 1133 := by
  exact ⟨184, 227, 839, 21, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1149 : Represents 1149 := by
  exact ⟨25, 67, 524, 13, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1163 : Represents 1163 := by
  exact ⟨23, 46, 121, 3, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1169 : Represents 1169 := by
  exact ⟨256, 279, 415, 11, by decide, by decide +kernel⟩

-- hits-curve-1177.txt
theorem witness_1177 : Represents 1177 := by
  exact ⟨4118181, 10829116, 18782429, 472837, by decide, by decide +kernel⟩

-- hits-1200.txt
theorem witness_1193 : Represents 1193 := by
  exact ⟨1, 12, 41, 1, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_2063 : Represents 2063 := by
  exact ⟨633071758, 4439943117, 11362253191, 211573271, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_2069 : Represents 2069 := by
  exact ⟨103118609833, 489240726685, 782255237844, 14986377263, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_2081 : Represents 2081 := by
  exact ⟨13391534337637, 34625891665892, 48180783426005, 943329837747, by decide, by decide +kernel⟩

-- nakao.txt
theorem witness_10001 : Represents 10001 := by
  exact ⟨30087783, 75847148, 188236735, 1593379, by decide, by decide +kernel⟩

theorem known_witnesses (n : Nat)
    (hn : n ∈ [1001, 1003, 1007, 1013, 1023, 1031, 1043, 1049, 1059, 1061, 1079, 1121, 1133, 1149, 1163, 1169, 1177, 1193, 2063, 2069, 2081, 10001]) : Represents n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_1001
  · exact witness_1003
  · exact witness_1007
  · exact witness_1013
  · exact witness_1023
  · exact witness_1031
  · exact witness_1043
  · exact witness_1049
  · exact witness_1059
  · exact witness_1061
  · exact witness_1079
  · exact witness_1121
  · exact witness_1133
  · exact witness_1149
  · exact witness_1163
  · exact witness_1169
  · exact witness_1177
  · exact witness_1193
  · exact witness_2063
  · exact witness_2069
  · exact witness_2081
  · exact witness_10001

end NakaoChecks
