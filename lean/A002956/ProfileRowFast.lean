import A002956.ProfileRowCheck
import A002956.CoefficientPacked
import A002956.CoefficientTwo
import A002956.ProfileRowSmall
import A002956.ProfileRowThree

namespace A002956.ProfileRow
open Transfer

theorem packed_entry {g b : ℕ} [NeZero g]
    (h : packedPoly g b (ledgerBits g b) = defectTable g b) : Entry g b :=
  (fast_correct g b).trans h

theorem two : Identity 2 := by
  apply of_entries (by decide) (by decide)
  intro b hb
  exact packed_entry (packed_two hb)

theorem three_from (h4 : Entry 3 4) (h5 : Entry 3 5) : Identity 3 := by
  apply of_entries (by decide) (by decide)
  intro b hb
  change b ≤ 5 at hb
  interval_cases b
  · exact packed_entry packed_3_0
  · exact packed_entry packed_3_1
  · exact packed_entry packed_3_2
  · exact entry_3_3
  · exact h4
  · exact h5

theorem four_from (h3 : Entry 4 3) : Identity 4 := by
  apply of_entries (by decide) (by decide)
  intro b hb
  change b ≤ 3 at hb
  interval_cases b
  · exact packed_entry packed_4_0
  · exact packed_entry packed_4_1
  · exact packed_entry packed_4_2
  · exact h3

theorem five_from (h2 : Entry 5 2) (h3 : Entry 5 3) : Identity 5 := by
  apply of_entries (by decide) (by decide)
  intro b hb
  change b ≤ 3 at hb
  interval_cases b
  · exact packed_entry packed_5_0
  · exact packed_entry packed_5_1
  · exact h2
  · exact h3

end A002956.ProfileRow
