import A002956.ShapeDPTerm35
import A002956.ShapeDPEdges35
import A002956.ShapeDP35
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable
import A002956.CoefficientBits

namespace A002956.Transfer

set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

theorem checked_3_5 :
    packedPoly 3 5 (ProfileRow.ledgerBits 3 5) = ProfileRow.defectTable 3 5 := by
  have he : ProfileRow.ledgerFast 3 5 = ProfileRow.ledgerBits 3 5 :=
    funext fun x => ProfileRow.ledgerFast_eq_bits x
  rw [← he]
  have h15 := Cache.base_ok 3 5 (ProfileRow.ledgerFast 3 5) good_tree_3_5_15
  have h14 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨4,by decide⟩,⟨2,by decide⟩)) h15 good_tree_3_5_14
  have h13 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨4,by decide⟩,⟨1,by decide⟩)) h14 good_tree_3_5_13
  have h12 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨4,by decide⟩,⟨0,by decide⟩)) h13 good_tree_3_5_12
  have h11 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨3,by decide⟩,⟨2,by decide⟩)) h12 good_tree_3_5_11
  have h10 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨3,by decide⟩,⟨1,by decide⟩)) h11 good_tree_3_5_10
  have h9 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨3,by decide⟩,⟨0,by decide⟩)) h10 good_tree_3_5_9
  have h8 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨2,by decide⟩,⟨2,by decide⟩)) h9 good_tree_3_5_8
  have h7 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨2,by decide⟩,⟨1,by decide⟩)) h8 good_tree_3_5_7
  have h6 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨2,by decide⟩,⟨0,by decide⟩)) h7 good_tree_3_5_6
  have h5 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨1,by decide⟩,⟨2,by decide⟩)) h6 good_tree_3_5_5
  have h4 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨1,by decide⟩,⟨1,by decide⟩)) h5 good_tree_3_5_4
  have h3 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨1,by decide⟩,⟨0,by decide⟩)) h4 good_tree_3_5_3
  have h2 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨0,by decide⟩,⟨2,by decide⟩)) h3 good_tree_3_5_2
  have h1 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨0,by decide⟩,⟨1,by decide⟩)) h2 good_tree_3_5_1
  have h0 := Cache.step_ok (g:=3) (b:=5) (i:=(⟨0,by decide⟩,⟨0,by decide⟩)) h1 good_tree_3_5_0
  exact h0 1 (ProfileRow.defectTable 3 5) (by decide +kernel)

end A002956.Transfer
