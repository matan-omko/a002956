import A002956.ShapeDPSteps53
import A002956.TransferOrbit53

namespace A002956.Transfer

theorem checked_5_3 :
    packedPoly 5 3 (ProfileRow.ledgerBits 5 3) = ProfileRow.defectTable 5 3 := by
  have h15 := Cache.base_ok 5 3 (ProfileRow.ledgerBits 5 3) good_tree_5_3_15
  have h14 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨2,by decide⟩,⟨4,by decide⟩)) h15 good_tree_5_3_14
  have h13 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨2,by decide⟩,⟨3,by decide⟩)) h14 good_tree_5_3_13
  have h12 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨2,by decide⟩,⟨2,by decide⟩)) h13 good_tree_5_3_12
  have h11 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨2,by decide⟩,⟨1,by decide⟩)) h12 good_tree_5_3_11
  have h10 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨2,by decide⟩,⟨0,by decide⟩)) h11 good_tree_5_3_10
  have h9 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨1,by decide⟩,⟨4,by decide⟩)) h10 good_tree_5_3_9
  have h8 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨1,by decide⟩,⟨3,by decide⟩)) h9 good_tree_5_3_8
  have h7 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨1,by decide⟩,⟨2,by decide⟩)) h8 good_tree_5_3_7
  have h6 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨1,by decide⟩,⟨1,by decide⟩)) h7 good_tree_5_3_6
  have h5 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨1,by decide⟩,⟨0,by decide⟩)) h6 good_tree_5_3_5
  have h4 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨0,by decide⟩,⟨4,by decide⟩)) h5 good_tree_5_3_4
  have h3 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨0,by decide⟩,⟨3,by decide⟩)) h4 good_tree_5_3_3
  have h2 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨0,by decide⟩,⟨2,by decide⟩)) h3 good_tree_5_3_2
  have h1 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨0,by decide⟩,⟨1,by decide⟩)) h2 good_tree_5_3_1
  have h0 := Cache.step_ok (g:=5) (b:=3) (i:=(⟨0,by decide⟩,⟨0,by decide⟩)) h1 good_tree_5_3_0
  exact h0 1 (ProfileRow.defectTable 5 3) (by decide +kernel)

end A002956.Transfer
