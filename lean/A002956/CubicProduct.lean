import A002956.CubicFactor

/-! # Product evaluation for the restricted multiplicities -/
namespace A002956.Cubic
open Finset
open scoped Classical
noncomputable section

private theorem residue_card {b v u N : ℕ} (hv : v=1 ∨ v=2) (hu : u≤b)
    (hN : 3*N+v ≤ u+3) (hN' : u < 3*N+v) :
    #{i : Fin b | (i.val+1)%3=v ∧ i.val+1≤u} = N := by
  have h : #{i : Fin b | (i.val+1)%3=v ∧ i.val+1≤u} = #(range N) := by
    apply card_bij (fun i _ => (i.val+1)/3)
    · intro i hi
      obtain ⟨_,hp,hq⟩ := mem_filter.mp hi
      rw [mem_range]
      omega
    · intro i hi j hj he
      obtain ⟨_,hp,hq⟩ := mem_filter.mp hi
      obtain ⟨_,ht,hr⟩ := mem_filter.mp hj
      apply Fin.ext
      omega
    · intro j hj
      have := mem_range.mp hj
      refine ⟨⟨3*j+v-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> simp only <;> omega
  simpa using h

theorem band_sum {R : Type*} [CommRing R] (z : R) (hz : z^3=1) {b m s t d : ℕ}
    (hs : s=1 ∨ s=2) (hb : b=3*m+2*s) (ht : t≤m)
    (hd : d=0 ∨ (d%3=s ∧ d≤3*t+s ∧ 2*d≤b)) :
    (∑ x : Pos b, if band s t d x then ∏ i, wt z i (x i).val else 0) =
      (1-z^(3-s))^(m+s) * (1-z^s)^(t+1) * z^d := by
  have ho : #{i : Fin b | (i.val+1)%3=3-s} = m+s := by
    have he := residue_card (b:=b) (u:=b) (v:=3-s) (N:=m+s)
      (by omega) le_rfl (by omega) (by omega)
    convert he using 2
    ext i
    simp only [mem_filter,mem_univ,true_and]
    omega
  have hk := residue_card (b:=b) (u:=3*t+s) (v:=s) (N:=t+1)
    hs (by omega) (by omega) (by omega)
  have hp : (∏ i : Fin b, if i.val+1=d then z^d else 1) = z^d := by
    rw [prod_ite_one _ _ (fun i _ j _ hi hj => Fin.ext (by omega))]
    by_cases h : d=0
    · simp [h]
    exact if_pos ⟨⟨d-1,by omega⟩,mem_univ _,by simp only; omega⟩
  rw [split_band]
  simp_rw [select_wt z hz hs hd]
  rw [prod_mul_distrib,prod_mul_distrib,hp,prod_ite,prod_ite]
  simp only [prod_const,ho,hk,one_pow,mul_one]

end
end A002956.Cubic
