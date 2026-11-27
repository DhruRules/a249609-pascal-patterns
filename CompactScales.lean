module

public import DigitBlocks

@[expose] public section

/-! Size of the two coefficient multipliers producing a single carry. -/

namespace PascalBits.Compact

theorem scale_pair {d U V H : ℕ} (hd : 0<d) (hu : 0<U) (hv : 0<V)
    (hU : U ≤ 2^H) (hV : V ≤ 2^H) :
    ∃ X Y : ℕ, X ≤ 2^((d+2)*(H+2)) ∧ Y ≤ 2^((d+2)*(H+2)) ∧
      ones (U*X^d + V*Y) + 1 = ones (U*X^d) + ones (V*Y) := by
  obtain ⟨v,o,ho,hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hv.ne'
  have hadj : ∃ m h : ℕ, m ≤ 3 ∧ o*m = 4*h+1 := by
    obtain ⟨t,ht⟩ := ho
    by_cases e : o%4=1
    · exact ⟨1,o/4,by decide,by omega⟩
    · exact ⟨3,(3*o)/4,by decide,by omega⟩
  obtain ⟨m,h,hm,he⟩ := hadj
  have hvH : v ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by
    calc
      2^v ≤ 2^v*o := Nat.le_mul_of_pos_right _ (by obtain ⟨t,ht⟩ := ho; omega)
      _ = V := hfactor.symm
      _ ≤ _ := hV)
  have huH : U.log2 ≤ H :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le hu.ne').trans hU)
  let b := (d-1)*v + U.log2
  have hbd : b ≤ (d-1)*H + H := Nat.add_le_add (Nat.mul_le_mul_left _ hvH) huH
  have htarget : b+2 ≤ (d+2)*(H+2) := by
    have hle := Nat.mul_le_mul_right H (Nat.sub_le d 1)
    nlinarith
  refine ⟨2^v,m*2^b,Nat.pow_le_pow_right (by decide) (by nlinarith),?_,?_⟩
  · calc
      m*2^b ≤ 2^2*2^b := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(b+2) := by rw [← pow_add,Nat.add_comm 2 b]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) htarget
  · have hshift : v+b = U.log2+v*d := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      dsimp [b]; ring
    have hlin : V*(m*2^b) = ((4*h+1)*2^U.log2)*2^(v*d) := by
      calc
        _ = (o*m)*2^(v+b) := by rw [hfactor,pow_add]; ring
        _ = _ := by rw [he,hshift,pow_add]; ring
    rw [← pow_mul,hlin,← add_mul,shift,shift,shift]
    exact single_carry U h hu

end PascalBits.Compact

