module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Kernel-checkable statements using the digit predicate and sequence definitions of
Google DeepMind's FormalConjectures/OEIS/249609.lean. -/

namespace A249609ColumnTwo

def isEvil (k : ℕ) : Bool := (Nat.digits 2 k).count 1 % 2 == 0

def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).find? fun m => isEvil (n.choose m)).getD 0

theorem digits_mersenne (t : ℕ) :
    Nat.digits 2 (2 ^ t - 1) = List.replicate t 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    have h : 2 ^ (t + 1) - 1 = 1 + 2 * (2 ^ t - 1) := by
      rw [pow_succ]
      omega
    rw [h, Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

/-- Column two of row 2^(t+1) has exactly t+1 ones in base two. -/
theorem column_two_ones (t : ℕ) :
    (Nat.digits 2 ((2 ^ (t + 1)).choose 2)).count 1 = t + 1 := by
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hmul : 0 < 2 ^ (t + 1) - 1 := by rw [pow_succ]; omega
  have hform : (2 ^ (t + 1)).choose 2 = 2 ^ t * (2 ^ (t + 1) - 1) := by
    rw [Nat.choose_two_right, show 2 ^ (t + 1) * (2 ^ (t + 1) - 1) =
      (2 ^ t * (2 ^ (t + 1) - 1)) * 2 by
        conv_lhs => lhs; rw [pow_succ]
        ac_rfl]
    simp
  rw [hform, Nat.digits_base_pow_mul (by decide) hmul, digits_mersenne]
  simp [List.count_replicate]

theorem first_witness_two (k : ℕ) : a (2 ^ (2 * k + 2)) = 2 := by
  let n := 2 ^ (2 * k + 2)
  have hn : 2 ≤ n := by
    dsimp [n]
    have := Nat.two_pow_pos (2 * k + 1)
    rw [show 2*k+2 = (2*k+1)+1 by omega, pow_succ]
    omega
  have hfirst : isEvil (n.choose 1) = false := by
    rw [Nat.choose_one_right]
    dsimp [isEvil, n]
    rw [show 2 ^ (2 * k + 2) = 2 ^ (2 * k + 2) * 1 by simp,
      Nat.digits_base_pow_mul (by decide) (by decide : 0 < 1)]
    simp [List.count_replicate]
  have hsecond : isEvil (n.choose 2) = true := by
    dsimp [isEvil, n]
    rw [show 2*k+2 = (2*k+1)+1 by omega, column_two_ones]
    simp [Nat.add_mod]
  change ((List.range' 1 n).find? fun m => isEvil (n.choose m)).getD 0 = 2
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hr : List.range' 1 n = 1 :: 2 :: List.range' 3 m := by rw [hm]; rfl
  rw [hr]
  simp only [List.find?_cons, hfirst, hsecond, Option.getD_some]

end A249609ColumnTwo
