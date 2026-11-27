module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-! Prescribing the parities of the binary digit sums of binomial coefficients in one row. -/

@[expose] public section

namespace PascalPatterns

/-- Column `j` of row `n`, read as the parity of the number of binary ones. -/
def bit (n j : ℕ) : ℕ := (Nat.digits 2 (n.choose j)).count 1 % 2

/-- OEIS A249609, with positive columns tested in increasing order and zero as the default. -/
def firstEven (n : ℕ) : ℕ :=
  ((List.range' 1 n).find? fun j => ((Nat.digits 2 (n.choose j)).count 1 % 2 == 0)).getD 0

/-- Every finite binary word occurs arbitrarily far out in every arithmetic progression.
The lower bound on the row ensures that all prescribed columns actually belong to it. -/
theorem all_patterns (K q r L : ℕ) (hq : 0 < q) (v : ℕ → Fin 2) :
    ∃ n, L ≤ n ∧ K ≤ n ∧ n % q = r % q ∧
      ∀ j, 0 < j → j ≤ K → bit n j = (v j).val := by
  sorry

/-- Each positive first-witness column occurs arbitrarily far out in every progression. -/
theorem every_first_witness (k q r L : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ n ≥ L, n % q = r % q ∧ firstEven n = k := by
  sorry

end PascalPatterns

