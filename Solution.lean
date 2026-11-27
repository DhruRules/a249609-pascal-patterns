module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Finset.Lattice.Fold
import CompactRecords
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
  obtain ⟨n, hn, hr, hv⟩ := PascalBits.pattern_in_progression K q r (max L K) hq v
  exact ⟨n, (le_max_left L K).trans hn, (le_max_right L K).trans hn, hr, hv⟩

/-- Each positive first-witness column occurs arbitrarily far out in every progression. -/
theorem every_first_witness (k q r L : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ n ≥ L, n % q = r % q ∧ firstEven n = k := by
  exact PascalBits.first_witness_in_progression k q r L hk hq

/-- Record of A249609 up to X in the specified arithmetic progression. -/
def record (q r X : ℕ) : ℕ :=
  ((Finset.range (X+1)).filter (fun n => n%q = r%q)).sup firstEven

/-- Every finite pattern has an explicit upper bound on the size of a realizing row.
Index j in Fin K represents the positive Pascal column j+1. -/
theorem bounded_patterns (K q r : ℕ) (hK : 0 < K) (hq : 0 < q) (v : Fin K → Fin 2) :
    ∃ n : ℕ, K ≤ n ∧ n%q = r%q ∧
      (∀ j : Fin K, bit n (j.val+1) = (v j).val) ∧
      Real.log ((n:ℝ)+2) ≤ 100*((q:ℝ)+3)*Real.log 2 * ((K:ℝ)+1)^6 *
        (1+Real.sqrt 2)^(4*K) := by
  exact PascalBits.Compact.bounded_pattern r hK hq v

/-- The record of A249609 has an explicit lower bound on its growth in every
positive-modulus progression. All logarithms are natural. -/
theorem record_liminf (q r : ℕ) (hq : 0 < q) :
    ((1 / (4 * Real.log (1 + Real.sqrt 2)) : ℝ) : EReal) ≤
      Filter.liminf (fun X : ℕ =>
        (((record q r X : ℝ) / Real.log (Real.log X) : ℝ) : EReal)) Filter.atTop := by
  exact PascalBits.Compact.record_liminf q r hq

end PascalPatterns

