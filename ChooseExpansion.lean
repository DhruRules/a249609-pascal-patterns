module

public import DigitBlocks
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace PascalBits
open Polynomial
noncomputable section

def falling (a : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | i+1 => falling a i * X + falling a i * C (a-i)

private lemma deg_falling (a i : ℕ) : (falling a i).natDegree ≤ i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    dsimp only [falling]
    apply natDegree_add_le_of_degree_le <;> apply natDegree_mul_le.trans
    · simp; omega
    · simp; omega

private lemma coeff_pos {a i k : ℕ} (hi : i ≤ a) (hk : k ≤ i) :
    0 < (falling a i).coeff k := by
  induction i generalizing k with
  | zero =>
    have he : k = 0 := by omega
    simp [falling,he]
  | succ i ih =>
    cases k with
    | zero =>
      simp only [falling, coeff_add, coeff_mul_X_zero, zero_add, coeff_mul_C]
      exact Nat.mul_pos (ih (by omega) (by omega)) (by omega)
    | succ k =>
      simp only [falling, coeff_add, coeff_mul_X, coeff_mul_C]
      exact Nat.add_pos_left (ih (by omega) (by omega)) _

private lemma eval_falling (a z i : ℕ) (hi : i ≤ a) :
    (falling a i).eval z = (a+z).descFactorial i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    simp only [falling, eval_add, eval_mul, eval_X, eval_C, Nat.descFactorial_succ, ih (by omega)]
    rw [show a+z-i = z+(a-i) by omega]
    ring

/-- Integral Taylor coefficients for choose(a+B*z,i), when i! divides B. -/
def chooseCoeff (a B i : ℕ) : ℕ → ℕ
  | 0 => a.choose i
  | r+1 => (falling a i).coeff (r+1) * (B / i.factorial) * B^r

lemma chooseCoeff_zero (a B i : ℕ) : chooseCoeff a B i 0 = a.choose i := rfl

lemma chooseCoeff_pos {a B i r : ℕ} (hi : i ≤ a) (hB : 0 < B) (hdiv : i.factorial ∣ B)
    (hr : r ≤ i) : 0 < chooseCoeff a B i r := by
  cases r with
  | zero => exact Nat.choose_pos hi
  | succ r =>
    have hq : 0 < B / i.factorial := Nat.div_pos (Nat.le_of_dvd hB hdiv) (Nat.factorial_pos _)
    exact Nat.mul_pos (Nat.mul_pos (coeff_pos hi hr) hq) (pow_pos hB _)

lemma choose_expansion {a B i : ℕ} (hi : i ≤ a) (hdiv : i.factorial ∣ B) (z : ℕ) :
    (a+B*z).choose i = ∑ r ∈ Finset.range (i+1), chooseCoeff a B i r * z^r := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos i)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, ← eval_falling _ _ _ hi,
    eval_eq_sum_range' (Nat.lt_succ_of_le (deg_falling _ _)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  cases r with
  | zero =>
    have hz := eval_falling a 0 i hi
    simpa [chooseCoeff, coeff_zero_eq_eval_zero, Nat.descFactorial_eq_factorial_mul_choose] using hz
  | succ r =>
    simp only [chooseCoeff, mul_pow, pow_succ B]
    have hz : i.factorial * (B / i.factorial) = B := Nat.mul_div_cancel' hdiv
    calc
      _ = (i.factorial * (B / i.factorial)) * (falling a i).coeff (r+1) * B^r * z^(r+1) := by
        rw [hz]
        ring
      _ = _ := by ring

end
end PascalBits
