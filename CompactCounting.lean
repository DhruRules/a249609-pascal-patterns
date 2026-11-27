module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic

@[expose] public section

/-! Count the integer differences of two monomials of degree at most K.
The alphabet contains zero and two signed copies of each positive magnitude. -/

namespace PascalBits.Compact

abbrev Signed (m : ℕ) := Option (Fin m ⊕ Fin m)

def magnitude {m : ℕ} : Signed m → ℕ
  | none => 0
  | some (.inl j) => j.val+1
  | some (.inr j) => j.val+1

def signedValue {m : ℕ} : Signed m → ℤ
  | none => 0
  | some (.inl j) => (j.val : ℤ)+1
  | some (.inr j) => -((j.val : ℤ)+1)

def ball (m d : ℕ) := Finset.univ.filter fun x : Fin d → Signed m =>
  ∑ i, magnitude (x i) ≤ m

private lemma letter_bound (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    ∑ a : Signed m, u ^ magnitude a ≤ (1+u)/(1-u) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [magnitude, pow_zero, pow_succ, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
  have e := geom_sum_mul_neg u m
  apply (le_div_iff₀ (by linarith : 0 < 1-u)).2
  nlinarith [mul_nonneg hu (pow_nonneg hu m)]

lemma ball_weighted (m d : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    ((ball m d).card : ℝ) * u^m ≤ ((1+u)/(1-u))^d := by
  classical
  let b := ball m d
  calc
    _ = ∑ _x ∈ b, u^m := by simp [b]
    _ ≤ ∑ x ∈ b, u^(∑ i, magnitude (x i)) := by
      apply Finset.sum_le_sum
      intro x hx
      exact pow_le_pow_of_le_one hu.le hu1.le (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x : Fin d → Signed m, u^(∑ i, magnitude (x i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun _ _ _ => by positivity
    _ = (∑ a : Signed m, u ^ magnitude a)^d := by
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      simpa using (Fintype.prod_sum (ι:=Fin d) (fun _ (a : Signed m) => u ^ magnitude a)).symm
    _ ≤ _ := by gcongr; exact letter_bound m hu.le hu1

/-- The optimized exponential base in the written record-growth estimate. -/
theorem ball_bound (K : ℕ) :
    ((ball (2*K) (2*K)).card : ℝ) ≤ (1+Real.sqrt 2)^(4*K) := by
  let u := Real.sqrt 2 - 1
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg 2
  have hu : 0 < u := by dsimp [u]; nlinarith
  have hu1 : u < 1 := by dsimp [u]; nlinarith
  have h := ball_weighted (2*K) (2*K) hu hu1
  have e : (1+u)/(1-u) = (1+Real.sqrt 2)^2 * u := by
    apply (div_eq_iff (by linarith : (1-u) ≠ 0)).2
    dsimp [u]; nlinarith [congrArg (fun x : ℝ => x*x) hs, congrArg (fun x : ℝ => x*Real.sqrt 2) hs]
  rw [e, mul_pow, ← pow_mul, show 2*(2*K)=4*K by omega] at h
  exact le_of_mul_le_mul_right h (pow_pos hu _)

end PascalBits.Compact

