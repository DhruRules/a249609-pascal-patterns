module

public import CompactSizes
public import SingleCarry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace PascalBits.Compact

open Sizes

private lemma actual_size {K q r : ℕ} (hK : 0 < K) (hq : 0 < q)
    (S : Var K → ℕ) (b : Fin K → Bool) (L : Fin K → ℕ)
    (hS : ∀ z, S z ≤ 2^(scaleBits q K))
    (hL : ∀ i, 1 ≤ L i ∧ (L i : ℝ) ≤ (1+Real.sqrt 2)^(4*K)) :
    let n := base q K r+step q K*argument S (knob b) L (width q K)
    Real.log ((n:ℝ)+2) ≤ (100*((q:ℝ)+3)*Real.log 2) * ((K:ℝ)+1)^6 * (1+Real.sqrt 2)^(4*K) := by
  classical
  let n := base q K r+step q K*argument S (knob b) L (width q K)
  change Real.log ((n:ℝ)+2) ≤ _
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K)) L ⟨⟨0,hK⟩,Finset.mem_univ _⟩
  let M := L j
  have hp : 1 ≤ M := (hL j).1
  let T := width q K
  let D := (2^T)^((K+1)*M)
  have hD : 1 ≤ D := pow_pos (pow_pos (by decide : (0:ℕ)<2) _) _
  have hslot (z : Var K) : slot (knob b) L z ≤ (K+1)*M := by
    cases z with
    | inl i =>
      change L i ≤ (K+1)*M
      exact (hj i (Finset.mem_univ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | inr i =>
      change knob b i * L i ≤ _
      apply Nat.mul_le_mul _ (hj i (Finset.mem_univ _))
      have := i.isLt
      unfold knob degree
      split <;> omega
  have hz : argument S (knob b) L T ≤ (∑ z,S z)*D := by
    unfold argument; rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (hslot z)))
  have hsub : n+2 ≤ (base q K r+2+step q K*(∑ z,S z))*D := by
    dsimp only [n]
    have h1 := Nat.mul_le_mul_left (step q K) hz
    have h2 := Nat.le_mul_of_pos_right (base q K r+2) hD
    rw [Nat.add_mul,Nat.mul_assoc]
    change base q K r+step q K*argument S (knob b) L T+2 ≤ _
    omega
  have hwidth : groupBits q K ≤ T := by
    exact (Nat.le_mul_of_pos_right _ (show 0<K+1 by omega)).trans (Nat.le_succ _)
  have he : groupBits q K + T*((K+1)*M) ≤ T*(K+2)*M := by
    have hp' := Nat.le_mul_of_pos_right T hp
    nlinarith
  have hnat : n+2 ≤ 2^(T*(K+2)*M) := by
    calc
      _ ≤ _ := hsub
      _ ≤ 2^(groupBits q K)*D := Nat.mul_le_mul_right _ (group_size hq S hS)
      _ = 2^(groupBits q K + T*((K+1)*M)) := by dsimp only [D]; rw [← pow_mul,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have cast_size : (n:ℝ)+2 ≤ 2^(T*(K+2)*M) := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity) cast_size
  rw [Real.log_pow] at hl
  have env : ((T*(K+2) : ℕ):ℝ) ≤ 100*((q:ℝ)+3)*((K:ℝ)+1)^6 := by exact_mod_cast envelope q K
  have hM : (M : ℝ) ≤ (1+Real.sqrt 2)^(4*K) := (hL j).2
  calc
    _ ≤ ((T*(K+2)*M : ℕ):ℝ)*Real.log 2 := hl
    _ ≤ ((100*((q:ℝ)+3)*((K:ℝ)+1)^6)*(1+Real.sqrt 2)^(4*K))*Real.log 2 := by
      rw [Nat.cast_mul]
      gcongr
    _ = _ := by ring

/-- Every prescribed K-bit Pascal word has a row of controlled size in the fixed
progression. The polynomial overhead is explicit and uniform in the residue. -/
theorem bounded_pattern {K q : ℕ} (r : ℕ) (hK : 0<K) (hq : 0<q) (v : Fin K → Fin 2) :
    ∃ n : ℕ, K ≤ n ∧ n%q = r%q ∧ (∀ j : Fin K, bit n (degree j) = (v j).val) ∧
      Real.log ((n:ℝ)+2) ≤ (100*((q:ℝ)+3)*Real.log 2) * ((K:ℝ)+1)^6 * (1+Real.sqrt 2)^(4*K) := by
  let a := base q K r
  let B := step q K
  let F (j : Fin K) := chooseCoeff a B (degree j)
  have hd (j : Fin K) : degree j ≤ K := j.isLt
  have ha : K ≤ a := (base_bounds q K r hq).1
  have hB : 0 < B := Nat.mul_pos hq (Nat.factorial_pos _)
  have pos (j : Fin K) : 0 < F j (degree j) ∧ 0 < F j 1 := by
    exact ⟨chooseCoeff_pos ((hd j).trans ha) hB (factor_dvd q (hd j)) le_rfl,
      chooseCoeff_pos ((hd j).trans ha) hB (factor_dvd q (hd j)) (Nat.succ_pos _)⟩
  have bound (j : Fin K) : F j (degree j) ≤ 2^(coeffBits q K) ∧ F j 1 ≤ 2^(coeffBits q K) :=
    ⟨coefficient_bound hq (hd j) le_rfl,coefficient_bound hq (hd j) (Nat.succ_pos _)⟩
  obtain ⟨S,b,hS,hbit⟩ := compact_choices F pos bound v
  obtain ⟨L,hL,sep⟩ := pair_labels K (knob b)
  let Z := argument S (knob b) L (width q K)
  let n := a+B*Z
  refine ⟨n,ha.trans (Nat.le_add_right _ _),?_,?_,actual_size hK hq S b L hS hL⟩
  · simpa [n,B,step,Nat.mul_assoc] using (base_bounds q K r hq).2.2
  · intro j
    have e := evaluate_at (d:=degree j) (F j) S (knob b) L (hd j) (width_works hq (hd j) S hS) sep
    change ones ((a+B*Z).choose (degree j)) % 2 = _
    rw [choose_expansion ((hd j).trans ha) (factor_dvd q (hd j))]
    exact (congrArg (· % 2) e).trans (hbit j)

end PascalBits.Compact

