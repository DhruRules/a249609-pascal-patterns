module

public import CompactSubstitution
public import ChooseExpansion
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Explicit bit widths for Pascal Taylor coefficients and the compact row. -/

namespace PascalBits.Compact

namespace Sizes

def parameterBound (q k : ℕ) := (q+3)*(k+1)
def stepBits (q k : ℕ) := parameterBound q k*(k+1)
def coeffBits (q k : ℕ) := (stepBits q k+1)*k
def scaleBits (q k : ℕ) := (k+2)*(coeffBits q k+2)
def groupBits (q k : ℕ) := stepBits q k+(scaleBits q k+2*k)+1
def width (q k : ℕ) := groupBits q k*(k+1)+1
def base (q k r : ℕ) := r%q+q*k
def step (q k : ℕ) := q*k.factorial

lemma envelope (q k : ℕ) : width q k*(k+2) ≤ 100*(q+3)*(k+1)^6 := by
  unfold width groupBits scaleBits coeffBits stepBits parameterBound
  ring_nf
  omega

lemma base_bounds (q k r : ℕ) (hq : 0<q) :
    k ≤ base q k r ∧ base q k r+2 ≤ parameterBound q k ∧ base q k r%q = r%q := by
  have hr := Nat.mod_lt r hq
  have h := Nat.le_mul_of_pos_left k hq
  unfold base parameterBound
  exact ⟨by omega,by nlinarith,by simp⟩

lemma factor_dvd {i k : ℕ} (q : ℕ) (hi : i≤k) : i.factorial ∣ step q k :=
  (Nat.factorial_dvd_factorial hi).trans (dvd_mul_left _ _)

lemma base_step (q k r : ℕ) (hq : 0<q) :
    base q k r+2 ≤ 2^(stepBits q k) ∧ step q k ≤ 2^(stepBits q k) := by
  have hkr : k ≤ parameterBound q k := by unfold parameterBound; nlinarith
  have hqr : q ≤ parameterBound q k := by unfold parameterBound; nlinarith
  have hr : parameterBound q k ≤ 2^(parameterBound q k) := Nat.lt_two_pow_self.le
  have ha := (base_bounds q k r hq).2.1
  constructor
  · exact ha.trans (hr.trans (Nat.pow_le_pow_right (by decide) (by
      unfold stepBits; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k))))
  · calc
      step q k ≤ 2^(parameterBound q k)*(2^(parameterBound q k))^k := Nat.mul_le_mul (hqr.trans hr)
        (k.factorial_le_pow.trans (Nat.pow_le_pow_left (hkr.trans hr) k))
      _ = 2^(stepBits q k) := by rw [← pow_mul,← pow_add]; unfold stepBits; ring_nf

lemma coefficient_bound {q k r i t : ℕ} (hq : 0 < q) (hi : i ≤ k) (ht : t ≤ i) :
    chooseCoeff (base q k r) (step q k) i t ≤ 2^(coeffBits q k) := by
  let a := base q k r
  let b := step q k
  have hab := base_step q k r hq
  have e := choose_expansion (a:=a) (B:=b) (hi.trans (base_bounds q k r hq).1)
    (factor_dvd q hi) 1
  simp only [mul_one,one_pow] at e
  have hsum : chooseCoeff a b i t ≤ ∑ j ∈ Finset.range (i+1), chooseCoeff a b i j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hsmall : a+b ≤ 2^(stepBits q k+1) := by
    dsimp [a,b]; rw [pow_succ]; omega
  calc
    _ ≤ (a+b).choose i := hsum.trans_eq e.symm
    _ ≤ (a+b)^i := Nat.choose_le_pow _ _
    _ ≤ (2^(stepBits q k+1))^i := Nat.pow_le_pow_left hsmall i
    _ = 2^((stepBits q k+1)*i) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi)

lemma group_size {q k r : ℕ} (hq : 0<q) (S : Var k → ℕ)
    (hs : ∀ z, S z ≤ 2^(scaleBits q k)) :
    base q k r+2+step q k*(∑ z,S z) ≤ 2^(groupBits q k) := by
  have hsum : ∑ z, S z ≤ 2^(scaleBits q k+2*k) := by
    calc
      _ ≤ ∑ _ : Var k, 2^(scaleBits q k) := Finset.sum_le_sum (fun z _ => hs z)
      _ = (2*k)*2^(scaleBits q k) := by simp [Var,two_mul]
      _ ≤ 2^(2*k)*2^(scaleBits q k) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add,Nat.add_comm]
  obtain ⟨ha,hb⟩ := base_step q k r hq
  let E := stepBits q k+(scaleBits q k+2*k)
  have hE : stepBits q k ≤ E := Nat.le_add_right _ _
  have ha' := ha.trans (Nat.pow_le_pow_right (by decide : 0<2) hE)
  have hb' : step q k*(∑ z,S z) ≤ 2^E := by
    dsimp [E]; rw [pow_add]; exact Nat.mul_le_mul hb hsum
  change _ ≤ 2^(E+1)
  rw [pow_succ]; omega

lemma width_works {q k r d : ℕ} (hq : 0<q) (hd : d≤k) (S : Var k → ℕ)
    (hS : ∀ z, S z ≤ 2^(scaleBits q k)) :
    (∑ t ∈ Finset.range (d+1), chooseCoeff (base q k r) (step q k) d t*(∑ z,S z)^t) <
      2^(width q k) := by
  rw [← choose_expansion (hd.trans (base_bounds q k r hq).1) (factor_dvd q hd)]
  have h := group_size (q:=q) (r:=r) hq S hS
  apply (Nat.choose_le_pow _ _).trans_lt
  calc
    _ ≤ (2^(groupBits q k))^d := Nat.pow_le_pow_left (by omega) _
    _ = 2^(groupBits q k*d) := (pow_mul _ _ _).symm
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 (by
      unfold width; have := Nat.mul_le_mul_left (groupBits q k) hd; nlinarith)

end Sizes
end PascalBits.Compact

