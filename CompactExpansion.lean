module

public import CompactSwitch
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! Multinomial expansion of a one-variable polynomial in 2K weighted variables. -/

namespace PascalBits.Compact

abbrev Var (K : ℕ) := Fin K ⊕ Fin K

def splitExp (K : ℕ) : (Var K → ℕ) ≃ PairMon K where
  toFun f := (fun j => f (.inl j), fun j => f (.inr j))
  invFun x := Sum.elim x.1 x.2
  left_inv f := by funext v; cases v <;> rfl
  right_inv x := rfl

def exps {K} (x : PairMon K) : Var K → ℕ := (splitExp K).symm x

@[simp] lemma split_fst {K} (f : Var K → ℕ) (i : Fin K) : (splitExp K f).1 i = f (.inl i) := rfl
@[simp] lemma split_snd {K} (f : Var K → ℕ) (i : Fin K) : (splitExp K f).2 i = f (.inr i) := rfl
@[simp] lemma exp_inl {K} (x : PairMon K) (i : Fin K) : exps x (.inl i) = x.1 i := rfl
@[simp] lemma exp_inr {K} (x : PairMon K) (i : Fin K) : exps x (.inr i) = x.2 i := rfl
@[simp] lemma exp_split {K} (f : Var K → ℕ) : exps (splitExp K f) = f :=
  (splitExp K).symm_apply_apply f

lemma mass_eq {K} (x : PairMon K) : mass x = ∑ v, exps x v := by
  simp [mass,Fintype.sum_sum_type,Finset.sum_add_distrib]

noncomputable def exactDegree (K r : ℕ) : Finset (PairMon K) :=
  (Finset.piAntidiag Finset.univ r).map (splitExp K).toEmbedding

@[simp] lemma mem_exact {K r} {x : PairMon K} : x ∈ exactDegree K r ↔ mass x = r := by
  classical
  rw [exactDegree,Finset.mem_map_equiv]
  simp [Finset.mem_piAntidiag,mass_eq,exps]

noncomputable def support (K d : ℕ) : Finset (PairMon K) := by
  classical exact (Finset.range (d+1)).biUnion (exactDegree K)

@[simp] lemma mem_support {K d} {x : PairMon K} : x ∈ support K d ↔ mass x ≤ d := by
  classical
  simp [support]

def factor {K} (S : Var K → ℕ) (x : PairMon K) :=
  Nat.multinomial Finset.univ (exps x) * ∏ v, S v ^ exps x v

def coef {K} (F : ℕ → ℕ) (S : Var K → ℕ) (x : PairMon K) :=
  F (mass x)*factor S x

lemma multinomial_expansion {K} (S : Var K → ℕ) (r : ℕ) :
    (∑ v, S v)^r = ∑ x ∈ exactDegree K r, factor S x := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag,exactDegree,Finset.sum_map]
  simp [factor]

lemma expand {K} (F : ℕ → ℕ) (S : Var K → ℕ) (d : ℕ) :
    (∑ r ∈ Finset.range (d+1), F r*(∑ v, S v)^r) = ∑ x ∈ support K d, coef F S x := by
  classical
  unfold support
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    rw [multinomial_expansion,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by simp only [coef,mem_exact.mp hx]
  · intro r _ t _ h
    exact Finset.disjoint_left.mpr fun _ hx hy => h ((mem_exact.mp hx).symm.trans (mem_exact.mp hy))

private lemma factor_single {K} (S : Var K → ℕ) (j : Var K) (r : ℕ) :
    factor S (splitExp K (Pi.single j r)) = S j^r := by
  classical
  unfold factor exps
  rw [Equiv.symm_apply_apply,Nat.multinomial_single,one_mul]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

lemma coeff_pure_X {K} (F : ℕ → ℕ) (S : Var K → ℕ) (j : Fin K) (r : ℕ) :
    coef F S (axis j r 0) = F r * S (.inl j)^r := by
  have he : axis j r 0 = splitExp K (Pi.single (.inl j) r) := by
    apply Prod.ext <;> funext i <;> by_cases e : i=j <;> simp [axis,e]
  rw [coef,mass_axis,add_zero,he,factor_single]

lemma coeff_pure_Y {K} (F : ℕ → ℕ) (S : Var K → ℕ) (j : Fin K) :
    coef F S (axis j 0 1) = F 1 * S (.inr j) := by
  have he : axis j 0 1 = splitExp K (Pi.single (.inr j) 1) := by
    apply Prod.ext <;> funext i <;> by_cases e : i=j <;> simp [axis,e]
  rw [coef,mass_axis,zero_add,he,factor_single,pow_one]

end PascalBits.Compact

