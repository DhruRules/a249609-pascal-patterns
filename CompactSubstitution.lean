module

public import CompactChoices

@[expose] public section

namespace PascalBits.Compact

private def numbered (K : ℕ) : Var K ≃ Fin (2*K) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def wiring {K} (w : Fin K → ℕ) : Var K → Fin K → ℤ
  | .inl j, i => if j=i then 1 else 0
  | .inr j, i => if j=i then (w i : ℤ) else 0

/-- One bounded integer label for each pair of variables separates all grouped
monomials of total degree at most K. -/
theorem pair_labels (K : ℕ) (w : Fin K → ℕ) :
    ∃ L : Fin K → ℕ, (∀ i, 1 ≤ L i ∧ (L i : ℝ) ≤ (1+Real.sqrt 2)^(4*K)) ∧
      ∀ x y : PairMon K, mass x ≤ K → mass y ≤ K →
        position L (allCode w x) = position L (allCode w y) → allCode w x = allCode w y := by
  let E := numbered K
  let v := fun (t : Fin (2*K)) => wiring w (E.symm t)
  let raw := fun (x : PairMon K) (t : Fin (2*K)) => exps x (E.symm t)
  have hmass (x : PairMon K) : ∑ t, raw x t = mass x :=
    (E.symm.sum_comp (exps x)).trans (mass_eq x).symm
  have hcode (x : PairMon K) (i : Fin K) : grouped v (raw x) i = (allCode w x i : ℤ) := by
    unfold grouped
    change ∑ t, (fun z => (exps x z : ℤ)*wiring w z i) (E.symm t) = _
    rw [E.symm.sum_comp (fun z : Var K => (exps x z : ℤ)*wiring w z i)]
    simp [Fintype.sum_sum_type,wiring,allCode,mul_comm]
  obtain ⟨L,hL,good⟩ := separate_monomials K v
  refine ⟨L,hL,?_⟩
  intro x y hx hy he
  by_contra hn
  apply good (raw x) (raw y) (by simpa [hmass] using hx) (by simpa [hmass] using hy)
  · intro h; apply hn; funext i
    exact_mod_cast (hcode x i).symm.trans ((congrFun h i).trans (hcode y i))
  · have e := congrArg (Nat.cast : ℕ → ℤ) he
    unfold position at e; push_cast at e
    simpa only [hcode] using e

def slot {K} (w L : Fin K → ℕ) : Var K → ℕ := Sum.elim L (fun j => w j*L j)

def argument {K} (S : Var K → ℕ) (w L : Fin K → ℕ) (T : ℕ) :=
  ∑ z, S z * (2^T)^(slot w L z)

private lemma position_sum {K} (w L : Fin K → ℕ) (x : PairMon K) :
    ∑ z, slot w L z * exps x z = position L (allCode w x) := by
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change L i * x.1 i + w i * L i * x.2 i = (x.1 i+w i*x.2 i)*L i
  ring

/-- The regrouping calculation equals the digit sum of the actual integer
polynomial evaluated at the compact argument. -/
theorem evaluate_at {K d T} (F : ℕ → ℕ) (S : Var K → ℕ) (w L : Fin K → ℕ)
    (hd : d ≤ K) (width : (∑ r ∈ Finset.range (d+1), F r*(∑ z,S z)^r) < 2^T)
    (separates : ∀ x y : PairMon K, mass x ≤ K → mass y ≤ K →
      position L (allCode w x)=position L (allCode w y) → allCode w x=allCode w y) :
    ones (∑ r ∈ Finset.range (d+1), F r*(argument S w L T)^r) =
      fiberWeight (support K d) (allCode w) (coef F S) := by
  classical
  rw [expand] at width
  unfold argument
  rw [expand]
  have factor_eq (B : ℕ) (x : PairMon K) :
      coef F (fun z => S z*B^slot w L z) x = coef F S x*B^position L (allCode w x) := by
    simp only [coef,factor,mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      position_sum]
    ring
  simp_rw [factor_eq (2^T)]
  apply weight_at_labels _ _ _ _ _ width
  intro u hu v hv he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  exact separates x y ((mem_support.mp hx).trans hd) ((mem_support.mp hy).trans hd) he

end PascalBits.Compact

