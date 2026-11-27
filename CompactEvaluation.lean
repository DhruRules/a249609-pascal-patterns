module

public import CompactLabels
public import DigitBlocks
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-! Evaluate grouped monomials in binary blocks, with positive uniformly bounded labels. -/

namespace PascalBits.Compact

def coords {K : ℕ} (w : Fin (2*K) → Fin K → ℕ) (x : Fin (2*K) → ℕ) (i : Fin K) :=
  ∑ j, x j * w j i

def position {K : ℕ} (L g : Fin K → ℕ) := ∑ i, g i * L i

def fiberWeight {α γ : Type*} [DecidableEq γ] (s : Finset α) (g : α → γ) (c : α → ℕ) :=
  ∑ v ∈ s.image g, ones (∑ x ∈ s with g x = v, c x)

lemma weight_at_labels {α γ : Type*} [DecidableEq γ] (s : Finset α) (g : α → γ)
    (c : α → ℕ) (P : γ → ℕ) (T : ℕ) (hT : ∑ x ∈ s, c x < 2^T)
    (hinj : Set.InjOn P (↑(s.image g) : Set γ)) :
    ones (∑ x ∈ s, c x * (2^T)^(P (g x))) = fiberWeight s g c := by
  classical
  have hmap (x) (hx : x ∈ s) : g x ∈ s.image g := Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun x => c x*(2^T)^(P (g x)))]
  have he v : (∑ x ∈ s with g x = v, c x*(2^T)^(P (g x))) =
      (∑ x ∈ s with g x = v, c x)*(2^T)^(P v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  simp_rw [he]
  apply sparse _ _ _ _ hinj
  intro v _
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans_lt hT

private lemma place_product {K : ℕ} (w : Fin (2*K) → Fin K → ℕ) (L : Fin K → ℕ)
    (x : Fin (2*K) → ℕ) (B : ℕ) :
    ∏ j, (B ^ position L (w j)) ^ (x j) = B ^ position L (coords w x) := by
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  unfold position coords
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Abstract binary weight for a choice of coordinate assignments w. -/
noncomputable def signature {K : ℕ} (w : Fin (2*K) → Fin K → ℕ)
    (P : MvPolynomial (Fin (2*K)) ℕ) :=
  fiberWeight P.support (fun x => coords w x) P.coeff

/-- One label assignment works for every degree-K polynomial, regardless of its
coefficients. A block width greater than its total coefficient mass suffices. -/
theorem eval_signature_bounded (K : ℕ) (w : Fin (2*K) → Fin K → ℕ) :
    ∃ L : Fin K → ℕ, (∀ i, 1 ≤ L i ∧ (L i : ℝ) ≤ (1+Real.sqrt 2)^(4*K)) ∧
      ∀ (P : MvPolynomial (Fin (2*K)) ℕ) (T : ℕ), P.totalDegree ≤ K →
        MvPolynomial.eval (fun _ => 1) P < 2^T →
        ones (MvPolynomial.eval (fun j => (2^T)^position L (w j)) P) = signature w P := by
  classical
  obtain ⟨L,hL,hg⟩ := separate_monomials K (fun j i => (w j i : ℤ))
  refine ⟨L,hL,?_⟩
  intro P T hd hm
  have hsize {m : Fin (2*K) →₀ ℕ} (h : m ∈ P.support) : ∑ j, m j ≤ K := by
    have e := MvPolynomial.le_totalDegree h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at e
    exact e.trans hd
  have hcast (x : Fin (2*K) → ℕ) (i : Fin K) :
      (coords w x i : ℤ) = grouped (fun j i => (w j i : ℤ)) x i := by simp [coords,grouped]
  rw [MvPolynomial.eval_eq'] at hm ⊢
  simp only [one_pow,Finset.prod_const_one,mul_one] at hm
  simp_rw [place_product]
  apply weight_at_labels _ _ _ _ _ hm
  intro v hv u hu he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
  by_contra hne
  apply hg x y (hsize hx) (hsize hy)
  · intro h
    apply hne
    funext i
    exact_mod_cast (hcast x i).trans ((congrFun h i).trans (hcast y i).symm)
  · unfold position at he
    have h := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at h
    simpa only [hcast] using h

end PascalBits.Compact

