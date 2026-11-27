module

public import CompactCounting

@[expose] public section

/-! Small positive labels that distinguish all nonzero dot products in a finite list. -/

namespace PascalBits.Compact

/-- At most one value of the last free coordinate solves each remaining equation.
A grid with one more value than there are equations contains a point outside all of them. -/
theorem avoiding_labels {ι : Type*} (n : ℕ) (D : Finset ι) (a : ι → Fin n → ℤ)
    (hn : ∀ t ∈ D, ∃ i, a t i ≠ 0) :
    ∃ L : Fin n → ℕ, (∀ i, 1 ≤ L i ∧ L i ≤ D.card + 1) ∧
      ∀ t ∈ D, ∑ i, a t i * (L i : ℤ) ≠ 0 := by
  classical
  induction n generalizing D with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun t ht => ?_⟩
    obtain ⟨i,_⟩ := hn t ht
    exact i.elim0
  | succ n ih =>
    let E := D.filter (fun t => a t 0 = 0)
    have hE : E ⊆ D := Finset.filter_subset _ _
    obtain ⟨L,hL,hgood⟩ := ih E (fun t i => a t i.succ) (by
      intro t ht
      obtain ⟨i,hi⟩ := hn t (hE ht)
      exact Fin.cases (fun h0 => False.elim (h0 (Finset.mem_filter.mp ht).2))
        (fun j hj => ⟨j,hj⟩) i hi)
    let v (t : ι) := ∑ i : Fin n, a t i.succ * (L i : ℤ)
    let bad (t : ι) : ℕ := if h : ∃ z : ℕ, a t 0 * (z : ℤ) + v t = 0
      then h.choose else 0
    have hcard : (D.image bad).card < (Finset.Icc 1 (D.card+1)).card := by
      have h := Finset.card_image_le (s:=D) (f:=bad)
      simpa using Nat.lt_succ_of_le h
    obtain ⟨z,hz,hzbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Fin.cons z L, ?_, ?_⟩
    · intro i
      refine Fin.cases (Finset.mem_Icc.mp hz) (fun j => ?_) i
      exact ⟨(hL j).1,(hL j).2.trans (by have := Finset.card_le_card hE; omega)⟩
    · intro t ht hzero
      rw [Fin.sum_univ_succ] at hzero
      change a t 0 * (z : ℤ) + v t = 0 at hzero
      by_cases h0 : a t 0 = 0
      · have hh := hgood t (Finset.mem_filter.mpr ⟨ht,h0⟩)
        simpa [h0,v] using (hh (by simpa [h0,v] using hzero))
      · have he : ∃ w : ℕ, a t 0 * (w : ℤ) + v t = 0 := ⟨z,hzero⟩
        have hb : a t 0 * (bad t : ℤ) + v t = 0 := by
          simpa only [bad, dif_pos he] using he.choose_spec
        have heq : a t 0 * (bad t : ℤ) = a t 0 * (z : ℤ) := by linarith
        have hsame : bad t = z := by exact_mod_cast mul_left_cancel₀ h0 heq
        exact hzbad (Finset.mem_image.mpr ⟨t,ht,hsame⟩)

/-- Any system of K-variable linear equations indexed by the signed differences
in the 2K-dimensional ball has a bounded avoiding assignment. The all-zero
difference does not index an equation. -/
theorem ball_labels (K : ℕ)
    (a : (Fin (2*K) → Signed (2*K)) → Fin K → ℤ)
    (hzero : ∀ i, a (fun _ => none) i = 0) :
    ∃ L : Fin K → ℕ, (∀ i, 1 ≤ L i ∧ (L i : ℝ) ≤ (1+Real.sqrt 2)^(4*K)) ∧
      ∀ t ∈ ball (2*K) (2*K), (∃ i, a t i ≠ 0) →
        ∑ i, a t i * (L i : ℤ) ≠ 0 := by
  classical
  let B := ball (2*K) (2*K)
  let D := B.filter (fun t => ∃ i, a t i ≠ 0)
  have hlt : D.card < B.card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
    refine ⟨fun _ => none, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simp [magnitude]⟩
    · simp [hzero]
  obtain ⟨L,hL,hg⟩ := avoiding_labels K D a fun _ h => (Finset.mem_filter.mp h).2
  refine ⟨L, fun i => ⟨(hL i).1, ?_⟩, fun t ht hn => hg t (Finset.mem_filter.mpr ⟨ht,hn⟩)⟩
  exact (show (L i : ℝ) ≤ B.card by exact_mod_cast (hL i).2.trans hlt).trans (ball_bound K)

private def encode (m : ℕ) : (z : ℤ) → z.natAbs ≤ m → Signed m
  | .ofNat 0, _ => none
  | .ofNat (n+1), h => some (.inl ⟨n, h⟩)
  | .negSucc n, h => some (.inr ⟨n, h⟩)

private lemma decode (m : ℕ) (z : ℤ) (h : z.natAbs ≤ m) :
    signedValue (encode m z h) = z ∧ magnitude (encode m z h) = z.natAbs := by
  cases z with
  | ofNat n => cases n <;> exact ⟨rfl,rfl⟩
  | negSucc n => exact ⟨rfl,rfl⟩

def grouped {K : ℕ} (w : Fin (2*K) → Fin K → ℤ) (x : Fin (2*K) → ℕ) (i : Fin K) : ℤ :=
  ∑ j, (x j : ℤ) * w j i

/-- For any assignment of the 2K original variables to K coordinates, positive
labels of the claimed size separate every pair of distinct grouped exponent
vectors arising from monomials of degree at most K. -/
theorem separate_monomials (K : ℕ) (w : Fin (2*K) → Fin K → ℤ) :
    ∃ L : Fin K → ℕ, (∀ i, 1 ≤ L i ∧ (L i : ℝ) ≤ (1+Real.sqrt 2)^(4*K)) ∧
      ∀ x y : Fin (2*K) → ℕ, ∑ j, x j ≤ K → ∑ j, y j ≤ K →
        grouped w x ≠ grouped w y →
        ∑ i, grouped w x i * (L i : ℤ) ≠ ∑ i, grouped w y i * (L i : ℤ) := by
  classical
  let a (t : Fin (2*K) → Signed (2*K)) (i : Fin K) := ∑ j, signedValue (t j) * w j i
  obtain ⟨L,hL,hgood⟩ := ball_labels K a (by simp [a,signedValue])
  refine ⟨L,hL,?_⟩
  intro x y hx hy hxy he
  let d (j : Fin (2*K)) : ℤ := (x j : ℤ) - y j
  have hab j : (d j).natAbs ≤ x j + y j := by
    simpa [d] using Int.natAbs_sub_le (x j : ℤ) (y j : ℤ)
  have hsum : ∑ j, (d j).natAbs ≤ 2*K := by
    calc
      _ ≤ ∑ j, (x j + y j) := Finset.sum_le_sum (fun j _ => hab j)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; omega
  have hj j : (d j).natAbs ≤ 2*K :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le ((d i).natAbs)) (Finset.mem_univ j)).trans hsum
  let t j := encode (2*K) (d j) (hj j)
  have ht : t ∈ ball (2*K) (2*K) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa only [t,fun j => (decode (2*K) (d j) (hj j)).2] using hsum
  have hd i : a t i = grouped w x i - grouped w y i := by
    simp only [a,t,fun j => (decode (2*K) (d j) (hj j)).1,d,sub_mul,
      Finset.sum_sub_distrib,grouped]
  apply hgood t ht
  · by_contra! h
    exact hxy (funext fun i => sub_eq_zero.mp ((hd i).symm.trans (h i)))
  · simpa only [hd,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using he

end PascalBits.Compact

