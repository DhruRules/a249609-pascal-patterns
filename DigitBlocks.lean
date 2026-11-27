module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Binary block arithmetic for the single-carry construction. -/

namespace PascalBits

def ones (n : ℕ) := (Nat.digits 2 n).count 1

@[simp] lemma ones_zero : ones 0 = 0 := rfl
@[simp] lemma ones_one : ones 1 = 1 := by decide

/-- The low word is padded to exactly w bits. -/
lemma join (x w c : ℕ) (hc : c < 2^w) :
    ones (x * 2^w + c) = ones x + ones c := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr hc
  by_cases hx : x = 0
  · simp [hx]
  have e := Nat.digits_append_zeroes_append_digits (b := 2) (m := x) (n := c)
    (k := w - (Nat.digits 2 c).length) (by decide) (Nat.pos_of_ne_zero hx)
  rw [show (Nat.digits 2 c).length + (w - (Nat.digits 2 c).length) = w by omega] at e
  unfold ones
  rw [show x * 2 ^ w + c = c + 2^w*x by ring, ← e]
  simp [List.count_replicate, Nat.add_comm]

@[simp] lemma shift (x w : ℕ) : ones (x * 2^w) = ones x := by
  simpa using join x w 0 (by positivity)

lemma blocks (n w : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^w) :
    ones (∑ i ∈ Finset.range n, f i * (2^w)^i) = ∑ i ∈ Finset.range n, ones (f i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← Finset.sum_mul]
    rw [join _ _ _ (hf 0 (by omega)), ih (fun i => f (i+1)) (fun i hi => hf _ (by omega))]

/-- Separate occupied block positions may be supplied in any order. -/
lemma sparse {ι : Type*} (s : Finset ι) (pos c : ι → ℕ) (w : ℕ)
    (hinj : Set.InjOn pos (↑s : Set ι)) (hc : ∀ i ∈ s, c i < 2^w) :
    ones (∑ i ∈ s, c i * (2^w)^(pos i)) = ∑ i ∈ s, ones (c i) := by
  classical
  let n := s.sup pos + 1
  have hpos (i) (hi : i ∈ s) : pos i ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  let g (k : ℕ) := ∑ i ∈ s with pos i = k, c i
  have fiber (k : ℕ) : g k < 2^w ∧
      ones (g k) = ∑ i ∈ s with pos i = k, ones (c i) := by
    by_cases h : ∃ a ∈ s, pos a = k
    · obtain ⟨a,ha,rfl⟩ := h
      have e : s.filter (fun i => pos i = pos a) = {a} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hi,he⟩ => hinj hi ha he, fun h => by subst i; exact ⟨ha,rfl⟩⟩
      simpa [g,e] using hc a ha
    · have e : s.filter (fun i => pos i = k) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun ⟨hi,he⟩ => h ⟨i,hi,he⟩
      simp [g,e]
  rw [← Finset.sum_fiberwise_of_maps_to hpos (fun i => c i * (2^w)^(pos i))]
  have same (k : ℕ) :
      (∑ i ∈ s with pos i = k, c i * (2^w)^(pos i)) = g k * (2^w)^k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
  simp_rw [same]
  rw [blocks _ _ _ (fun i _ => (fiber i).1)]
  simp_rw [(fiber _).2]
  exact Finset.sum_fiberwise_of_maps_to hpos _

/-- If the upper word has odd part 1 mod 4, the shared bit carries just once. -/
lemma single_carry (u m : ℕ) (hu : 0 < u) :
    ones (u + (4*m+1)*2^u.log2) + 1 = ones u + ones ((4*m+1)*2^u.log2) := by
  let p := u.log2
  let lo := u - 2^p
  have hle := Nat.log2_self_le (Nat.ne_of_gt hu)
  have hlt := Nat.lt_log2_self (n := u)
  rw [pow_succ] at hlt
  have hu' : u = 1*2^p + lo := by dsimp [p,lo]; omega
  have hlo : lo < 2^p := by dsimp [p,lo]; omega
  have e : u + (4*m+1)*2^p = (4*m+2)*2^p + lo := by
    conv_lhs => lhs; rw [hu']
    ring
  have h1 : ones (4*m+1) = ones m + 1 := by
    simpa [Nat.mul_comm] using join m 2 1 (by decide)
  have h2 : ones (4*m+2) = ones m + 1 := by
    simpa [Nat.mul_comm, show ones 2 = 1 by decide] using join m 2 2 (by decide)
  change ones (u + (4*m+1)*2^p) + 1 = ones u + ones ((4*m+1)*2^p)
  rw [e, join _ _ _ hlo, shift, h1, h2]
  conv_rhs => lhs; rw [hu', join _ _ _ hlo, ones_one]
  omega

/-- The triangular degree constraint permits precisely one possible collision. -/
lemma unique_collision {j x y z v : ℕ} (hj : 0 < j) (hxy : x+y ≤ j) (hzv : z+v ≤ j)
    (he : x+j*y = z+j*v) :
    (x=z ∧ y=v) ∨ (x=j ∧ y=0 ∧ z=0 ∧ v=1) ∨ (z=j ∧ v=0 ∧ x=0 ∧ y=1) := by
  have ordered {a b c d : ℕ} (ha : a+b ≤ j) (hc : c+d ≤ j)
      (h : a+j*b = c+j*d) (hlt : b < d) : a=j ∧ b=0 ∧ c=0 ∧ d=1 := by
    have hn : j*(b+1) ≤ j*d := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add, Nat.mul_one] at hn
    have hab : a=j ∧ b=0 ∧ c=0 := by omega
    rcases hab with ⟨rfl,rfl,rfl⟩
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h
    have heq : a*1 = a*d := by simpa using h
    exact ⟨rfl,rfl,rfl,(Nat.eq_of_mul_eq_mul_left hj heq).symm⟩
  rcases lt_trichotomy y v with hy | rfl | hv
  · exact Or.inr (Or.inl (ordered hxy hzv he hy))
  · exact Or.inl ⟨by omega,rfl⟩
  · exact Or.inr (Or.inr (ordered hzv hxy he.symm hv))

end PascalBits
