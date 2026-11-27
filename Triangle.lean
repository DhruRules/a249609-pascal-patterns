module

public import DigitBlocks
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace PascalBits

abbrev Index := (Σ _ : ℕ, ℕ)
def triangle (i : ℕ) : Finset Index :=
  (Finset.range (i+1)).sigma fun r => Finset.range (r+1)

@[simp] lemma mem_triangle {p : Index} {i : ℕ} : p ∈ triangle i ↔ p.1 ≤ i ∧ p.2 ≤ p.1 := by
  simp [triangle]

def pos (j : ℕ) (p : Index) := p.1-p.2+j*p.2
def term (f : ℕ → ℕ) (x y : ℕ) (p : Index) :=
  f p.1 * p.1.choose p.2 * x^(p.1-p.2) * y^p.2

lemma expand_two (f : ℕ → ℕ) (i j x y B : ℕ) :
    (∑ r ∈ Finset.range (i+1), f r * (y*B^j + x*B)^r) =
    ∑ p ∈ triangle i, term f x y p * B^(pos j p) := by
  rw [triangle, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [term,pos,mul_pow,pow_add,pow_mul,Nat.cast_id]
  ring

def top (j : ℕ) : Index := ⟨j,0⟩
def lin : Index := ⟨1,1⟩
def origin : Index := ⟨0,0⟩

lemma distinct_blocks {i j : ℕ} (hj : 0 < j) (hij : i ≤ j) {p q : Index}
    (hp : p ∈ triangle i) (hq : q ∈ triangle i) (he : pos j p = pos j q) :
    p=q ∨ (p=top j ∧ q=lin) ∨ (q=top j ∧ p=lin) := by
  obtain ⟨r,b⟩ := p
  obtain ⟨s,c⟩ := q
  simp only [mem_triangle] at hp hq
  have H := unique_collision (x:=r-b) (y:=b) (z:=s-c) (v:=c) hj (by omega) (by omega) he
  rcases H with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · left; congr 1; omega
  · right; left
    have : r=j := by omega
    have : s=1 := by omega
    subst_vars
    exact ⟨rfl,rfl⟩
  · right; right
    have : s=j := by omega
    have : r=1 := by omega
    subst_vars
    exact ⟨rfl,rfl⟩

/-- Merge the unique equal-position pair, then apply disjoint-block additivity. -/
lemma merge {ι : Type*} [DecidableEq ι] (s : Finset ι) (P f : ι → ℕ) (u v : ι) (w : ℕ)
    (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) (he : P u = P v)
    (hinj : Set.InjOn P (↑(s.erase v) : Set ι))
    (hsmall : ∀ a ∈ s, ∀ b ∈ s, f a+f b < 2^w)
    (hcarry : ones (f u+f v) + 1 = ones (f u)+ones (f v)) :
    ones (∑ p ∈ s, f p * (2^w)^(P p)) + 1 = ∑ p ∈ s, ones (f p) := by
  let t := s.erase v
  have hut : u ∈ t := Finset.mem_erase.mpr ⟨hne,hu⟩
  let R := t.erase u
  let g (p : ι) := if p=u then f u+f v else f p
  have split (F : ι → ℕ) : ∑ p ∈ s, F p = ∑ p ∈ R, F p + F u + F v := by
    rw [← Finset.sum_erase_add s F hv, ← Finset.sum_erase_add t F hut]
  have onR {p} (hp : p ∈ R) : g p = f p := if_neg (Finset.mem_erase.mp hp).1
  have small (p) (hp : p ∈ t) : g p < 2^w := by
    by_cases h : p=u
    · simpa [g,h] using hsmall u hu v hv
    · simp only [g,if_neg h]
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hsmall p (Finset.mem_of_mem_erase hp) v hv)
  have evalEq : (∑ p ∈ s, f p * (2^w)^P p) = ∑ p ∈ t, g p * (2^w)^P p := by
    rw [split, ← Finset.sum_erase_add t _ hut]
    change _ = (∑ p ∈ R, g p * (2^w)^P p) + _
    have e : (∑ p ∈ R, g p*(2^w)^P p) = ∑ p ∈ R, f p*(2^w)^P p :=
      Finset.sum_congr rfl (fun p hp => congrArg (fun z => z*(2^w)^P p) (onR hp))
    rw [e]
    simp [g,he,add_mul,add_assoc]
  rw [evalEq, sparse t P g w hinj small, split, ← Finset.sum_erase_add t _ hut]
  change (∑ p ∈ R, ones (g p)) + ones (g u) + 1 = _
  rw [Finset.sum_congr rfl (fun p hp => congrArg ones (onR hp))]
  simp only [g, if_true]
  omega

theorem triangle_weight (i j w : ℕ) (f : Index → ℕ) (hj : 0 < j) (hij : i ≤ j)
    (hsmall : ∀ p ∈ triangle i, ∀ q ∈ triangle i, f p + f q < 2^w)
    (hcarry : i=j → ones (f (top j)+f lin) + 1 = ones (f (top j))+ones (f lin)) :
    ones (∑ p ∈ triangle i, f p*(2^w)^pos j p) + (if i=j then 1 else 0) =
      ∑ p ∈ triangle i, ones (f p) := by
  by_cases h : i=j
  · subst i
    simp only [if_true]
    apply merge _ _ _ (top j) lin w (by simp [top]) (by simp [lin]; omega)
      (by simp [top,lin]) (by simp [top,lin,pos]) _ hsmall (hcarry rfl)
    intro p hp q hq he
    obtain ⟨hp1,hp2⟩ := Finset.mem_erase.mp hp
    obtain ⟨hq1,hq2⟩ := Finset.mem_erase.mp hq
    rcases distinct_blocks hj hij hp2 hq2 he with h | h | h
    · exact h
    · exact (hq1 h.2).elim
    · exact (hp1 h.2).elim
  · rw [if_neg h,add_zero]
    apply sparse
    · intro p hp q hq he
      have out : top j ∉ triangle i := by simp [top]; omega
      rcases distinct_blocks hj hij hp hq he with e | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact e
      · exact (out hp).elim
      · exact (out hq).elim
    · intro p hp
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hsmall p hp p hp)

end PascalBits
