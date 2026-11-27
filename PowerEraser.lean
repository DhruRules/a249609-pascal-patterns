module

public import DigitBlocks
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Simultaneously make the binary weights of a finite range of monomials even.
This independent construction uses a finite coloring and the binomial theorem. -/

namespace PascalBits

def Erases (d m y : ℕ) : Prop :=
  ∀ c ≤ m, ∀ r, 0 < r → r ≤ d → ones (c*y^r) % 2 = 0

private def cap (d m x : ℕ) := m * 2^d * (x+1)^d

private lemma cap_bound {d m x c r k : ℕ} (hc : c ≤ m) (hr : r ≤ d) :
    c * r.choose k * x^(r-k) ≤ cap d m x := by
  have h1 : r.choose k ≤ 2^d :=
    (Nat.choose_le_two_pow r k).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have h2 : x^(r-k) ≤ (x+1)^d := by
    calc
      _ ≤ (x+1)^(r-k) := by gcongr; omega
      _ ≤ (x+1)^d := by gcongr <;> omega
  unfold cap
  gcongr

private lemma endpoints {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (h : ∀ k, 0 < k → k < r → f k % 2 = 0) (he : f 0 % 2 = f r % 2) :
    (∑ k ∈ Finset.range (r+1), f k) % 2 = 0 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hd : 2 ∣ ∑ k ∈ Finset.range v, f (k+1) :=
    Finset.dvd_sum (fun k hk => Nat.dvd_of_mod_eq_zero (h _ (by omega) (by simp at hk; omega)))
  change f 0 % 2 = f (v + 1) % 2 at he
  have := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.add_mod _ (f 0), this, zero_add, Nat.mod_mod, he]
  omega

theorem exists_eraser (d m : ℕ) : ∃ y, 0 < y ∧ Erases d m y := by
  classical
  induction d generalizing m with
  | zero =>
    exact ⟨1,by decide,fun _ _ _ hr hh => by omega⟩
  | succ d ih =>
    let D := d+1
    have next (x : ℕ) : ∃ y, x < y ∧ Erases d (cap D m x) y := by
      obtain ⟨z,hz,h⟩ := ih (cap D m x)
      refine ⟨z*2^x,?_,?_⟩
      · exact (Nat.lt_two_pow_self (n:=x)).trans_le (by nlinarith [Nat.two_pow_pos x])
      · intro c hc r hr hd
        rw [mul_pow, ← pow_mul, ← mul_assoc, shift]
        exact h c hc r hr hd
    let u : ℕ → ℕ := Nat.rec 1 (fun _ x => (next x).choose)
    have step (n : ℕ) : u n < u (n+1) ∧ Erases d (cap D m (u n)) (u (n+1)) := (next (u n)).choose_spec
    have inc : StrictMono u := strictMono_nat_of_lt_succ (fun n => (step n).1)
    let color (n : ℕ) (c : Fin (m+1)) (r : Fin (D+1)) : Fin 2 :=
      ⟨ones (c.val * (u n)^r.val) % 2, Nat.mod_lt _ (by decide)⟩
    obtain ⟨i,l,hil,he⟩ : ∃ i l, i < l ∧ color i = color l :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (t:=Set.univ) (fun _ => Set.mem_univ _) Set.finite_univ
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    let x := u i
    let y := u (k+1)
    let w := cap D m x * (y+1)^D
    have hx : x ≤ u k := inc.monotone (by omega)
    have positive : 0 < y := Nat.zero_le _ |>.trans_lt (step k).1
    refine ⟨y*2^w+x,by positivity,?_⟩
    intro c hc r hr hD
    let A (b : ℕ) := c * r.choose b * x^(r-b) * y^b
    have hval : c*(y*2^w+x)^r = ∑ b ∈ Finset.range (r+1), A b * (2^w)^b := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [mul_pow, Nat.cast_id]
      dsimp [A]
      ring
    have hsmall (b) (hb : b < r+1) : A b < 2^w := by
      apply lt_of_le_of_lt _ Nat.lt_two_pow_self
      have h := cap_bound (x:=x) (k:=b) hc hD
      have hp : y^b ≤ (y+1)^D := calc
        _ ≤ (y+1)^b := by gcongr; omega
        _ ≤ (y+1)^D := by gcongr <;> omega
      exact Nat.mul_le_mul h hp
    rw [hval, blocks _ _ _ hsmall]
    apply endpoints hr
    · intro b hb1 hb2
      have hcap : c * r.choose b * x^(r-b) ≤ cap D m (u k) := by
        apply (cap_bound (x:=x) hc hD).trans
        unfold cap
        gcongr
      exact (step k).2 _ hcap b hb1 (by omega)
    · have he' := congrArg Fin.val (congrFun (congrFun he (⟨c,by omega⟩ : Fin (m+1)))
          (⟨r,by omega⟩ : Fin (D+1)))
      simpa [A,color,x,y] using he'

end PascalBits
