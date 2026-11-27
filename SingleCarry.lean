module

public import PowerEraser
public import Triangle
public import ChooseExpansion

@[expose] public section

/-! An independent arbitrary-degree single-carry proof for Pascal rows. -/

namespace PascalBits

private lemma adjust_odd {u : ℕ} (hu : Odd u) :
    ∃ m h : ℕ, (m=1 ∨ m=3) ∧ u*m = 4*h+1 := by
  obtain ⟨v,hv⟩ := hu
  by_cases h : u % 4 = 1
  · exact ⟨1,u/4,Or.inl rfl,by omega⟩
  · exact ⟨3,(3*u)/4,Or.inr rfl,by omega⟩

/-- One construction controls every degree i ≤ j. The inputs F i r are
natural coefficients. Only the linear and leading target coefficients must be positive. -/
theorem flip_polynomials (j : ℕ) (F : ℕ → ℕ → ℕ) (hj : 0 < j)
    (hlead : 0 < F j j) (hlin : 0 < F j 1) :
    ∃ z, 0 < z ∧ ∀ i ≤ j,
      (ones (∑ r ∈ Finset.range (i+1), F i r*z^r) + (if i=j then 1 else 0)) % 2 =
      ones (F i 0) % 2 := by
  let M := (Finset.range (j+1)).sup fun i => (triangle i).sup (term (F i) 1 3)
  obtain ⟨s,hs,herase⟩ := exists_eraser j M
  let U := F j j*s^j
  have hU : 0 < U := Nat.mul_pos hlead (pow_pos hs _)
  have hV : 0 < F j 1*s := Nat.mul_pos hlin hs
  obtain ⟨v,o,ho,hfac⟩ := Nat.exists_eq_two_pow_mul_odd hV.ne'
  obtain ⟨m,h,hm,hh⟩ := adjust_odd ho
  have hm3 : m ≤ 3 := by rcases hm with rfl|rfl <;> decide
  let b := (j-1)*v+U.log2
  let X := s*2^v
  let Y := s*m*2^b
  have hb : v+b = U.log2+v*j := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    dsimp only [b]
    rw [hl, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have topEq : term (F j) X Y (top j) = U*2^(v*j) := by
    simp [term,top,U,X,mul_pow,pow_mul,mul_assoc]
  have linEq : term (F j) X Y lin = ((4*h+1)*2^U.log2)*2^(v*j) := by
    simp only [term,lin,Nat.choose_self,Nat.sub_self,pow_zero,pow_one,mul_one]
    calc
      _ = (F j 1*s)*m*2^b := by dsimp only [Y]; ring
      _ = (o*m)*2^(v+b) := by rw [hfac,pow_add]; ring
      _ = _ := by rw [hh,hb,pow_add]; ring
  have carry : ones (term (F j) X Y (top j)+term (F j) X Y lin) + 1 =
      ones (term (F j) X Y (top j))+ones (term (F j) X Y lin) := by
    rw [topEq,linEq,← add_mul,shift,shift,shift]
    exact single_carry U h hU
  have erased (i) (hi : i ≤ j) (p : Index) (hp : p ∈ triangle i) (hp0 : 0 < p.1) :
      ones (term (F i) X Y p) % 2 = 0 := by
    obtain ⟨r,k⟩ := p
    obtain ⟨hri,hkr⟩ := mem_triangle.mp hp
    have hmax : term (F i) 1 m ⟨r,k⟩ ≤ M := by
      calc
        _ ≤ term (F i) 1 3 ⟨r,k⟩ := by dsimp [term]; gcongr
        _ ≤ (triangle i).sup (term (F i) 1 3) := Finset.le_sup hp
        _ ≤ M := Finset.le_sup (f:=fun k => (triangle k).sup (term (F k) 1 3))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have he : term (F i) X Y ⟨r,k⟩ =
        (term (F i) 1 m ⟨r,k⟩ * s^r) * 2^(v*(r-k)+b*k) := by
      have hpow : s^r = s^(r-k)*s^k := by rw [← pow_add, Nat.sub_add_cancel hkr]
      simp only [term,X,Y,mul_pow,pow_add,pow_mul,one_pow,hpow]
      ring
    rw [he,shift]
    exact herase _ hmax r hp0 (le_trans hri hi)
  let N := (Finset.range (j+1)).sup fun i => (triangle i).sup (term (F i) X Y)
  let w := 2*N+1
  refine ⟨Y*(2^w)^j+X*2^w,?_,?_⟩
  · have hX : 0 < X := Nat.mul_pos hs (by positivity)
    positivity
  intro i hi
  let f := term (F i) X Y
  have hmax (p) (hp : p ∈ triangle i) : f p ≤ N :=
    (Finset.le_sup (f:=f) hp).trans (Finset.le_sup (f:=fun k => (triangle k).sup (term (F k) X Y))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hsmall (p) (hp : p ∈ triangle i) (q) (hq : q ∈ triangle i) : f p+f q < 2^w :=
    lt_trans (by have := hmax p hp; have := hmax q hq; dsimp only [w]; omega) Nat.lt_two_pow_self
  have hw := triangle_weight i j w f hj hi hsmall (fun e => by subst i; exact carry)
  rw [expand_two, hw]
  have h0 : origin ∈ triangle i := by simp [origin]
  have hd : 2 ∣ ∑ p ∈ (triangle i).erase origin, ones (f p) := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hneq,hp⟩ := Finset.mem_erase.mp hp
    refine Nat.dvd_of_mod_eq_zero (erased i hi p hp ?_)
    obtain ⟨r,k⟩ := p
    obtain ⟨_,hk⟩ := mem_triangle.mp hp
    cases r with
    | zero =>
      have heq : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact (hneq rfl).elim
    | succ r => exact Nat.zero_lt_succ _
  rw [← Finset.sum_erase_add _ _ h0, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  simp [f,term,origin]

def bit (n j : ℕ) := ones (n.choose j) % 2

/-- An actual larger Pascal row, in the same residue class, with all earlier
column bits preserved and the specified target bit complemented. -/
theorem flip_row {a j q : ℕ} (hj : 0 < j) (ha : j ≤ a) (hq : 0 < q) :
    ∃ n, a < n ∧ n % q = a % q ∧
      (∀ i < j, bit n i = bit a i) ∧ bit n j = (bit a j + 1) % 2 := by
  let B := q*j.factorial
  have hB : 0 < B := Nat.mul_pos hq (Nat.factorial_pos _)
  have hd (i) (hi : i ≤ j) : i.factorial ∣ B :=
    (Nat.factorial_dvd_factorial hi).trans (dvd_mul_left _ _)
  obtain ⟨z,hz,he⟩ := flip_polynomials j (chooseCoeff a B) hj
    (chooseCoeff_pos ha hB (hd j le_rfl) le_rfl) (chooseCoeff_pos ha hB (hd j le_rfl) hj)
  refine ⟨a+B*z, Nat.lt_add_of_pos_right (Nat.mul_pos hB hz),?_,?_,?_⟩
  · simp [B,mul_assoc]
  · intro i hi
    have h := he i hi.le
    rw [← choose_expansion (hi.le.trans ha) (hd i hi.le), chooseCoeff_zero, if_neg hi.ne, add_zero] at h
    exact h
  · have h := he j le_rfl
    rw [← choose_expansion ha (hd j le_rfl), chooseCoeff_zero, if_pos rfl] at h
    unfold bit
    omega

/-- Any finite binary signature occurs arbitrarily far out in each progression. -/
theorem realize_from (K : ℕ) {q : ℕ} (hq : 0 < q) (v : ℕ → Fin 2) :
    ∀ a ≥ K, ∃ n ≥ a, n % q = a % q ∧ ∀ i, 0 < i → i ≤ K → bit n i = (v i).val := by
  induction K with
  | zero => exact fun a _ => ⟨a,le_rfl,rfl,fun _ h h' => by omega⟩
  | succ k ih =>
    intro a ha
    obtain ⟨b,hb,hm,he⟩ := ih a (by omega)
    by_cases h : bit b (k+1) = (v (k+1)).val
    · refine ⟨b,hb,hm,fun i hi hik => ?_⟩
      rcases lt_or_eq_of_le hik with hl|rfl
      · exact he i hi (by omega)
      · exact h
    · obtain ⟨n,hn,hnm,hp,ht⟩ := flip_row (a:=b) (j:=k+1) (by omega) (by omega) hq
      refine ⟨n,by omega,hnm.trans hm,fun i hi hik => ?_⟩
      rcases lt_or_eq_of_le hik with hl|rfl
      · exact (hp i hl).trans (he i hi (by omega))
      · have hb2 : bit b (k+1) < 2 := Nat.mod_lt _ (by decide)
        have hv := (v (k+1)).isLt
        omega

theorem pattern_in_progression (K q r L : ℕ) (hq : 0 < q) (v : ℕ → Fin 2) :
    ∃ n ≥ L, n % q = r % q ∧ ∀ i, 0 < i → i ≤ K → bit n i = (v i).val := by
  let a := r+q*(K+L)
  have h := Nat.le_mul_of_pos_left (K+L) hq
  have ha : K ≤ a := by dsimp [a]; omega
  obtain ⟨n,hn,hm,hs⟩ := realize_from K hq v a ha
  exact ⟨n,by dsimp [a] at hn; omega,by simpa [a] using hm,hs⟩

end PascalBits
