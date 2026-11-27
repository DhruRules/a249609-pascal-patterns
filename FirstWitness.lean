module

public import SingleCarry
public import ColumnTwo

@[expose] public section

namespace PascalBits

/-- Every positive first witness occurs arbitrarily far out in every progression. -/
theorem first_witness_in_progression (k q r L : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ n ≥ L, n % q = r % q ∧ A249609ColumnTwo.a n = k := by
  let v (i : ℕ) : Fin 2 := if i=k then 0 else 1
  obtain ⟨n,hn,hm,hp⟩ := pattern_in_progression k q r (max L k) hq v
  refine ⟨n,(le_max_left _ _).trans hn,hm,?_⟩
  have hkn : k ≤ n := (le_max_right _ _).trans hn
  have h1 : bit n k = 0 := by simpa [v] using hp k hk le_rfl
  have hz : ((List.range' 1 n).find? (fun i => A249609ColumnTwo.isEvil (n.choose i))) = some k := by
    apply List.find?_range'_eq_some.mpr
    refine ⟨?_,?_,?_⟩
    · exact beq_iff_eq.mpr h1
    · simp only [List.mem_range'_1]; omega
    · intro i hi hi'
      have hw : bit n i = 1 := by simpa [v,hi'.ne] using hp i hi hi'.le
      change (!(bit n i == 0)) = true
      simp [hw]
  change ((List.range' 1 n).find? (fun i => A249609ColumnTwo.isEvil (n.choose i))).getD 0 = k
  rw [hz]
  rfl

/-- If every other column in a fixed window must be preserved, specify the full pattern. -/
theorem flip_only_in_window {a K j q : ℕ} (hj : 0 < j) (hjK : j ≤ K) (hq : 0 < q) :
    ∃ n > a, n % q = a % q ∧ bit n j = (bit a j+1)%2 ∧
      ∀ i, 0 < i → i ≤ K → i ≠ j → bit n i = bit a i := by
  let v (i : ℕ) : Fin 2 := if i=j then ⟨(bit a i+1)%2,Nat.mod_lt _ (by decide)⟩
    else ⟨bit a i,Nat.mod_lt _ (by decide)⟩
  obtain ⟨n,hn,hm,h⟩ := pattern_in_progression K q a (a+1) hq v
  exact ⟨n,hn,hm,by simpa [v] using h j hj hjK,
    fun i hi hiK hne => by simpa [v,hne] using h i hi hiK⟩

open Lean in
run_cmd
  for decl in #[``single_carry, ``unique_collision, ``exists_eraser, ``flip_polynomials,
      ``flip_row, ``pattern_in_progression, ``first_witness_in_progression, ``flip_only_in_window] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
    logInfo m!"{decl}: {axioms}"

end PascalBits
