module

public import CompactRows
public import RecordGrowth

@[expose] public section

/-! The unconditional log-log lower bound for the records of OEIS A249609. -/

namespace PascalBits.Compact

open Filter PascalBits.Records

theorem bounded_first_witness {K q : ℕ} (r : ℕ) (hK : 0<K) (hq : 0<q) :
    ∃ n : ℕ, n%q = r%q ∧ A249609ColumnTwo.a n = K ∧
      Real.log ((n:ℝ)+2) ≤ (100*((q:ℝ)+3)*Real.log 2) * ((K:ℝ)+1)^6 * (1+Real.sqrt 2)^(4*K) := by
  let v (i : Fin K) : Fin 2 := if degree i=K then 0 else 1
  obtain ⟨n,hKn,hr,hp,hs⟩ := bounded_pattern r hK hq v
  refine ⟨n,hr,?_,hs⟩
  have wt (i : ℕ) (hi : 0 < i) (hik : i ≤ K) : bit n i = if i=K then 0 else 1 := by
    let j : Fin K := ⟨i-1,by omega⟩
    have e : degree j=i := by dsimp [degree,j]; omega
    have h := hp j
    by_cases hit : i=K <;> simpa [v,e,hit] using h
  have found : ((List.range' 1 n).find? (fun j => A249609ColumnTwo.isEvil (n.choose j))) = some K := by
    apply List.find?_range'_eq_some.mpr
    have h1 : bit n K = 0 := by simpa using wt K hK le_rfl
    refine ⟨beq_iff_eq.mpr h1,?_,?_⟩
    · simp only [List.mem_range'_1]; omega
    · intro i hi hik
      change (!(bit n i == 0)) = true
      simp [wt i hi hik.le,hik.ne]
  change ((List.range' 1 n).find? (fun j => A249609ColumnTwo.isEvil (n.choose j))).getD 0 = K
  rw [found]; rfl

/-- In every positive-modulus arithmetic progression the liminf of the record
divided by log log X is at least 1/(4 log(1+√2)). -/
theorem record_liminf (q r : ℕ) (hq : 0<q) :
    ((1/(4*Real.log (1+Real.sqrt 2)) : ℝ) : EReal) ≤
      liminf (fun X : ℕ => (((record q r X : ℝ)/ll X : ℝ) : EReal)) atTop := by
  apply record_bound_of_exp_envelope (e:=6) (A:=100*((q:ℝ)+3)*Real.log 2)
    (by have h := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with K hK
  exact bounded_first_witness r hK hq

open Lean in
run_cmd
  for decl in #[``bounded_pattern, ``bounded_first_witness, ``record_liminf] do
    let ax ← collectAxioms decl
    for a in ax do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{decl} uses unexpected axiom {a}"
    logInfo m!"{decl}: {ax}"

end PascalBits.Compact

