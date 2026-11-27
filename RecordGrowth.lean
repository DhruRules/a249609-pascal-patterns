module

public import FirstWitness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-! Record maxima in arithmetic progressions and inversion of a uniform witness cost. -/
open Filter
open scoped Topology

namespace PascalBits.Records

def record (q r X : ℕ) :=
  ((Finset.range (X+1)).filter (fun n => n % q = r % q)).sup A249609ColumnTwo.a

theorem le_record {n q r X : ℕ} (hn : n ≤ X) (hr : n%q = r%q) :
    A249609ColumnTwo.a n ≤ record q r X :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩)

theorem tendsto_record (q r : ℕ) (hq : 0 < q) : Tendsto (record q r) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  obtain ⟨n,_,hr,he⟩ := PascalBits.first_witness_in_progression (m+1) q r 0 (by omega) hq
  filter_upwards [eventually_ge_atTop n] with X hX
  have h := le_record hX hr
  omega

noncomputable def ll (x : ℝ) := Real.log (Real.log x)

lemma ll_atTop : Tendsto (fun n : ℕ => ll n) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma reflect_cost {X n : ℕ} (hX : 2 ≤ X) (h : ll (n+2) ≤ ll X) : n ≤ X := by
  by_contra! hn
  have hXR : (1:ℝ) < X := by exact_mod_cast (show 1<X by omega)
  have hnx : (X:ℝ) < (n:ℝ)+2 := by exact_mod_cast (show X < n+2 by omega)
  exact (not_lt_of_ge h) (Real.log_lt_log (Real.log_pos hXR) (Real.log_lt_log (by linarith) hnx))

/-- All slopes strictly larger than c eventually bound the double-logarithmic
cost of a row with prescribed first witness k in the fixed progression. -/
def WitnessCost (q r : ℕ) (c : ℝ) : Prop :=
  ∀ d > c, ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
    n%q = r%q ∧ A249609ColumnTwo.a n = k ∧ ll (n+2) ≤ d*k

noncomputable def slope := 4 * Real.log (1 + Real.sqrt 2)

lemma slope_pos : 0 < slope := by
  have h : 1 < 1 + Real.sqrt 2 := by
    have hs : 0 < Real.sqrt 2 := by positivity
    linarith
  exact mul_pos (by norm_num) (Real.log_pos h)

/-- Absorb a uniform logarithmic error into any larger linear slope. -/
theorem cost_of_log_error {q r : ℕ} {c C : ℝ} (hC : 0 ≤ C)
    (cost : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      n%q = r%q ∧ A249609ColumnTwo.a n = k ∧ ll (n+2) ≤ c*k + C*Real.log (k+1)) :
    WitnessCost q r c := by
  intro d hd
  let ε := (d-c)/(2*(C+1))
  have hden : 0 < 2*(C+1) := by linarith
  have he : 0 < ε := div_pos (sub_pos.mpr hd) hden
  have heq : ε * (2*(C+1)) = d-c := div_mul_cancel₀ _ hden.ne'
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Real.isLittleO_log_id_atTop.bound he)
  filter_upwards [cost, eventually_ge_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop R]
    with k hk hk1 hkR
  obtain ⟨n,hr,hw,hn⟩ := hk
  refine ⟨n,hr,hw,hn.trans ?_⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h := hR ((k:ℝ)+1) (by linarith)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (k:ℝ)+1)),
    abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)+1)] at h
  have hl : C * Real.log (k+1) ≤ (C*ε)*(2*k) := by
    calc
      _ ≤ C*(ε*(k+1)) := mul_le_mul_of_nonneg_left h hC
      _ = (C*ε)*(k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC he.le)
  have hcoef : 2*(C*ε) ≤ d-c := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef (by linarith : (0:ℝ) ≤ k)]

theorem ratio_eventually {q r : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hbc : b < 1/c) (cost : WitnessCost q r c) :
    ∀ᶠ X : ℕ in atTop, b ≤ (record q r X : ℝ)/ll X := by
  have hcb : c < 1/b := (lt_div_iff₀ hb).2 (by
    simpa [mul_comm] using (lt_div_iff₀ hc).1 hbc)
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  have hd : 0 < d := hc.trans hcd
  have hpos : 0 < 1-d*b := sub_pos.mpr ((lt_div_iff₀ hb).1 hdb)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (cost d hcd)
  filter_upwards [eventually_ge_atTop 2, ll_atTop.eventually_ge_atTop 1,
    ll_atTop.eventually_ge_atTop ((K:ℝ)/b), ll_atTop.eventually_ge_atTop (d/(1-d*b))]
    with X hX hL hKX hDX
  let k := ⌈b*ll X⌉₊
  have hl : 0 < ll X := by linarith
  have hlo : b*ll X ≤ (k:ℝ) := Nat.le_ceil _
  have hhi : (k:ℝ) < b*ll X+1 := Nat.ceil_lt_add_one (mul_nonneg hb.le hl.le)
  have hk : K ≤ k := by
    have h := (div_le_iff₀ hb).1 hKX
    have : (K:ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨n,hr,hw,hn⟩ := hK k hk
  have hbound : d*(k:ℝ) ≤ ll X := by
    have hdX := (div_le_iff₀ hpos).1 hDX
    nlinarith [mul_le_mul_of_nonneg_left hhi.le hd.le]
  have hr' := le_record (reflect_cost hX (hn.trans hbound)) hr
  rw [hw] at hr'
  apply (le_div_iff₀ hl).2
  exact hlo.trans (by exact_mod_cast hr')

/-- Extended reals allow the actual record ratio to grow without bound. -/
theorem liminf_of_cost {q r : ℕ} {c : ℝ} (hc : 0 < c) (cost : WitnessCost q r c) :
    ((1/c : ℝ) : EReal) ≤ liminf (fun X : ℕ => (((record q r X : ℝ)/ll X : ℝ) : EReal)) atTop := by
  apply (le_liminf_iff').2
  intro a ha
  by_cases hbot : a = ⊥
  · subst a; exact Eventually.of_forall fun _ => bot_le
  have ht : a ≠ ⊤ := ne_top_of_lt ha
  rw [← EReal.coe_toReal ht hbot] at ha ⊢
  have hy := EReal.coe_lt_coe_iff.mp ha
  have hp : (0:ℝ) < 1/c := by positivity
  obtain ⟨b,hb,hbc⟩ := exists_between (max_lt hy hp)
  filter_upwards [ratio_eventually hc ((le_max_right _ _).trans_lt hb) hbc cost] with X hX
  exact EReal.coe_le_coe ((le_max_left _ _).trans (hb.le.trans hX))

/-- The exact record constant from a uniform Pascal first-witness size estimate. -/
theorem record_bound_of_row_estimate {q r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (rows : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      n%q = r%q ∧ A249609ColumnTwo.a n = k ∧
      ll (n+2) ≤ slope*k + C*Real.log (k+1)) :
    ((1/(4*Real.log (1+Real.sqrt 2)) : ℝ) : EReal) ≤
      liminf (fun X : ℕ => (((record q r X : ℝ)/ll X : ℝ) : EReal)) atTop :=
  liminf_of_cost slope_pos (cost_of_log_error hC rows)

/-- A polynomial factor outside the exponential label bound leaves the final
record constant unchanged. This version takes the logarithm only once in its premise. -/
theorem record_bound_of_exp_envelope {q r e : ℕ} {A : ℝ} (hA : 0 < A)
    (rows : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, n%q = r%q ∧ A249609ColumnTwo.a n = k ∧
      Real.log (n+2) ≤ A * (k+1)^e * (1+Real.sqrt 2)^(4*k)) :
    ((1/(4*Real.log (1+Real.sqrt 2)) : ℝ) : EReal) ≤
      liminf (fun X : ℕ => (((record q r X : ℝ)/ll X : ℝ) : EReal)) atTop := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := |Real.log A|/Real.log 2
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) h2.le
  have heq : B*Real.log 2 = |Real.log A| := div_mul_cancel₀ _ h2.ne'
  apply record_bound_of_row_estimate (C:=B+e) (by positivity)
  filter_upwards [rows,eventually_ge_atTop (1:ℕ)] with k hk hk1
  obtain ⟨n,hr,hw,hs⟩ := hk
  refine ⟨n,hr,hw,?_⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : 0 < (k:ℝ)+1 := by linarith
  have hb0 : 0 < 1+Real.sqrt 2 := by positivity
  have hp : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h := Real.log_le_log hp hs
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hA.ne' (by positivity),
    Real.log_pow,Real.log_pow] at h
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ (k:ℝ)+1)
  have hBA : Real.log A ≤ B*Real.log (k+1) :=
    (le_abs_self _).trans (heq ▸ mul_le_mul_of_nonneg_left hl hB)
  unfold ll slope
  push_cast at h
  linarith

end PascalBits.Records

