module

public import CompactExpansion
public import CompactScales

@[expose] public section

namespace PascalBits.Compact

def degree {K} (j : Fin K) := j.val+1

def knob {K} (b : Fin K → Bool) (j : Fin K) := degree j + (if b j then 1 else 0)
def allCode {K} (w : Fin K → ℕ) (x : PairMon K) (i : Fin K) := x.1 i + w i*x.2 i

noncomputable def choiceWeight {K} (F : Fin K → ℕ → ℕ) (S : Var K → ℕ) (b : Fin K → Bool) (j : Fin K) :=
  fiberWeight (support K (degree j)) (allCode (knob b)) (coef (F j) S)

private lemma code_update {K} (b : Fin K → Bool) (j : Fin K) (e : Bool) :
    allCode (knob (Function.update b j e)) = code j (degree j + (if e then 1 else 0)) (knob b) := by
  funext x i
  by_cases h : i=j <;> simp [allCode,code,knob,h]

private lemma knob_pos {K} (b : Fin K → Bool) (i : Fin K) : 0 < knob b i := by simp [knob,degree]

/-- Triangularly prescribe all grouped parities using one Boolean choice per column. -/
theorem compact_choices {K H : ℕ} (F : Fin K → ℕ → ℕ)
    (pos : ∀ j, 0<F j (degree j) ∧ 0<F j 1)
    (bound : ∀ j, F j (degree j) ≤ 2^H ∧ F j 1 ≤ 2^H) (v : Fin K → Fin 2) :
    ∃ (S : Var K → ℕ) (b : Fin K → Bool),
      (∀ z, S z ≤ 2^((K+2)*(H+2))) ∧ ∀ i, choiceWeight F S b i % 2 = (v i).val := by
  classical
  have pa (j : Fin K) := scale_pair (Nat.succ_pos j.val) (pos j).1 (pos j).2 (bound j).1 (bound j).2
  choose X Y hX hY hc using pa
  let S : Var K → ℕ := Sum.elim X Y
  have hS (z : Var K) : S z ≤ 2^((K+2)*(H+2)) := by
    cases z with
    | inl j => exact (hX j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by
        dsimp [degree]; omega)))
    | inr j => exact (hY j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by
        dsimp [degree]; omega)))
  have earlier (b : Fin K → Bool) (i j : Fin K) (hi : i.val < j.val) :
      choiceWeight F S (Function.update b j false) i = choiceWeight F S (Function.update b j true) i := by
    unfold choiceWeight
    simp only [code_update,Bool.false_eq_true,if_false,add_zero,if_true]
    apply weight_below _ _ (knob_pos b)
    intro x hx; have h := mem_support.mp hx; dsimp [degree] at *; omega
  have target (b : Fin K → Bool) (j : Fin K) :
      choiceWeight F S (Function.update b j false) j + 1 = choiceWeight F S (Function.update b j true) j := by
    unfold choiceWeight
    simp only [code_update,Bool.false_eq_true,if_false,add_zero,if_true]
    apply weight_target _ (Nat.succ_pos _) _ (knob_pos b) _ _ (fun _ h => mem_support.mp h)
    · simp
    · simp
    · simp only [coeff_pure_X,coeff_pure_Y]
      exact hc j
  have build (m : ℕ) (hm : m ≤ K) :
      ∃ b : Fin K → Bool, ∀ i : Fin K, i.val < m → choiceWeight F S b i % 2 = (v i).val := by
    induction m with
    | zero => exact ⟨fun _ => false,fun i h => by omega⟩
    | succ m ih =>
      obtain ⟨b,hh⟩ := ih (by omega)
      let j : Fin K := ⟨m,by omega⟩
      have hfix (e : Bool) (i : Fin K) (hi : i.val < m) :
          choiceWeight F S (Function.update b j e) i % 2 = (v i).val := by
        have hlow := earlier b i j hi
        have old : Function.update b j (b j) = b := Function.update_eq_self _ _
        cases h : b j <;> cases e <;> simp only [h] at old <;> first
          | rw [old]; exact hh i hi
          | rw [hlow,old]; exact hh i hi
          | rw [← hlow,old]; exact hh i hi
      have pick : ∃ e : Bool, choiceWeight F S (Function.update b j e) j % 2 = (v j).val := by
        have ht := target b j
        have hv := (v j).isLt
        by_cases h : choiceWeight F S (Function.update b j false) j % 2 = (v j).val
        · exact ⟨false,h⟩
        · exact ⟨true,by omega⟩
      obtain ⟨e,he⟩ := pick
      refine ⟨Function.update b j e,fun i hi => ?_⟩
      by_cases h : i.val < m
      · exact hfix e i h
      · have h' : i=j := Fin.ext (by change i.val=m; omega)
        simpa [h'] using he
  obtain ⟨b,hb⟩ := build K le_rfl
  exact ⟨S,b,hS,fun i => hb i i.isLt⟩

end PascalBits.Compact

