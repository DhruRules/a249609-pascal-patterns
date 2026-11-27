module

public import CompactFibers

@[expose] public section

/-! In degree at most d a coordinate whose weights change from (1,d+1) to
(1,d) creates only the pure degree-d / pure linear collision. -/

namespace PascalBits.Compact

abbrev PairMon (K : ℕ) := (Fin K → ℕ) × (Fin K → ℕ)

def mass {K} (x : PairMon K) := ∑ i, (x.1 i + x.2 i)

def axis {K} (j : Fin K) (a b : ℕ) : PairMon K :=
  (fun i => if i=j then a else 0, fun i => if i=j then b else 0)

def code {K} (j : Fin K) (d : ℕ) (w : Fin K → ℕ) (x : PairMon K) (i : Fin K) :=
  x.1 i + (if i=j then d else w i)*x.2 i

private lemma mass_one {K} (x : PairMon K) (j : Fin K) : x.1 j+x.2 j ≤ mass x :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (x.1 i+x.2 i)) (Finset.mem_univ j)

private lemma exhausted {K d} {j : Fin K} {x : PairMon K}
    (hm : mass x ≤ d) (hx : x.1 j = d) (hy : x.2 j = 0) : x = axis j d 0 := by
  have hz (i : Fin K) (hne : i ≠ j) : x.1 i = 0 ∧ x.2 i = 0 := by
    have h : ∑ k ∈ ({i,j} : Finset (Fin K)), (x.1 k+x.2 k) ≤ mass x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp [hne,hx,hy] at h
    omega
  apply Prod.ext <;> funext i <;> by_cases e : i=j
  · simpa [axis,e] using hx
  · simpa [axis,e] using (hz i e).1
  · simpa [axis,e] using hy
  · simpa [axis,e] using (hz i e).2

private lemma axis_of_code {K D a b} {j : Fin K} {w : Fin K → ℕ}
    (hw : ∀ i, 0 < w i) {x : PairMon K}
    (h : ∀ i, i ≠ j → code j D w x i = 0) (hx : x.1 j=a) (hy : x.2 j=b) :
    x = axis j a b := by
  have hz (i : Fin K) (hne : i ≠ j) : x.1 i = 0 ∧ x.2 i = 0 := by
    have e := h i hne
    simp [code,hne] at e
    exact ⟨e.1,e.2.resolve_left (hw i).ne'⟩
  apply Prod.ext <;> funext i <;> by_cases e : i=j
  · simpa [axis,e] using hx
  · simpa [axis,e] using (hz i e).1
  · simpa [axis,e] using hy
  · simpa [axis,e] using (hz i e).2

private lemma pair_cases {K d} {j : Fin K} {w : Fin K → ℕ} (hw : ∀ i, 0 < w i)
    {x y : PairMon K} (hm : mass x ≤ d)
    (he : code j d w x = code j d w y)
    (hx : x.1 j=d) (hy : x.2 j=0) (hu : y.1 j=0) (hv : y.2 j=1) :
    x = axis j d 0 ∧ y = axis j 0 1 := by
  have htop := exhausted hm hx hy
  refine ⟨htop,axis_of_code (D:=d) hw (fun i hi => ?_) hu hv⟩
  rw [← congrFun he i,htop]
  simp [code,axis,hi]

private lemma change_coord {K d e} {j : Fin K} {w : Fin K → ℕ} {x y : PairMon K}
    (h : code j d w x = code j d w y) (hx : x.1 j=y.1 j) (hy : x.2 j=y.2 j) :
    code j e w x = code j e w y := by
  funext i
  by_cases hi : i=j
  · subst i; simp [code,hx,hy]
  · simpa [code,hi] using congrFun h i

private lemma high_local {K d} {j : Fin K} {w : Fin K → ℕ} {x y : PairMon K}
    (hm : mass x ≤ d) (hn : mass y ≤ d) (he : code j (d+1) w x = code j (d+1) w y) :
    x.1 j=y.1 j ∧ x.2 j=y.2 j := by
  have hx := (mass_one x j).trans hm
  have hy := (mass_one y j).trans hn
  have hl := congrFun he j
  simp only [code] at hl
  rcases unique_collision (Nat.succ_pos d) (by omega : x.1 j+x.2 j ≤ d+1)
    (by omega : y.1 j+y.2 j ≤ d+1) hl with h|h|h
  · exact h
  · omega
  · omega

/-- A relation between grouped exponent vectors is preserved except for the
two pure monomials. The other K-1 coordinate weights are arbitrary positive integers. -/
theorem switch_collision {K d} {j : Fin K} {w : Fin K → ℕ} (hd : 0<d)
    (hw : ∀ i, 0<w i) {x y : PairMon K} (hm : mass x ≤ d) (hn : mass y ≤ d)
    (he : code j d w x = code j d w y) :
    code j (d+1) w x = code j (d+1) w y ∨
      (x = axis j d 0 ∧ y = axis j 0 1) ∨ (y = axis j d 0 ∧ x = axis j 0 1) := by
  have hl := congrFun he j
  simp only [code] at hl
  rcases unique_collision hd ((mass_one x j).trans hm) ((mass_one y j).trans hn) hl with h|h|h
  · exact Or.inl (change_coord he h.1 h.2)
  · exact Or.inr (Or.inl (pair_cases hw hm he h.1 h.2.1 h.2.2.1 h.2.2.2))
  · exact Or.inr (Or.inr (pair_cases hw hn he.symm h.1 h.2.1 h.2.2.1 h.2.2.2))

private lemma axis_single {K D a b} {j : Fin K} {w : Fin K → ℕ} (hw : ∀ i, 0<w i)
    {x : PairMon K} (he : code j D w x = code j D w (axis j a b))
    (hx : x.1 j = (axis j a b).1 j) (hy : x.2 j = (axis j a b).2 j) : x = axis j a b :=
  axis_of_code (D:=D) hw (fun i hi => by rw [congrFun he i]; simp [code,axis,hi])
    (by simpa [axis] using hx) (by simpa [axis] using hy)

@[simp] lemma mass_axis {K} (j : Fin K) (a b : ℕ) : mass (axis j a b) = a+b := by
  simp [mass,axis,Finset.sum_add_distrib]

/-- All lower-degree polynomial weights survive a switch, including any
collisions already present in the other coordinates. -/
theorem weight_below {K d} (j : Fin K) (w : Fin K → ℕ) (hw : ∀ i, 0<w i)
    (s : Finset (PairMon K)) (c : PairMon K → ℕ) (hs : ∀ x ∈ s, mass x < d) :
    fiberWeight s (code j d w) c = fiberWeight s (code j (d+1) w) c := by
  classical
  apply weight_same_fibers
  intro x hx y hy
  have hm := hs x hx
  have hn := hs y hy
  constructor
  · intro he
    rcases switch_collision (by omega) hw hm.le hn.le he with h|⟨rfl,_⟩|⟨rfl,_⟩
    · exact h
    · simp at hm
    · simp at hn
  · intro he
    obtain ⟨h1,h2⟩ := high_local hm.le hn.le he
    exact change_coord he h1 h2

/-- The same switch produces exactly one carry in degree d whenever the pure
coefficients have the indicated binary addition identity. -/
theorem weight_target {K d} (j : Fin K) (hd : 0<d) (w : Fin K → ℕ) (hw : ∀ i, 0<w i)
    (s : Finset (PairMon K)) (c : PairMon K → ℕ) (hs : ∀ x ∈ s, mass x ≤ d)
    (ht : axis j d 0 ∈ s) (hl : axis j 0 1 ∈ s)
    (hc : ones (c (axis j d 0)+c (axis j 0 1))+1 =
      ones (c (axis j d 0))+ones (c (axis j 0 1))) :
    fiberWeight s (code j d w) c + 1 = fiberWeight s (code j (d+1) w) c := by
  classical
  have pair : code j d w (axis j d 0) = code j d w (axis j 0 1) := by
    funext i; by_cases hi : i=j <;> simp [code,axis,hi]
  have htoplin : axis j d 0 ≠ axis j 0 1 := by
    intro e
    have h := congrArg (fun x : PairMon K => x.1 j) e
    simp [axis,hd.ne'] at h
  have same {x y : PairMon K} (hx : x∈s) (hy : y∈s) (he : code j (d+1) w x = code j (d+1) w y) :
      x.1 j=y.1 j ∧ x.2 j=y.2 j := high_local (hs x hx) (hs y hy) he
  have hi (x : PairMon K) (hx : x∈s) (h1 : x≠axis j d 0) (h2 : x≠axis j 0 1) :
      code j (d+1) w x ≠ code j (d+1) w (axis j d 0) ∧
      code j (d+1) w x ≠ code j (d+1) w (axis j 0 1) :=
    ⟨fun he => h1 (axis_single hw he (same hx ht he).1 (same hx ht he).2),
     fun he => h2 (axis_single hw he (same hx hl he).1 (same hx hl he).2)⟩
  apply weight_single_merge s _ _ _ _ _ ht hl htoplin pair _ _ hi _ hc
  · intro he
    exact htoplin (axis_single hw he (same ht hl he).1 (same ht hl he).2)
  · intro x hx h1 h2 he
    rcases switch_collision hd hw (hs x hx) (hs _ ht) he with h | h | h
    · exact (hi x hx h1 h2).1 h
    · exact h1 h.1
    · exact h2 h.2
  · intro x hx h1 h2 y hy _ _
    constructor
    · intro he
      rcases switch_collision hd hw (hs x hx) (hs y hy) he with h|h|h
      · exact h
      · exact (h1 h.1).elim
      · exact (h2 h.2).elim
    · intro he
      obtain ⟨ha,hb⟩ := same hx hy he
      exact change_coord he ha hb

end PascalBits.Compact

