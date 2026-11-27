module

public import CompactEvaluation

@[expose] public section

/-! Binary weights are invariant under relabeling of the fibers. Merging a pair
of singleton fibers that has one carry changes the binary weight by exactly one. -/

namespace PascalBits.Compact

private def bucket {α γ : Type*} [DecidableEq γ] (s : Finset α) (g : α → γ) (v : γ) :=
  s.filter (fun x => g x = v)

private lemma as_partitions {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (s : Finset α) (g : α → γ) (c : α → ℕ) :
    fiberWeight s g c =
      ∑ b ∈ s.image (fun x => bucket s g (g x)), ones (∑ x ∈ b, c x) := by
  classical
  have hi : Set.InjOn (bucket s g) (↑(s.image g) : Set γ) := by
    intro v hv u _ he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    have h : x ∈ bucket s g (g x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
    rw [he] at h
    exact (Finset.mem_filter.mp h).2
  have he : s.image (fun x => bucket s g (g x)) = (s.image g).image (bucket s g) := by
    rw [Finset.image_image]
    rfl
  rw [he, Finset.sum_image hi]
  rfl

lemma weight_same_fibers {α γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (g : α → γ) (h : α → δ) (c : α → ℕ)
    (he : ∀ x ∈ s, ∀ y ∈ s, g x = g y ↔ h x = h y) :
    fiberWeight s g c = fiberWeight s h c := by
  classical
  rw [as_partitions,as_partitions]
  congr 1
  apply Finset.image_congr
  intro x hx
  ext y
  simp only [bucket,Finset.mem_filter]
  exact and_congr_right fun hy => he y hy x hx

private lemma weight_union {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (s t : Finset α) (g : α → γ) (c : α → ℕ) (hd : Disjoint (s.image g) (t.image g)) :
    fiberWeight (s ∪ t) g c = fiberWeight s g c + fiberWeight t g c := by
  classical
  have same (a b : Finset α) (h : Disjoint (a.image g) (b.image g)) (v) (hv : v ∈ a.image g) :
      (a ∪ b).filter (fun x => g x = v) = a.filter (fun x => g x = v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha|hb,e⟩
      · exact ⟨ha,e⟩
      · exact False.elim (Finset.disjoint_left.mp h hv (Finset.mem_image.mpr ⟨x,hb,e⟩))
    · exact fun ⟨ha,e⟩ => ⟨Or.inl ha,e⟩
  unfold fiberWeight
  rw [Finset.image_union,Finset.sum_union hd]
  congr 1
  · exact Finset.sum_congr rfl fun v hv => by rw [same s t hd v hv]
  · exact Finset.sum_congr rfl fun v hv => by rw [Finset.union_comm s t,same t s hd.symm v hv]

/-- All differences between the two partitions are confined to two specified
monomials. Their weights are added before taking binary weight in the merged partition. -/
theorem weight_single_merge {α γ δ : Type*} [DecidableEq α] [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (u v : α) (g : α → γ) (h : α → δ) (c : α → ℕ)
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (gpair : g u = g v) (hpair : h u ≠ h v)
    (grest : ∀ x ∈ s, x ≠ u → x ≠ v → g x ≠ g u)
    (hrest : ∀ x ∈ s, x ≠ u → x ≠ v → h x ≠ h u ∧ h x ≠ h v)
    (he : ∀ x ∈ s, x ≠ u → x ≠ v → ∀ y ∈ s, y ≠ u → y ≠ v →
      (g x = g y ↔ h x = h y))
    (carry : ones (c u+c v)+1 = ones (c u)+ones (c v)) :
    fiberWeight s g c + 1 = fiberWeight s h c := by
  classical
  let R := (s.erase u).erase v
  have memR {x} : x ∈ R ↔ x ∈ s ∧ x ≠ u ∧ x ≠ v := by
    simp only [R,Finset.mem_erase]; tauto
  have split : s = R ∪ {u,v} := by ext x; simp only [Finset.mem_union, memR,
    Finset.mem_insert,Finset.mem_singleton]; grind
  have dg : Disjoint (R.image g) (({u,v} : Finset α).image g) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,h1,h2⟩ := memR.mp hx
    apply grest x hs h1 h2
    simpa [gpair] using hz'
  have dh : Disjoint (R.image h) (({u,v} : Finset α).image h) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,h1,h2⟩ := memR.mp hx
    obtain ⟨ha,hb⟩ := hrest x hs h1 h2
    simp [ha,hb] at hz'
  have same : fiberWeight R g c = fiberWeight R h c := by
    apply weight_same_fibers
    intro x hx y hy
    obtain ⟨hx,h1,h2⟩ := memR.mp hx
    obtain ⟨hy,h3,h4⟩ := memR.mp hy
    exact he x hx h1 h2 y hy h3 h4
  have eg : fiberWeight {u,v} g c = ones (c u+c v) := by
    simp [fiberWeight,gpair,huv,Finset.sum_filter]
  have eh : fiberWeight {u,v} h c = ones (c u)+ones (c v) := by
    simp [fiberWeight,hpair,hpair.symm,huv,Finset.sum_filter]
  rw [split,weight_union _ _ _ _ dg,weight_union _ _ _ _ dh,same,eg,eh]
  omega

end PascalBits.Compact

