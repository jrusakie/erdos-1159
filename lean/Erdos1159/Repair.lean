import Erdos1159.Incidence

/-!
# Deterministic completion of a partial blocking set

At an uncovered line, remove points that would use a line of small
initial slack twice. Among the remaining candidates choose a point
with small total potential. The argument is for linear set systems.
-/
open Finset
open scoped Classical

namespace Erdos1159.Repair
noncomputable section

variable {P L : Type*} [Membership P L] [Fintype L]

def pot (τ : ℕ) (U : Finset P) (L : Type*) [Membership P L] [Fintype L] : ℕ :=
  ∑ J : L, τ ^ hits U J

def price (τ : ℕ) (U : Finset P) (L : Type*) [Membership P L] [Fintype L] (x : P) : ℕ :=
  ∑ J : L, if x ∈ J then τ ^ hits U J else 0

def heavy (S : Finset P) (L : Type*) [Membership P L] [Fintype L] (b d : ℕ)
    (x : P) : Finset L := univ.filter fun J => x ∈ J ∧ b < hits S J + d

def banned (K : Finset L) (A : Finset P) : Finset P := K.biUnion (sectionOf A)

def emptyLines (S : Finset P) (L : Type*) [Membership P L] [Fintype L] : Finset L :=
  univ.filter fun J => hits S J = 0

theorem pot_insert {x : P} {U : Finset P} (hx : x ∉ U) (τ : ℕ) :
    pot τ (insert x U) L ≤ pot τ U L + τ * price τ U L x := by
  unfold pot price
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro J _
  rw [hits_insert hx]
  by_cases h : x ∈ J
  · simp only [h, ite_true, pow_succ, mul_comm τ]
    exact Nat.le_add_left _ _
  · simp [h]

theorem potential_cap {U : Finset P} {τ d : ℕ} (ht : 1 ≤ τ)
    (hp : pot τ U L < τ ^ d) (J : L) : hits U J < d := by
  have he : τ ^ hits U J ≤ pot τ U L :=
    single_le_sum (f := fun K : L => τ ^ hits U K) (by intros; omega) (mem_univ J)
  by_contra! h
  exact hp.not_ge ((Nat.pow_le_pow_right ht h).trans he)

variable [Configuration.Nondegenerate P L]

theorem cost_sum {U A : Finset P} {R : L} (hh : hits U R = 0)
    (ha : ∀ x ∈ A, x ∈ R) (τ : ℕ) :
    ∑ x ∈ A, price τ U L x ≤ pot τ U L + A.card := by
  unfold price pot
  rw [sum_comm]
  calc
    _ ≤ ∑ J : L, (τ ^ hits U J + if J = R then A.card else 0) := by
      apply sum_le_sum
      intro J _
      rw [← sum_filter, sum_const, smul_eq_mul]
      by_cases h : J = R
      · subst J
        simp only [hh, pow_zero, mul_one, ite_true]
        exact le_trans (card_filter_le _ _) (Nat.le_add_left _ _)
      · simp only [h, ite_false, add_zero]
        exact mul_le_of_le_one_left (Nat.zero_le _) (one_crossing h ha)
    _ = _ := by simp [sum_add_distrib]

theorem cheap_point {U A : Finset P} {R : L} {m τ : ℕ} (hh : hits U R = 0)
    (ha : ∀ x ∈ A, x ∈ R) (hm : 0 < m) (ham : m ≤ A.card)
    (hp : pot τ U L ≤ 2 * Fintype.card L) (hv : m ≤ Fintype.card L) :
    ∃ x ∈ A, m * price τ U L x ≤ 3 * Fintype.card L := by
  have h : m * (∑ x ∈ A, price τ U L x) ≤ A.card * (3 * Fintype.card L) := by
    refine le_trans (Nat.mul_le_mul_left m (cost_sum hh ha τ)) ?_
    rw [mul_add]
    have h₁ := Nat.mul_le_mul ham hp
    have h₂ := Nat.mul_le_mul_right A.card hv
    nlinarith
  refine exists_le_of_sum_le (card_pos.mp (hm.trans_le ham))
    (f := fun x => m * price τ U L x) (g := fun _ => 3 * Fintype.card L) ?_
  rw [← mul_sum, sum_const, smul_eq_mul]
  exact h

omit [Fintype L] in
theorem allowed_card {A U : Finset P} {R : L} (hr : hits U R = 0)
    (ha : ∀ x ∈ A, x ∈ R) (H : P → Finset L)
    (hH : ∀ x J, J ∈ H x → x ∈ J) {w m : ℕ}
    (hw : ∀ x, (H x).card ≤ w) (hm : m + U.card * w ≤ A.card) :
    m ≤ (A \ banned (U.biUnion H) A).card := by
  have hR : R ∉ U.biUnion H := by
    intro h
    obtain ⟨x,hx,hJ⟩ := mem_biUnion.mp h
    exact hits_zero.mp hr _ hx (hH x R hJ)
  have hB : (banned (U.biUnion H) A).card ≤ U.card * w := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _ ∈ U.biUnion H, 1 := by
        apply sum_le_sum
        intro J hJ
        exact one_crossing (J := J) (R := R) (fun e => hR (e ▸ hJ)) ha
      _ = (U.biUnion H).card := by simp
      _ ≤ ∑ x ∈ U, (H x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ U, w := sum_le_sum fun x _ => hw x
      _ = _ := by simp
  refine le_trans ?_ (le_card_sdiff _ _)
  omega


variable {S : Finset P} {b d τ m h w : ℕ} {A : L → Finset P}

/-- Input to the finishing argument. No distributional conditions appear here. -/
structure Seed (S : Finset P) (A : L → Finset P) (b d τ m h w : ℕ) : Prop where
  capped : ∀ J : L, hits S J ≤ b
  missing : (emptyLines S L).card ≤ h
  available : ∀ R ∈ emptyLines S L, m + h * w ≤ (A R).card
  incident : ∀ R ∈ emptyLines S L, ∀ x ∈ A R, x ∈ R
  slack : ∀ R ∈ emptyLines S L, ∀ x ∈ A R, ∀ J : L, x ∈ J → hits S J < b
  sparse : ∀ x : P, (heavy S L b d x).card ≤ w
  pos : 0 < m
  size : m ≤ Fintype.card L
  base : 1 ≤ τ
  budget : 3 * h * τ ≤ m
  threshold : 2 * Fintype.card L < τ ^ d

structure Safe (S U : Finset P) (L : Type*) [Membership P L] (b d : ℕ) : Prop where
  disjoint : Disjoint S U
  small : ∀ J : L, b < hits S J + d → hits U J ≤ 1
  room : ∀ J : L, 0 < hits U J → hits S J < b

omit [Fintype L] [Configuration.Nondegenerate P L] in
theorem safe_add {U : Finset P} {x : P} (hu : Safe S U L b d)
    (hx : x ∉ S) (hx' : x ∉ U)
    (hs : ∀ J : L, x ∈ J → hits S J < b)
    (avoid : ∀ y ∈ U, ∀ J : L, y ∈ J → b < hits S J + d → x ∉ J) :
    Safe S (insert x U) L b d := by
  constructor
  · rw [disjoint_insert_right]
    exact ⟨hx, hu.disjoint⟩
  · intro J h
    rw [hits_insert hx']
    by_cases hJ : x ∈ J
    · have h0 : hits U J = 0 :=
        hits_zero.mpr fun y hy h' => avoid y hy J h' h hJ
      simp [h0, hJ]
    · simpa [hJ] using hu.small J h
  · intro J h
    by_cases hJ : x ∈ J
    · exact hs J hJ
    · apply hu.room
      simpa [hits_insert hx', hJ] using h

omit [Configuration.Nondegenerate P L] in
theorem pot_bound (c : Seed S A b d τ m h w)
    {U : Finset P} {i : ℕ} (hi : i ≤ h)
    (hu : m * pot τ U L ≤ (m + 3*i*τ) * Fintype.card L) :
    pot τ U L ≤ 2 * Fintype.card L := by
  apply le_of_mul_le_mul_left _ c.pos
  refine hu.trans ?_
  have hh : 3 * i * τ ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hi)).trans c.budget
  calc
    _ ≤ (m + m) * Fintype.card L := Nat.mul_le_mul_right _ (Nat.add_le_add_left hh m)
    _ = _ := by ring

/-- Each new point can be chosen without putting a second new point on
a heavy row. The total weighted cost grows at most linearly. -/
theorem extend (c : Seed S A b d τ m h w) (T : Finset L)
    (ht : T ⊆ emptyLines S L) :
    ∃ U : Finset P, U.card ≤ T.card ∧ Safe S U L b d ∧
      (∀ R ∈ T, 0 < hits U R) ∧
      m * pot τ U L ≤ (m + 3*T.card*τ) * Fintype.card L := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, le_rfl, ?_, ?_, ?_⟩
    · constructor <;> simp [hits, sectionOf]
    · simp
    · simp [pot, hits, sectionOf]
  | @insert R T hR ih =>
    have hsub : T ⊆ emptyLines S L := (subset_insert _ _).trans ht
    have hr : R ∈ emptyLines S L := ht (mem_insert_self _ _)
    have hi := (card_le_card hsub).trans c.missing
    obtain ⟨U,hu,hSafe,hcov,hpot⟩ := ih hsub
    rw [card_insert_of_notMem hR]
    by_cases hdone : 0 < hits U R
    · refine ⟨U, by omega, hSafe, ?_, ?_⟩
      · simpa [hdone] using And.intro hdone hcov
      · exact hpot.trans (by gcongr; omega)
    have hzero : hits U R = 0 := by omega
    let B := banned (U.biUnion (heavy S L b d)) (A R)
    have hnum : m ≤ (A R \ B).card := by
      refine allowed_card hzero (c.incident R hr) (heavy S L b d)
        (fun _ _ h => (mem_filter.mp h).2.1) c.sparse ?_
      refine le_trans ?_ (c.available R hr)
      have := hu.trans hi
      gcongr
    have hrow : ∀ x ∈ A R \ B, x ∈ R :=
      fun x h => c.incident R hr x (mem_sdiff.mp h).1
    obtain ⟨x,hx,hprice⟩ := cheap_point hzero hrow c.pos hnum (pot_bound c hi hpot) c.size
    have hxR := hrow x hx
    have hxS : x ∉ S := fun hy => hits_zero.mp (mem_filter.mp hr).2 _ hy hxR
    have hxU : x ∉ U := fun hy => hits_zero.mp hzero _ hy hxR
    obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
    refine ⟨insert x U, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hxU]
      omega
    · refine safe_add hSafe hxS hxU (c.slack R hr x hxA) ?_
      intro y hy J hyJ hJ hxJ
      apply hxB
      exact mem_biUnion.mpr ⟨J, mem_biUnion.mpr ⟨y,hy,
        mem_filter.mpr ⟨mem_univ _,hyJ,hJ⟩⟩, section_iff.mpr ⟨hxA,hxJ⟩⟩
    · intro J hJ
      rw [hits_insert hxU]
      rcases mem_insert.mp hJ with rfl | hj
      · simp [hxR]
      · exact (hcov J hj).trans_le (Nat.le_add_right _ _)
    · calc
        m * pot τ (insert x U) L ≤ m * (pot τ U L + τ * price τ U L x) :=
          Nat.mul_le_mul_left _ (pot_insert hxU τ)
        _ = m * pot τ U L + τ * (m * price τ U L x) := by ring
        _ ≤ (m + 3*T.card*τ) * Fintype.card L + τ * (3 * Fintype.card L) :=
          Nat.add_le_add hpot (Nat.mul_le_mul_left τ hprice)
        _ = _ := by ring

/-- Deterministic completion, including both bounds for every line. -/
theorem finish (c : Seed S A b d τ m h w) :
    ∃ V : Finset P, S ⊆ V ∧ V.card ≤ S.card + h ∧
      ∀ J : L, 1 ≤ hits V J ∧ hits V J ≤ b := by
  obtain ⟨U,hu,hs,hcov,hpot⟩ := extend c (emptyLines S L) (Subset.refl _)
  have he := (pot_bound c c.missing hpot).trans_lt c.threshold
  refine ⟨S ∪ U, subset_union_left, ?_, ?_⟩
  · rw [card_union_of_disjoint hs.disjoint]
    exact Nat.add_le_add_left (hu.trans c.missing) _
  intro J
  rw [hits_disjoint_union hs.disjoint]
  constructor
  · by_cases hJ : hits S J = 0
    · have := hcov J (mem_filter.mpr ⟨mem_univ _, hJ⟩)
      omega
    · omega
  · have := potential_cap c.base he J
    have := c.capped J
    by_cases hJ : 0 < hits U J
    · have := hs.room J hJ
      have := hs.small J
      omega
    · omega

end
end Erdos1159.Repair
