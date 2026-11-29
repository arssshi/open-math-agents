import OMAStatements.S_oeis_a064537

/-!
# OEIS A064537: finite permutations and the range of their limit

`B k i` is the label at position `i` after `k` swaps. Its inverse, `track k m`,
is the position of label `m` at the same stage. The first `k` positions have
already stabilized, so `track k m ≤ k` certifies a preimage of `m` under `a`.
Conversely, every preimage `i` gives such a certificate at stage `i`.

The final equivalence leaves open whether every positive label has a certificate.
Source: [OEIS A064537](https://oeis.org/A064537).
-/

namespace OMA.S_oeis_a064537

theorem P_of_le {k i : ℕ} (hi : i ≤ k) : P k i = i := by
  unfold P
  split_ifs <;> omega

theorem P_involutive (k : ℕ) : Function.Involutive (P k) := by
  intro i
  unfold P
  split_ifs <;> omega

theorem P_pos_iff (k i : ℕ) : 0 < P k i ↔ 0 < i := by
  unfold P
  split_ifs <;> omega

/-- Follow a label forwards through the successive block swaps. -/
def track : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => P (k + 1) (track k m)

@[simp] theorem track_B (k i : ℕ) : track k (B k i) = i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change P (k + 1) (track k (B k (P (k + 1) i))) = i
    rw [ih, P_involutive (k + 1) i]

@[simp] theorem B_track (k m : ℕ) : B k (track k m) = m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change B k (P (k + 1) (P (k + 1) (track k m))) = m
    rw [P_involutive (k + 1) (track k m), ih]

/-- The finite-stage permutation with its explicit inverse. -/
def BPerm (k : ℕ) : Equiv.Perm ℕ where
  toFun := B k
  invFun := track k
  left_inv := track_B k
  right_inv := B_track k

theorem B_bijective (k : ℕ) : Function.Bijective (B k) := (BPerm k).bijective

theorem B_pos_iff (k i : ℕ) : 0 < B k i ↔ 0 < i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact (ih _).trans (P_pos_iff (k + 1) i)

theorem track_pos_iff (k m : ℕ) : 0 < track k m ↔ 0 < m := by
  rw [← B_pos_iff k (track k m), B_track]

theorem B_bijOn (k : ℕ) : Set.BijOn (B k) {i : ℕ | 0 < i} {m : ℕ | 0 < m} :=
  ⟨fun i hi => (B_pos_iff k i).2 hi, (B_bijective k).injective.injOn,
    fun m hm => ⟨track k m, (track_pos_iff k m).2 hm, B_track k m⟩⟩

theorem B_eq_a_of_le {k i : ℕ} (hi : i ≤ k) : B k i = a i := by
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ k hik ih => rw [B, P_of_le (Nat.le_succ_of_le hik), ih]

/-- Even position `k + 1` already has its final label at stage `k`. -/
theorem B_eq_a_of_le_succ {k i : ℕ} (hi : i ≤ k + 1) : B k i = a i := by
  rw [← B_eq_a_of_le hi, B, P_of_le hi]

theorem a_mapsTo : Set.MapsTo a {i : ℕ | 0 < i} {m : ℕ | 0 < m} :=
  fun i hi => (B_pos_iff i i).2 hi

/-- Compare both positions at a common stage where they have stabilized. -/
theorem a_injective : Function.Injective a := by
  intro i j hij
  apply (B_bijective (max i j)).injective
  rwa [B_eq_a_of_le (le_max_left i j), B_eq_a_of_le (le_max_right i j)]

theorem track_eq_iff_of_le {k i m : ℕ} (hi : i ≤ k) : track k m = i ↔ a i = m := by
  constructor
  · intro h
    rw [← B_eq_a_of_le hi, ← h, B_track]
  · intro h
    rw [← h, ← B_eq_a_of_le hi, track_B]

/-- A track in the stabilized prefix stays at the same position forever. -/
theorem track_stable {k l m : ℕ} (h : track k m ≤ k) (hkl : k ≤ l) :
    track l m = track k m :=
  (track_eq_iff_of_le (h.trans hkl)).2 ((track_eq_iff_of_le h).1 rfl)

theorem track_le_iff {k m : ℕ} : track k m ≤ k ↔ ∃ i ≤ k, a i = m := by
  constructor
  · intro h
    exact ⟨track k m, h, (track_eq_iff_of_le h).1 rfl⟩
  · rintro ⟨i, hi, h⟩
    rwa [(track_eq_iff_of_le hi).2 h]

theorem mem_range_a_iff (m : ℕ) : m ∈ Set.range a ↔ ∃ k, track k m ≤ k := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, track_le_iff.2 ⟨i, le_rfl, h⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, _, h⟩ := track_le_iff.1 hk
    exact ⟨i, h⟩

/-- The permutation conjecture is exactly the assertion that every positive
label eventually lies in the stabilized prefix. -/
theorem bijOn_iff_track : Set.BijOn a {i : ℕ | 0 < i} {m : ℕ | 0 < m} ↔
    ∀ m : ℕ, 0 < m → ∃ k, track k m ≤ k := by
  constructor
  · intro h m hm
    obtain ⟨i, _, hi⟩ := h.surjOn hm
    exact (mem_range_a_iff m).1 ⟨i, hi⟩
  · intro h
    refine ⟨a_mapsTo, a_injective.injOn, ?_⟩
    intro m hm
    obtain ⟨i, hi⟩ := (mem_range_a_iff m).2 (h m hm)
    refine ⟨i, (B_pos_iff i i).1 ?_, hi⟩
    change 0 < a i
    rwa [hi]

end OMA.S_oeis_a064537
