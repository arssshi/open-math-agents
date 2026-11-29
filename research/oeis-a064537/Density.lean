import OrbitLift
import Residues

/-! The image of OEIS A064537 contains a density-one set of positive integers.
This does not assert that its complement is empty. -/

namespace A064537Coverage

open OMA.S_oeis_a064537

def Appears (m : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ a i = m

/-- The full first hypothesis in proposed reduction lefttosolve2/open-math-agents#78239. -/
theorem finite_level_coverage (t : ℕ) : ∃ E : Finset ℕ,
    E ⊆ Finset.range (3 ^ t) ∧ E.card = 2 ^ t ∧
    (∀ u : ℕ, u % (3 ^ t) ∈ E ↔ ∀ j < t, (A064537Orbit.f^[j]) u % 3 ≠ 0) ∧
    ∀ k d : ℕ, 4 ≤ k → 0 < d → d ≤ k → (3*k+2*d) % (3^t) ∉ E →
      Appears (B (k-1) (k+d)) := by
  obtain ⟨E, hsub, hcard, hmem⟩ := A064537Residues.residue_classes t
  have hfun : A064537Residues.advance = A064537Orbit.f :=
    funext A064537Residues.advance_formula
  rw [hfun] at hmem
  refine ⟨E, hsub, hcard, hmem, ?_⟩
  intro k d hk hd hdk hout
  apply A064537Orbit.covered_of_stops k d hk hd hdk
  by_contra! h
  exact hout ((hmem _).2 (fun j _ => h j))

private theorem untouched (k m : ℕ) (hm : 3*k < m) : B k m = m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [B, show P (k+1) m = m by unfold P; split_ifs <;> omega]
    exact ih (by omega)

/-- For m ≥ 12 the first active swap has index ceil(m/3).
The scalar of the following left-block state is `seed m`. -/
def seed (m : ℕ) : ℕ := 2*m - ((m+2)/3) + 1

private theorem initial_state {m : ℕ} (hm : 12 ≤ m) :
    ∃ k d : ℕ, 4 ≤ k ∧ 0 < d ∧ d ≤ k ∧ 3*k+2*d = seed m ∧ B (k-1) (k+d) = m := by
  let s := (m+2)/3
  let d := m-2*s-1
  have hs : 4 ≤ s := by dsimp [s]; omega
  have h₁ : 3*(s-1) < m := by dsimp [s]; omega
  have h₂ : m ≤ 3*s := by dsimp [s]; omega
  refine ⟨s+1, d, by omega, by dsimp [d]; omega, by dsimp [d]; omega, ?_, ?_⟩
  · dsimp [d, s, seed]; omega
  · change B s (s+1+d) = m
    have hstep (x : ℕ) : B s x = B (s-1) (P s x) := by
      conv_lhs => rw [show s = (s-1)+1 by omega, B]
      rw [show s-1+1 = s by omega]
    rw [hstep, show P s (s+1+d) = m by unfold P; dsimp [d]; split_ifs <;> omega]
    exact untouched _ _ h₁

set_option maxRecDepth 4096 in
private theorem small_appears (m : ℕ) (hp : 0 < m) (hm : m < 12) : Appears m := by
  interval_cases m
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨21, by decide, by decide⟩
  · exact ⟨36, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩

noncomputable def missing (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun m => ¬ Appears m)

/-- A finite bound on all globally omitted labels, not merely on orbits simulated up to `t`. -/
theorem missing_bound (X t : ℕ) (hX : 2*X < 3^t) : (missing X).card ≤ 2^t := by
  classical
  obtain ⟨E, _, hcard, _, hcover⟩ := finite_level_coverage t
  rw [← hcard]
  apply Finset.card_le_card_of_injOn seed
  · intro m hm
    obtain ⟨⟨hp, hmx⟩, hn⟩ : (1 ≤ m ∧ m ≤ X) ∧ ¬ Appears m := by simpa [missing] using hm
    have hlarge : 12 ≤ m := by by_contra! hs; exact hn (small_appears m hp hs)
    obtain ⟨k, d, hk, hd, hdk, heq, hB⟩ := initial_state hlarge
    have hl : seed m < 3^t := by unfold seed; omega
    by_contra hnmem
    apply hn
    rw [← hB]
    apply hcover k d hk hd hdk
    simpa [heq, Nat.mod_eq_of_lt hl] using hnmem
  · intro m _ n _ he
    dsimp [seed] at he; omega

/-- The proportion of positive integers up to `X` missing from the entire sequence tends to zero. -/
theorem missing_density_zero : Filter.Tendsto
    (fun X : ℕ => ((missing X).card : ℝ) / X) Filter.atTop (nhds 0) := by
  let level (X : ℕ) := Nat.log 3 (2*X)
  have hlevel : Filter.Tendsto level Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro j
    filter_upwards [Filter.eventually_ge_atTop (3^j : ℕ)] with X hX
    have hpow : 0 < 3^j := by positivity
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (show 2*X ≠ 0 by omega)).2 (by omega)
  have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (2:ℝ)/3 < 1)).comp hlevel
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _
    (show Filter.Tendsto (fun X => 4 * ((2:ℝ)/3)^(level X)) Filter.atTop (nhds 0) by
      simpa using hgeo.const_mul 4)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with X hX
  let j := level X
  have hlo : 3^j ≤ 2*X := Nat.pow_log_le_self 3 (by omega)
  have hhi : 2*X < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : ((missing X).card : ℝ) ≤ 2^(j+1) := by exact_mod_cast missing_bound X (j+1) hhi
  have hlo' : (3:ℝ)^j ≤ 2*(X:ℝ) := by exact_mod_cast hlo
  have hpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change _ ≤ 4 * ((2:ℝ)/3)^j
  rw [div_pow]
  apply (div_le_iff₀ hpos).2
  calc ((missing X).card : ℝ) ≤ 2^(j+1) := hb
       _ ≤ 4 * ((2:ℝ)^j / 3^j) * X := by
         rw [pow_succ]; field_simp
         nlinarith [mul_le_mul_of_nonneg_left hlo' (show 0 ≤ (2:ℝ)^j by positivity)]

end A064537Coverage
