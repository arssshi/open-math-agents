import OMAStatements.S_oeis_a064537

/-!
# A064537: lifting a stopped arithmetic orbit to a preimage

At stage `k - 1` consider the label in position `k + d`, with `0 ≤ d ≤ k`.
For `d ≥ 3`, two swaps preserve both the label and the integer `3*k + 2*d`,
while reducing `d` by three. For `d = 1, 2`, three swaps preserve the label
and replace that integer by its image under `f`. When `d = 0`, position `k`
already supplies a preimage. Thus a finite stopping witness for the arithmetic
orbit supplies a positive preimage for the label.
-/

namespace A064537Orbit

open OMA.S_oeis_a064537

def f (u : ℕ) : ℕ := if u % 3 = 1 then 5 * (u / 3) else 5 * (u / 3) + 3

private def label (k d : ℕ) : ℕ := B (k - 1) (k + d)

private theorem B_step {k : ℕ} (hk : 0 < k) (p : ℕ) :
    B k p = B (k - 1) (P k p) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem label_zero {k : ℕ} (hk : 0 < k) : a k = label k 0 := by
  unfold a label
  rw [Nat.add_zero, B_step hk]
  congr 1
  unfold P
  split_ifs <;> omega

/-- The first swap carries the label to position `2*k + d`. -/
private theorem label_at_upper {k d : ℕ} (hd : 0 < d) (hdk : d ≤ k) :
    B k (2 * k + d) = label k d := by
  unfold label
  rw [B_step (by omega : 0 < k)]
  congr 1
  unfold P
  split_ifs <;> omega

private theorem label_after_two {k d : ℕ} (hd : 3 ≤ d) (hdk : d ≤ k) :
    label (k + 2) (d - 3) = label k d := by
  have back : P (k + 1) ((k + 2) + (d - 3)) = 2 * k + d := by
    unfold P
    split_ifs <;> omega
  change B (k + 1) ((k + 2) + (d - 3)) = label k d
  rw [B, back, label_at_upper (by omega) hdk]

private theorem label_after_three {k d : ℕ} (hk : 4 ≤ k) (hd : 0 < d) (h₂ : d ≤ 2) :
    label (k + 3) (k + d - 4) = label k d := by
  have third : P (k + 2) ((k + 3) + (k + d - 4)) = 3 * k + d + 1 := by
    unfold P
    split_ifs <;> omega
  have second : P (k + 1) (3 * k + d + 1) = 2 * k + d := by
    unfold P
    split_ifs <;> omega
  change B (k + 2) ((k + 3) + (k + d - 4)) = label k d
  rw [B, third, B, second, label_at_upper hd (by omega)]

private theorem f_boundary {k d : ℕ} (hk : 4 ≤ k) (hd : 0 < d) (h₂ : d ≤ 2) :
    f (3 * k + 2 * d) = 3 * (k + 3) + 2 * (k + d - 4) := by
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  all_goals unfold f; split_ifs <;> omega

private theorem covered_aux (j k d : ℕ) (hk : 4 ≤ k) (hdk : d ≤ k)
    (hstop : (f^[j]) (3 * k + 2 * d) % 3 = 0) :
    ∃ i : ℕ, 0 < i ∧ a i = label k d := by
  by_cases h₀ : d = 0
  · subst d
    exact ⟨k, by omega, label_zero (by omega)⟩
  by_cases h₃ : 3 ≤ d
  · rw [← label_after_two h₃ hdk]
    apply covered_aux j (k + 2) (d - 3) (by omega) (by omega)
    rwa [show 3 * (k + 2) + 2 * (d - 3) = 3 * k + 2 * d by omega]
  · have hd : 0 < d := by omega
    have h₂ : d ≤ 2 := by omega
    cases j with
    | zero =>
      change (3 * k + 2 * d) % 3 = 0 at hstop
      omega
    | succ j =>
      rw [← label_after_three hk hd h₂]
      apply covered_aux j (k + 3) (k + d - 4) (by omega) (by omega)
      rw [← f_boundary hk hd h₂]
      exact hstop
termination_by (j, d)
decreasing_by all_goals first | apply Prod.Lex.right; omega | apply Prod.Lex.left; omega

/-- If the arithmetic orbit hits a multiple of three, the starting label occurs
at a positive index of A064537. -/
theorem covered_of_stops : ∀ k d : ℕ, 4 ≤ k → 0 < d → d ≤ k →
    (∃ j : ℕ, (f^[j]) (3 * k + 2 * d) % 3 = 0) →
    ∃ i : ℕ, 0 < i ∧ a i = B (k - 1) (k + d) := by
  rintro k d hk _ hdk ⟨j, hstop⟩
  exact covered_aux j k d hk hdk hstop

end A064537Orbit
