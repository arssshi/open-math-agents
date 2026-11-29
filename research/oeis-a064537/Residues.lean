import Mathlib

/-! The two continuing branches of the accelerated block-swap map determine one
residue class modulo `3^t` for every length-`t` binary word. -/

namespace A064537Residues

private def bit (u : ℕ) : ℕ := if u % 3 = 1 then 0 else 1

def advance (u : ℕ) : ℕ := 5 * (u / 3) + 3 * bit u

theorem advance_formula (u : ℕ) : advance u =
    if u % 3 = 1 then 5 * (u / 3) else 5 * (u / 3) + 3 := by
  by_cases h : u % 3 = 1 <;> simp [advance, bit, h]

def live : ℕ → ℕ → Prop
  | 0, _ => True
  | t + 1, u => u % 3 ≠ 0 ∧ live t (advance u)

private def code : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, u => 2 * code t (advance u) + bit u

private theorem code_lt (t u : ℕ) : code t u < 2 ^ t := by
  induction t generalizing u with
  | zero => simp [code]
  | succ t ih =>
    have h := ih (advance u)
    simp only [code, pow_succ, bit]; split <;> omega

private theorem bit_le (u : ℕ) : bit u ≤ 1 := by unfold bit; split <;> decide

private theorem five_coprime (t : ℕ) : (3 ^ t).Coprime 5 :=
  Nat.Coprime.pow_left t (by decide : Nat.Coprime 3 5)

private theorem congr_pair {t u v : ℕ} (h : u ≡ v [MOD 3 ^ (t + 1)]) :
    u % 3 = v % 3 ∧ advance u ≡ advance v [MOD 3 ^ t] := by
  rw [pow_succ'] at h
  have hr : u % 3 = v % 3 := h.of_dvd ⟨3 ^ t, rfl⟩
  have hh : u % 3 + 3 * (u / 3) ≡ v % 3 + 3 * (v / 3) [MOD 3 * 3 ^ t] := by
    simpa only [Nat.mod_add_div] using h
  rw [← hr] at hh
  have hq := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' _ hh)
  have hb : bit u = bit v := by simp only [bit, hr]
  exact ⟨hr, by simpa only [advance, hb] using (hq.mul_left 5).add_right (3 * bit v)⟩

private theorem state_congr {u v : ℕ} (t : ℕ) (h : u ≡ v [MOD 3 ^ t]) :
    (live t u ↔ live t v) ∧ code t u = code t v := by
  induction t generalizing u v with
  | zero => exact ⟨Iff.rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hr, ha⟩ := congr_pair h
    obtain ⟨hl, hc⟩ := ih ha
    simp only [live, code, bit, hr, hl, hc, iff_self, true_and]

private theorem decode {t u v : ℕ} (hu : live t u) (hv : live t v)
    (h : code t u = code t v) : u ≡ v [MOD 3 ^ t] := by
  induction t generalizing u v with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ t ih =>
    obtain ⟨hu0, hut⟩ := hu
    obtain ⟨hv0, hvt⟩ := hv
    simp only [code] at h
    have bu := bit_le u
    have bv := bit_le v
    have hb : bit u = bit v := by omega
    have hr : u % 3 = v % 3 := by unfold bit at hb; split_ifs at hb <;> omega
    have ha := ih hut hvt (by omega)
    simp only [advance, hb] at ha
    have hq := Nat.ModEq.cancel_left_of_coprime (five_coprime t) (Nat.ModEq.add_right_cancel' _ ha)
    rw [pow_succ']
    calc u = u % 3 + 3 * (u / 3) := (Nat.mod_add_div ..).symm
         _ ≡ v % 3 + 3 * (v / 3) [MOD 3 * 3 ^ t] := by rw [hr]; exact (hq.mul_left' 3).add_left _
         _ = v := Nat.mod_add_div ..

private theorem affine_onto (t b y : ℕ) (hy : y < 3 ^ t) :
    ∃ x < 3 ^ t, (5 * x + b) % (3 ^ t) = y := by
  let g : Fin (3 ^ t) → Fin (3 ^ t) := fun x =>
    ⟨(5 * x.val + b) % (3 ^ t), Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hh : 5 * i.val + b ≡ 5 * j.val + b [MOD 3 ^ t] := congrArg Fin.val hij
    have hq := Nat.ModEq.cancel_left_of_coprime (five_coprime t) (Nat.ModEq.add_right_cancel' b hh)
    exact Fin.ext (hq.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨x, h⟩ := (Finite.surjective_of_injective hinj) ⟨y, hy⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val h⟩

private theorem encode (t z : ℕ) (hz : z < 2 ^ t) :
    ∃ u < 3 ^ t, live t u ∧ code t u = z := by
  induction t generalizing z with
  | zero => refine ⟨0, by decide, trivial, ?_⟩; simp_all [code]
  | succ t ih =>
    rw [pow_succ] at hz
    obtain ⟨y, hy, hly, hcy⟩ := ih (z / 2) (by omega)
    obtain ⟨x, hx, he⟩ := affine_onto t (3 * (z % 2)) y hy
    let u := 3 * x + 1 + z % 2
    have hr : u % 3 = 1 + z % 2 := by dsimp [u]; omega
    have hb : bit u = z % 2 := by unfold bit; rw [hr]; split <;> omega
    have hd : u / 3 = x := by dsimp [u]; omega
    have ha : advance u ≡ y [MOD 3 ^ t] := by
      simpa only [Nat.ModEq, advance, hd, hb, Nat.mod_eq_of_lt hy] using he
    obtain ⟨hl, hc⟩ := state_congr t ha
    refine ⟨u, ?_, ⟨by omega, hl.mpr hly⟩, ?_⟩
    · dsimp [u]; rw [pow_succ]; omega
    · simp only [code, hc, hcy, hb]; omega

theorem live_iff (t u : ℕ) : live t u ↔ ∀ j < t, (advance^[j]) u % 3 ≠ 0 := by
  induction t generalizing u with
  | zero => simp [live]
  | succ t ih =>
    rw [live, ih]
    constructor
    · rintro ⟨h0, h⟩ (_ | j) hj
      · simpa using h0
      · simpa [Function.iterate_succ_apply] using h j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      simpa [Function.iterate_succ_apply] using h (j+1) (by omega)

theorem residue_classes (t : ℕ) : ∃ E : Finset ℕ,
    E ⊆ Finset.range (3 ^ t) ∧ E.card = 2 ^ t ∧
    ∀ u : ℕ, u % (3 ^ t) ∈ E ↔ ∀ j < t, (advance^[j]) u % 3 ≠ 0 := by
  classical
  let E := (Finset.range (3 ^ t)).filter (live t)
  have memE (u : ℕ) : u ∈ E ↔ u < 3 ^ t ∧ live t u := by simp [E]
  have hinj : Set.InjOn (code t) E := by
    intro u hu v hv he
    obtain ⟨hul, hus⟩ := (memE u).mp hu
    obtain ⟨hvl, hvs⟩ := (memE v).mp hv
    exact (decode hus hvs he).eq_of_lt_of_lt hul hvl
  have himage : E.image (code t) = Finset.range (2 ^ t) := by
    ext z; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨u, _, rfl⟩; exact code_lt t u
    · intro hz
      obtain ⟨u, hu, hl, hc⟩ := encode t z hz
      exact ⟨u, (memE u).mpr ⟨hu, hl⟩, hc⟩
  refine ⟨E, Finset.filter_subset .., ?_, fun u => ?_⟩
  · simpa only [Finset.card_image_of_injOn hinj, Finset.card_range] using congrArg Finset.card himage
  · rw [memE, (state_congr t (Nat.mod_modEq u (3 ^ t))).1, live_iff]
    simp [Nat.mod_lt _ (show 0 < 3 ^ t by positivity)]

private theorem code_eq_of_same_residues (t u v : ℕ)
    (h : ∀ j, (advance^[j]) u % 3 = (advance^[j]) v % 3) : code t u = code t v := by
  induction t generalizing u v with
  | zero => rfl
  | succ t ih =>
    have hr : u % 3 = v % 3 := h 0
    have hc := ih (advance u) (advance v) (fun j => h (j+1))
    simp only [code, hc, bit, hr]

/-- Two nonstopping scalars with identical infinite branch sequences must be equal. -/
theorem infinite_code_injective {u v : ℕ}
    (hu : ∀ j, (advance^[j]) u % 3 ≠ 0) (hv : ∀ j, (advance^[j]) v % 3 ≠ 0)
    (h : ∀ j, (advance^[j]) u % 3 = (advance^[j]) v % 3) : u = v := by
  have grows (t : ℕ) : t < 3^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  let t := max u v
  have hh := decode ((live_iff t u).2 (fun j _ => hu j))
    ((live_iff t v).2 (fun j _ => hv j)) (code_eq_of_same_residues t u v h)
  exact hh.eq_of_lt_of_lt (lt_of_le_of_lt (le_max_left ..) (grows t))
    (lt_of_le_of_lt (le_max_right ..) (grows t))

private theorem iter_lower (u : ℕ) (hu : 4 ≤ u) (n : ℕ) : u + n ≤ (advance^[n]) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', advance_formula]
    split <;> omega

/-- An infinite surviving trajectory cannot even have eventually periodic branch choices. -/
theorem nonperiodic_of_never_stops {u : ℕ} (hu : 4 ≤ u)
    (hs : ∀ j, (advance^[j]) u % 3 ≠ 0) (N p : ℕ) (hp : 0 < p) :
    ¬ ∀ j ≥ N, (advance^[j+p]) u % 3 = (advance^[j]) u % 3 := by
  intro h
  let x := (advance^[N]) u
  let y := (advance^[p]) x
  have shift (i : ℕ) : (advance^[i]) x = (advance^[i+N]) u :=
    (Function.iterate_add_apply advance i N u).symm
  have shift' (i : ℕ) : (advance^[i]) y = (advance^[i+p+N]) u := by
    rw [← shift, Function.iterate_add_apply]
  have hxy : y = x := by
    apply infinite_code_injective
    · intro i; rw [shift']; exact hs _
    · intro i; rw [shift]; exact hs _
    · intro i; rw [shift', shift, show i+p+N = i+N+p by omega]; exact h _ (by omega)
  have hx : 4 ≤ x := le_trans (by omega) (iter_lower u hu N)
  have hbig : x + p ≤ y := iter_lower x hx p
  omega

end A064537Residues
