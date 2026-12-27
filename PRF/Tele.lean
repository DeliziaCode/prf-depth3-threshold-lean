module

public import PRF.Defs

/-!
# Telescoping, rounding and the third layer

* `PRF.tele`: a function of one integer sum `S` is a constant plus a `±`-weighted sum of the
  thresholds `[S ≥ v]` (the note's telescoping, used in layer 1 and layer 3 of Theorem 3.1).
* `PRF.roundTo_eq`: `⌊p v/Q + 1/2⌋ = ⌊(2pv + Q)/(2Q)⌋` as a natural-number quotient `Hr p Q v`.
* `PRF.Hr_cast_mod`: `Hr p Q T ≡ Hr p Q (T mod Q) (mod p)`, so the rounding of `T mod Q` is read
  from the integer `T` itself.
* `PRF.change_mem`: `Hr p Q` changes value between `θ - 1` and `θ ≤ RQ` only at the points
  `⌈(2m - 1)Q/(2p)⌉`, `1 ≤ m ≤ pR` (the set `Θs p Q R`, the note's set `Θ_l`).
* `PRF.layer3_tele`: for every function `F`, `F(Hr T)` is `F(Hr 0)` plus a `{-1,0,1}`-weighted sum
  of the thresholds `[T ≥ θ]`, `θ ∈ Θs p Q R`, for `0 ≤ T ≤ RQ`.
-/

@[expose] public section

namespace PRF

open Finset

lemma thr_cases (s θ : ℤ) : thr s θ = 0 ∨ thr s θ = 1 := by
  unfold thr; split_ifs <;> simp

lemma thr_shift (c s θ : ℤ) : thr (c + s) θ = thr s (θ - c) := by
  unfold thr; split_ifs <;> omega

lemma thr_sub_sub (a b c : ℤ) : thr (a - c) (b - c) = thr a b := by
  unfold thr; split_ifs <;> omega

lemma thr_one_of_cases {a : ℤ} (h : a = 0 ∨ a = 1) : thr a 1 = a := by
  unfold thr; rcases h with h | h <;> subst h <;> simp

/-- Telescoping: `f S = f 0 + ∑_{v < Z} (f(v+1) - f v) [S ≥ v+1]`, provided `f S = f Z` when
`S ≥ Z`. -/
lemma tele (f : ℕ → ℤ) (S Z : ℕ) (h : Z ≤ S → f S = f Z) :
    f S = f 0 + ∑ v ∈ range Z, (f (v + 1) - f v) * thr (S : ℤ) ((v + 1 : ℕ) : ℤ) := by
  have h1 : ∀ v ∈ range Z, (f (v + 1) - f v) * thr (S : ℤ) ((v + 1 : ℕ) : ℤ) =
      if v < S then f (v + 1) - f v else 0 := by
    intro v _
    by_cases hv : v < S
    · rw [if_pos hv, thr, if_pos (by push_cast; omega), mul_one]
    · rw [if_neg hv, thr, if_neg (by push_cast; omega), mul_zero]
  rw [sum_congr rfl h1, ← sum_filter]
  have h2 : (range Z).filter (fun v => v < S) = range (min Z S) := by
    ext v; simp [Nat.lt_min]
  rw [h2, sum_range_sub f]
  rcases le_total Z S with hZS | hZS
  · rw [min_eq_left hZS, ← h hZS]; ring
  · rw [min_eq_right hZS]; ring

/-- `⌊(2pT + Q)/(2Q)⌋`. -/
def Hr (p Q T : ℕ) : ℕ := (2 * p * T + Q) / (2 * Q)

lemma roundTo_eq (p Q v : ℕ) (hQ : 0 < Q) : roundTo p Q v = ((Hr p Q v : ℕ) : ZMod p) := by
  unfold roundTo Hr
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h : (p : ℚ) * v / Q + 1 / 2 = ((2 * p * v + Q : ℕ) : ℚ) / ((2 * Q : ℕ) : ℚ) := by
    push_cast; field_simp; try ring
  rw [h, Rat.floor_natCast_div_natCast]
  norm_cast

lemma Hr_cast_mod (p Q T : ℕ) (hQ : 0 < Q) :
    ((Hr p Q T : ℕ) : ZMod p) = ((Hr p Q (T % Q) : ℕ) : ZMod p) := by
  unfold Hr
  have e : 2 * p * T + Q = (2 * p * (T % Q) + Q) + (p * (T / Q)) * (2 * Q) := by
    conv_lhs => rw [← Nat.mod_add_div T Q]
    ring
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, add_zero]

lemma Hr_mono (p Q : ℕ) {a b : ℕ} (h : a ≤ b) : Hr p Q a ≤ Hr p Q b :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

/-- `⌈(2m - 1)Q/(2p)⌉`. -/
def cc (p Q m : ℕ) : ℕ := ((2 * m - 1) * Q + 2 * p - 1) / (2 * p)

/-- The set `{⌈(2m-1)Q/(2p)⌉ : 1 ≤ m ≤ pR}` (the note's `Θ_l`, which is the same set written as
`{ρQ + ⌈(τ' - 1/2)Q/p⌉ : 0 ≤ ρ < R, 1 ≤ τ' ≤ p}`). -/
def Θs (p Q R : ℕ) : Finset ℕ := (Icc 1 (p * R)).image (cc p Q)

lemma card_Θs_le (p Q R : ℕ) : (Θs p Q R).card ≤ p * R := by
  unfold Θs
  exact card_image_le.trans (by simp)

lemma Θs_bounds {p Q R θ : ℕ} (hp : 0 < p) (hQ : 0 < Q) (hθ : θ ∈ Θs p Q R) :
    1 ≤ θ ∧ θ ≤ R * Q := by
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hθ
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  unfold cc
  have e1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
  have e2 : (2 * m' + 1) * Q + 2 * (p' + 1) - 1 = (2 * m' + 1) * Q + (2 * p' + 1) := by omega
  rw [e1, e2]
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · have hm3 : (m' + 1) * Q ≤ (p' + 1) * R * Q := Nat.mul_le_mul_right Q hm2
    have : ((2 * m' + 1) * Q + (2 * p' + 1)) / (2 * (p' + 1)) < R * Q + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    omega

/-- `Hr` changes value between `θ - 1` and `θ` (with `1 ≤ θ ≤ RQ`) only at a point of `Θs`. -/
lemma change_mem {p Q R θ : ℕ} (hp : 0 < p) (hQ : 0 < Q) (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ R * Q)
    (hne : Hr p Q θ ≠ Hr p Q (θ - 1)) : θ ∈ Θs p Q R := by
  obtain ⟨u, rfl⟩ : ∃ u, θ = u + 1 := ⟨θ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hne
  have hmono : Hr p Q u ≤ Hr p Q (u + 1) := Hr_mono p Q (Nat.le_succ u)
  have hlt : Hr p Q u < Hr p Q (u + 1) := lt_of_le_of_ne hmono (Ne.symm hne)
  have h2Q : 0 < 2 * Q := by omega
  have e1 : Hr p Q (u + 1) * (2 * Q) ≤ 2 * p * (u + 1) + Q := Nat.div_mul_le_self _ _
  have e2 : 2 * p * u + Q < Hr p Q u * (2 * Q) + 2 * Q := Nat.lt_div_mul_add h2Q
  have e2' : Hr p Q u * (2 * Q) + 2 * Q ≤ Hr p Q (u + 1) * (2 * Q) := by
    have := Nat.mul_le_mul_right (2 * Q) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this; exact this
  have e3 : 2 * p * u + Q < Hr p Q (u + 1) * (2 * Q) := lt_of_lt_of_le e2 e2'
  generalize hm : Hr p Q (u + 1) = m at e1 e3
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at e3; omega
    · exact h
  have hm2 : m ≤ p * R := by
    by_contra hc
    push_neg at hc
    have h1 : (p * R + 1) * (2 * Q) ≤ m * (2 * Q) := Nat.mul_le_mul_right _ hc
    have h2 : 2 * p * (u + 1) ≤ 2 * p * (R * Q) := Nat.mul_le_mul_left _ hθ2
    nlinarith
  refine mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hm2⟩, ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  unfold cc
  have f1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
  have f2 : (2 * m' + 1) * Q + 2 * (p' + 1) - 1 = (2 * m' + 1) * Q + (2 * p' + 1) := by omega
  rw [f1, f2]
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

lemma Θs_sub_image {p Q R : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    Θs p Q R ⊆ (range (R * Q)).image (· + 1) := by
  intro θ hθ
  obtain ⟨h1, h2⟩ := Θs_bounds hp hQ hθ
  exact mem_image.mpr ⟨θ - 1, mem_range.mpr (by omega), by omega⟩

/-- The third layer: `F(Hr T) = F(Hr 0) + ∑_{θ ∈ Θs} (F(Hr θ) - F(Hr (θ-1))) [T ≥ θ]` for every
`T ≤ RQ`. -/
lemma layer3_tele (p Q R : ℕ) (hp : 0 < p) (hQ : 0 < Q) (F : ℕ → ℤ) (T : ℕ) (hT : T ≤ R * Q) :
    F (Hr p Q T) = F (Hr p Q 0) +
      ∑ θ ∈ Θs p Q R, (F (Hr p Q θ) - F (Hr p Q (θ - 1))) * thr (T : ℤ) (θ : ℤ) := by
  have h1 := tele (fun θ => F (Hr p Q θ)) T (R * Q) (fun h => by rw [le_antisymm hT h])
  beta_reduce at h1
  rw [h1]
  congr 1
  rw [sum_subset (Θs_sub_image hp hQ), sum_image (by intro a _ b _ h; simpa using h)]
  · refine sum_congr rfl (fun v _ => ?_)
    simp only [Nat.add_sub_cancel]
  · intro θ hθ hnot
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hθ
    have hv' : v < R * Q := mem_range.mp hv
    have : Hr p Q (v + 1) = Hr p Q (v + 1 - 1) := by
      by_contra hne
      exact hnot (change_mem hp hQ (by omega) (by omega) hne)
    rw [this, sub_self, zero_mul]

end PRF
