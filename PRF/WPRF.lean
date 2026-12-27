module

public import PRF.Tele

/-!
# Theorem 4.1(b) and the window form of `F_s`

`q = 2^ℓ`, `ℓ ≥ 2`, `N = nℓ`, `c_{i,b} = 2^b s_i mod q`, `S(x) = ∑ c_{i,b} x_{i,b}`:
* `F_s(x) = ⌊⟨a, s⟩⌉_2 = [q/4 ≤ v < 3q/4]`, `v = ⟨a, s⟩ mod q` (the display before Theorem 4.1);
* `F_s(x) = [∑_{r<N} ([S ≥ rq + q/4] - [S ≥ rq + 3q/4]) ≥ 1]` (Theorem 4.1(b)), with bottom
  weights `c_{i,b} < 2^ℓ`.
-/

@[expose] public section

namespace PRF

open Finset

lemma window_single (X S : ℕ) (hX : 0 < X) (r : ℕ) :
    (r * X + X / 4 ≤ S ∧ S < r * X + 3 * X / 4) ↔
      (r = S / X ∧ X / 4 ≤ S % X ∧ S % X < 3 * X / 4) := by
  have hdm := Nat.div_add_mod S X
  have hml := Nat.mod_lt S hX
  constructor
  · rintro ⟨h1, h2⟩
    have hr : S / X = r := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]; omega
    subst hr
    rw [mul_comm] at h1 h2
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩
    rw [mul_comm]
    omega

lemma thr_window (S a b : ℕ) (hab : a ≤ b) :
    thr (S : ℤ) (a : ℤ) - thr (S : ℤ) (b : ℤ) = if a ≤ S ∧ S < b then 1 else 0 := by
  unfold thr; split_ifs <;> omega

/-- The display before Theorem 4.1 and **Theorem 4.1(b)**. -/
theorem thm_wprf (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin n → ZMod (2 ^ ℓ)) :
    (∀ x, wprf n ℓ s x =
      if 2 ^ ℓ / 4 ≤ (∑ i, ipVec n ℓ x i * s i).val ∧
          (∑ i, ipVec n ℓ x i * s i).val < 3 * 2 ^ ℓ / 4 then 1 else 0) ∧
    (∀ i (b : Fin ℓ), (2 ^ (b : ℕ) * s i).val < 2 ^ ℓ) ∧
    ∀ x, thr (∑ r ∈ range (n * ℓ),
        (thr (∑ i, ∑ b : Fin ℓ, ((2 ^ (b : ℕ) * s i).val : ℤ) * (x i b).toNat)
            ((r * 2 ^ ℓ + 2 ^ ℓ / 4 : ℕ) : ℤ) -
          thr (∑ i, ∑ b : Fin ℓ, ((2 ^ (b : ℕ) * s i).val : ℤ) * (x i b).toNat)
            ((r * 2 ^ ℓ + 3 * 2 ^ ℓ / 4 : ℕ) : ℤ))) 1 =
      if wprf n ℓ s x = 1 then 1 else 0 := by
  haveI : NeZero (2 ^ ℓ) := ⟨by positivity⟩
  have hq0 : 0 < 2 ^ ℓ := by positivity
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ ℓ = 4 * M := ⟨2 ^ (ℓ - 2), by
    conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega]
    rw [pow_add]; ring⟩
  have h14 : 2 ^ ℓ / 4 = M := by omega
  have h34 : 3 * 2 ^ ℓ / 4 = 3 * M := by omega
  -- the window form of the rounding
  have hwin : ∀ v, v < 2 ^ ℓ → roundTo 2 (2 ^ ℓ) v = if M ≤ v ∧ v < 3 * M then 1 else 0 := by
    intro v hv
    rw [roundTo_eq 2 _ v hq0]
    unfold Hr
    rw [hM] at hv ⊢
    by_cases ha : v < M
    · rw [Nat.div_eq_of_lt (by omega), if_neg (by omega)]; decide
    · by_cases hb : v < 3 * M
      · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), if_pos ⟨by omega, hb⟩]; decide
      · rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega), if_neg (by omega)]; decide
  have hwprf : ∀ x, wprf n ℓ s x = if M ≤ (∑ i, ipVec n ℓ x i * s i).val ∧
      (∑ i, ipVec n ℓ x i * s i).val < 3 * M then 1 else 0 :=
    fun x => hwin _ (ZMod.val_lt _)
  refine ⟨fun x => by rw [h14, h34]; exact hwprf x, fun i b => ZMod.val_lt _, fun x => ?_⟩
  -- the integer sum `S(x)`
  obtain ⟨SN, hSN⟩ : ∃ SN : ℕ,
      SN = ∑ i, ∑ b : Fin ℓ, (2 ^ (b : ℕ) * s i).val * (x i b).toNat := ⟨_, rfl⟩
  have hScast : (∑ i, ∑ b : Fin ℓ, ((2 ^ (b : ℕ) * s i).val : ℤ) * (x i b).toNat) =
      (SN : ℤ) := by
    rw [hSN]; simp only [Nat.cast_sum, Nat.cast_mul]
  have hv : (∑ i, ipVec n ℓ x i * s i).val = SN % 2 ^ ℓ := by
    rw [← ZMod.val_natCast]
    congr 1
    rw [hSN]
    simp only [ipVec, sum_mul]
    push_cast [ZMod.natCast_zmod_val]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun b _ => by ring))
  have hterm : ∀ i (b : Fin ℓ), (2 ^ (b : ℕ) * s i).val * (x i b).toNat ≤ 2 ^ ℓ - 1 := by
    intro i b
    have := ZMod.val_lt (2 ^ (b : ℕ) * s i)
    rcases Bool.eq_false_or_eq_true (x i b) with h | h <;> simp [h] <;> omega
  have hSNle : SN ≤ n * ℓ * (2 ^ ℓ - 1) := by
    rw [hSN]
    calc ∑ i, ∑ b : Fin ℓ, (2 ^ (b : ℕ) * s i).val * (x i b).toNat
        ≤ ∑ _i : Fin n, ∑ _b : Fin ℓ, (2 ^ ℓ - 1) :=
          sum_le_sum (fun i _ => sum_le_sum (fun b _ => hterm i b))
      _ = n * ℓ * (2 ^ ℓ - 1) := by
          rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul, smul_eq_mul]; ring
  have hBC : M ≤ SN % 2 ^ ℓ → SN % 2 ^ ℓ < 3 * M → SN / 2 ^ ℓ ∈ range (n * ℓ) := by
    intro hB _
    have hSN1 : 1 ≤ SN := by have := Nat.mod_le SN (2 ^ ℓ); omega
    rw [mem_range]
    rcases Nat.eq_zero_or_pos (n * ℓ) with h0 | h0
    · rw [h0, zero_mul] at hSNle; omega
    · rw [Nat.div_lt_iff_lt_mul hq0]
      have h1 : n * ℓ * (2 ^ ℓ - 1) + n * ℓ = n * ℓ * 2 ^ ℓ := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  have hdiff : ∀ r, thr (SN : ℤ) ((r * 2 ^ ℓ + 2 ^ ℓ / 4 : ℕ) : ℤ) -
      thr (SN : ℤ) ((r * 2 ^ ℓ + 3 * 2 ^ ℓ / 4 : ℕ) : ℤ) =
      if r * 2 ^ ℓ + 2 ^ ℓ / 4 ≤ SN ∧ SN < r * 2 ^ ℓ + 3 * 2 ^ ℓ / 4 then 1 else 0 :=
    fun r => thr_window _ _ _ (by omega)
  have hw := hwprf x
  rw [hv] at hw
  rw [hScast]
  simp only [hdiff]
  simp only [window_single (2 ^ ℓ) SN hq0]
  simp only [ite_and, sum_ite_eq, sum_ite_eq']
  simp only [h14, h34]
  by_cases hB : M ≤ SN % 2 ^ ℓ <;> by_cases hC : SN % 2 ^ ℓ < 3 * M <;>
    simp [hB, hC, hBC, hw, thr]

/-- An instance meeting every hypothesis of Theorem 4.1(b): `n = 2`, `ℓ = 2`, `s = (1, 3)`. -/
example := thm_wprf 2 2 le_rfl ![1, 3]

end PRF
