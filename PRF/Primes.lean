module

public import PRF.Defs

/-!
# Lemma 3.3 (primes), from Linnik's theorem as a named hypothesis

Linnik's theorem is not in Mathlib; `PRF.LinnikBound C₀ L` states it with constants `C₀, L`
(the note cites it in the form of DKSS08, Thm. 2.2).  Bertrand's postulate is Mathlib's
`Nat.exists_prime_lt_and_le_two_mul`.  The conclusion says that at least `t` primes
`q ≡ 1 (mod 2n)` with `q > 2nt` lie below `C₀ (16 n^2 t)^L`, that is, the `t` least such primes
are all below that bound.
-/

@[expose] public section

namespace PRF

open Finset

/-- **Lemma 3.3.** -/
theorem lem_primes (C₀ L : ℕ) (hLin : LinnikBound C₀ L) (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    t ≤ ((range (C₀ * (16 * n ^ 2 * t) ^ L)).filter
      (fun q => q.Prime ∧ q % (2 * n) = 1 ∧ 2 * n * t < q)).card := by
  have hnt : 2 * n ≤ 4 * n * t := by nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X + 2 * n = 4 * n * t + 1 := ⟨4 * n * t + 1 - 2 * n, by omega⟩
  have hX0 : X ≠ 0 := by nlinarith
  obtain ⟨r, hr, hXr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul X hX0
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n * r := ⟨_, rfl⟩
  have hr0 : 0 < r := hr.pos
  have hm0 : 0 < m := by rw [hm]; positivity
  have hrm : r ≤ m := by rw [hm]; nlinarith
  have hmlt : m < 16 * n ^ 2 * t := by
    have h1 : n * r ≤ n * (2 * X) := Nat.mul_le_mul_left _ hr2
    have h2 : n * X + n * (2 * n) = n * (4 * n * t + 1) := by rw [← mul_add, hX]
    rw [hm]
    nlinarith
  -- the residues `d_i = 1 + 2n(t+i)`, `0 ≤ i < t`
  have hd_lt : ∀ i, i < t → 1 + 2 * n * (t + i) < r := by
    intro i hi
    have := Nat.mul_le_mul_left (2 * n) (show t + i + 1 ≤ 2 * t by omega)
    nlinarith
  have hcop : ∀ i, i < t → Nat.Coprime (1 + 2 * n * (t + i)) m := by
    intro i hi
    rw [hm]
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_add_mul_left_left 1 (2 * n) (t + i)).mpr (Nat.coprime_one_left _)
    · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (hd_lt i hi)))
  have hp : ∀ i, i < t → ∃ p, p.Prime ∧ p ≡ 1 + 2 * n * (t + i) [MOD m] ∧ p < C₀ * m ^ L :=
    fun i hi => hLin m _ hm0 (hcop i hi)
  choose! P hP using hp
  have hPmod : ∀ i, i < t → P i % m = 1 + 2 * n * (t + i) := by
    intro i hi
    rw [(hP i hi).2.1, Nat.mod_eq_of_lt (lt_of_lt_of_le (hd_lt i hi) hrm)]
  have h2nm : 2 * n ∣ m := ⟨r, hm⟩
  calc t = (range t).card := (card_range t).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn P
      · intro i hi
        have hi' : i < t := mem_range.mp (mem_coe.mp hi)
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, (hP i hi').1, ?_, ?_⟩)
        · exact lt_of_lt_of_le (hP i hi').2.2
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmlt.le L))
        · rw [← Nat.mod_mod_of_dvd (P i) h2nm, hPmod i hi', Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        · have h1 := Nat.mod_le (P i) m
          rw [hPmod i hi'] at h1
          have h2 : 2 * n * t ≤ 2 * n * (t + i) := Nat.mul_le_mul_left _ (by omega)
          omega
      · intro i hi j hj hij
        have hi' : i < t := mem_range.mp (mem_coe.mp hi)
        have hj' : j < t := mem_range.mp (mem_coe.mp hj)
        have h := hPmod i hi'
        rw [hij, hPmod j hj'] at h
        have h' : 2 * n * (t + j) = 2 * n * (t + i) := by omega
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) h'
        omega

end PRF
