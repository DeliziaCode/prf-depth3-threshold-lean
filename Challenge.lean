module

public import Mathlib

/-!
# Advertised statements

Timothy Werby, "Pseudorandom functions in depth-3 majority circuits and a natural-proofs barrier
at threshold depth 3 from ring-LWE" (Hexagon note `2612.02968`, version 3).

* `thr s θ = [s ≥ θ]`; a threshold gate with integer weights `w` and threshold `θ` on inputs `y`
  outputs `thr (∑ w y) θ`.
* `R_Q = (ℤ/Q)[z]/(z^n + 1)`: an element is given by a polynomial representative `a`, an element
  `s_i` of `R = ℤ[z]/(z^n+1)` by an integer polynomial representative; `ringCoeff` takes the
  power-basis coefficient of `a ∏ s_i^{x_i}` (the remainder modulo the monic `z^n + 1`).
* `roundTo p Q v = ⌊p v/Q + 1/2⌋ mod p` for the representative `v ∈ {0,…,Q-1}`.
* `{0,1}^k` is `Fin k → Bool`, `x_i ∈ {0,1}` enters as `(x i).toNat`.
* Linnik's theorem is not in Mathlib; Lemma 3.3 takes it as the hypothesis `LinnikBound C₀ L`.
-/

@[expose] public section

namespace PRF

open Polynomial Finset

/-- The value `[s ≥ θ] ∈ {0, 1}` of a threshold gate with weighted input sum `s` and threshold
`θ`. -/
def thr (s θ : ℤ) : ℤ := if θ ≤ s then 1 else 0

/-- The rounding `⌊v⌉_p = ⌊p v / Q + 1/2⌋ mod p` of the residue modulo `Q` with representative
`v ∈ {0, …, Q-1}`. -/
def roundTo (p Q v : ℕ) : ZMod p :=
  ((⌊(p : ℚ) * v / Q + 1 / 2⌋ : ℤ) : ZMod p)

/-- `y_l(x)`: the `l`-th power-basis coefficient of `a ∏_i s_i^{x_i}` in
`R_Q = (ℤ/Q)[z]/(z^n + 1)`. -/
noncomputable def ringCoeff (n Q k : ℕ) (a : (ZMod Q)[X]) (s : Fin k → ℤ[X])
    (x : Fin k → Bool) (l : ℕ) : ZMod Q :=
  ((a * ∏ i, ((s i).map (Int.castRingHom (ZMod Q))) ^ (x i).toNat) %ₘ (X ^ n + 1)).coeff l

/-- `o_l(x) = ⌊y_l(x)⌉_p`, the `l`-th coefficient of `F(x) = ⌊a ∏_i s_i^{x_i}⌉_p ∈ R_p`. -/
noncomputable def prfOut (n Q p k : ℕ) (a : (ZMod Q)[X]) (s : Fin k → ℤ[X])
    (x : Fin k → Bool) (l : ℕ) : ZMod p :=
  roundTo p Q (ringCoeff n Q k a s x l).val

/-- The vector `a ∈ ℤ_q^n`, `q = 2^ℓ`, with `a_i = ∑_b x_{i,b} 2^b`. -/
noncomputable def ipVec (n ℓ : ℕ) (x : Fin n → Fin ℓ → Bool) (i : Fin n) : ZMod (2 ^ ℓ) :=
  ∑ b : Fin ℓ, ((x i b).toNat : ZMod (2 ^ ℓ)) * 2 ^ (b : ℕ)

/-- The rounded inner product `F_s(x) = ⌊⟨a, s⟩⌉_2` of Section 4. -/
noncomputable def wprf (n ℓ : ℕ) (s : Fin n → ZMod (2 ^ ℓ)) (x : Fin n → Fin ℓ → Bool) :
    ZMod 2 :=
  roundTo 2 (2 ^ ℓ) (∑ i, ipVec n ℓ x i * s i).val

/-- Linnik's theorem with constants `C₀, L`: for all `m ≥ 1` and `d` coprime to `m` there is a
prime `p ≡ d (mod m)` with `p < C₀ m^L` (so the least such prime is below `C₀ m^L`). -/
def LinnikBound (C₀ L : ℕ) : Prop :=
  ∀ m d : ℕ, 0 < m → Nat.Coprime d m → ∃ p, p.Prime ∧ p ≡ d [MOD m] ∧ p < C₀ * m ^ L

/-- **Theorem 3.1.** For `n` a power of `2`, distinct primes `q_1 < … < q_t` (`t ≥ 1`) with
`q_j ≡ 1 (mod 2n)`, `Q = q_1 ⋯ q_t`, integers `p ≥ 2`, `k ≥ 1`, and every key `(a, s_1, …, s_k)`,
`F(x) = ⌊a ∏_i s_i^{x_i}⌉_p` is computed by a layered depth-3 threshold circuit with (i) at most
`t n (k(q_t - 2) + 1)` layer-1 gates `[S(x) ≥ v]`, `S` with non-negative integer coefficients at
most `k(q_t - 2) + 1`; (ii) at most `n² p t (q_t - 1)²/2` layer-2 gates `[Λ_l ≥ θ']`, one linear
form `Λ_l` for each `l`, coefficients of absolute value `< Q (q_t - 1)²/4`, `|θ'| < Q t n (q_t - 1)²/2`;
(iii) `n p` layer-3 gates with weights in `{-1, 1}` (weight `0` = no wire) computing
`[o_l(x) = τ]`, `0 ≤ l < n`, `τ ∈ ℤ_p`. -/
theorem depth3_circuit (n t p k : ℕ) (hn : ∃ m, n = 2 ^ m) (ht : 0 < t) (q : Fin t → ℕ)
    (hq : StrictMono q) (hprime : ∀ j, (q j).Prime) (hmod : ∀ j, q j % (2 * n) = 1)
    (hp : 2 ≤ p) (hk : 1 ≤ k) (a : (ZMod (∏ j, q j))[X]) (s : Fin k → ℤ[X]) :
    let Q := ∏ j, q j
    let qt := q ⟨t - 1, by omega⟩
    ∃ (G1 G2 : Type) (_ : Fintype G1) (_ : Fintype G2)
      (w1 : G1 → Fin k → ℤ) (v1 : G1 → ℤ) (Λ : Fin n → G1 → ℤ) (lab : G2 → Fin n)
      (θ2 : G2 → ℤ) (w3 : Fin n → ZMod p → G2 → ℤ) (θ3 : Fin n → ZMod p → ℤ),
      Fintype.card G1 ≤ t * n * (k * (qt - 2) + 1) ∧
      (∀ g i, 0 ≤ w1 g i ∧ w1 g i ≤ k * ((qt : ℤ) - 2) + 1) ∧
      2 * Fintype.card G2 ≤ n ^ 2 * p * t * (qt - 1) ^ 2 ∧
      (∀ l g, 4 * |Λ l g| < (Q : ℤ) * ((qt : ℤ) - 1) ^ 2) ∧
      (∀ g, 2 * |θ2 g| < (Q : ℤ) * t * n * ((qt : ℤ) - 1) ^ 2) ∧
      (∀ l τ g, w3 l τ g = -1 ∨ w3 l τ g = 0 ∨ w3 l τ g = 1) ∧
      ∀ (x : Fin k → Bool) (l : Fin n) (τ : ZMod p),
        thr (∑ g, w3 l τ g *
            thr (∑ h, Λ (lab g) h * thr (∑ i, w1 h i * ((x i).toNat : ℤ)) (v1 h)) (θ2 g))
          (θ3 l τ) =
        if prfOut n Q p k a s x l = τ then 1 else 0 := by
  sorry

/-- **Section 4, the display before Theorem 4.1, and Theorem 4.1(b).** For `ℓ ≥ 2`, `q = 2^ℓ`,
every key `s ∈ ℤ_q^n` and input `x ∈ {0,1}^{nℓ}`: `F_s(x) = [q/4 ≤ v < 3q/4]` with
`v = ⟨a, s⟩ mod q`; the bottom weights `c_{i,b} = 2^b s_i mod q` are `< 2^ℓ`; and
`F_s(x) = [∑_{r<N} ([S ≥ rq + q/4] - [S ≥ rq + 3q/4]) ≥ 1]`, `N = nℓ`, `S = ∑ c_{i,b} x_{i,b}`. -/
theorem wprf_window_depth2 (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin n → ZMod (2 ^ ℓ)) :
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
  sorry

/-- **Lemma 3.3**, from Linnik's theorem (constants `C₀, L`) as a named hypothesis: for all
`n, t ≥ 1`, at least `t` primes `q ≡ 1 (mod 2n)` with `q > 2nt` lie below `C₀ (16 n² t)^L`, so the
`t` least such primes are all below `C₀ (16 n² t)^L`. -/
theorem primes_below (C₀ L : ℕ) (hLin : LinnikBound C₀ L) (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    t ≤ ((range (C₀ * (16 * n ^ 2 * t) ^ L)).filter
      (fun q => q.Prime ∧ q % (2 * n) = 1 ∧ 2 * n * t < q)).card := by
  sorry

end PRF
