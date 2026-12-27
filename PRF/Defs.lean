module

public import Mathlib

/-!
# Definitions used in the statements

These definitions are repeated verbatim in `Challenge.lean` (the comparator checks that the two
copies agree).

* `PRF.thr s θ`: the value `[s ≥ θ] ∈ {0, 1}` of a threshold gate whose weighted sum is `s`.
* `PRF.roundTo p Q v`: the rounding `⌊v⌉_p = ⌊p v / Q + 1/2⌋ mod p` of the residue modulo `Q`
  whose representative in `{0, …, Q-1}` is `v` (the note, Section 2).
* `PRF.ringCoeff n Q k a s x l`: the `l`-th power-basis coefficient `y_l(x)` of
  `y(x) = a ∏_i s_i^{x_i}` in `R_Q = (ℤ/Q)[z]/(z^n + 1)`; an element of `R_Q` is given by any
  polynomial representative, an element `s_i` of `R = ℤ[z]/(z^n + 1)` by any integer polynomial
  representative, and the coefficients are those of the remainder modulo the monic `z^n + 1`.
* `PRF.prfOut n Q p k a s x l`: the output coefficient `o_l(x) = ⌊y_l(x)⌉_p ∈ ℤ_p`.
* `PRF.ipVec n ℓ x`: the vector `a ∈ ℤ_q^n`, `q = 2^ℓ`, read from the input bits
  `x_{i,b}`: `a_i = ∑_b x_{i,b} 2^b` (Section 4).
* `PRF.wprf n ℓ s x`: the rounded inner product `F_s(x) = ⌊⟨a, s⟩⌉_2` (Section 4).
* `PRF.LinnikBound C₀ L`: Linnik's theorem with constants `C₀, L`, in the form the note cites
  (DKSS08, Thm. 2.2): for coprime `d, m` there is a prime `≡ d (mod m)` below `C₀ m^L`.  It is not
  in Mathlib; Lemma 3.3 is proved from it as a named hypothesis.
-/

@[expose] public section

namespace PRF

open Polynomial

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

end PRF
