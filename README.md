# prf-depth3-threshold-lean

A Lean 4 + Mathlib formalization of the circuit constructions in a note on pseudorandom functions in
depth-3 threshold circuits: the ring-LWE pseudorandom function of Banerjee, Peikert and Rosen, with any
fixed key, is computed by an explicit depth-3 threshold circuit of the stated size and weights.

**Formalized statements.**

* `PRF.depth3_circuit` (Theorem 3.1 of the note): let `n` be a power of 2, `q_1 < … < q_t` (`t ≥ 1`)
  distinct primes with `q_j ≡ 1 (mod 2n)`, `Q = q_1 ⋯ q_t`, and `p ≥ 2`, `k ≥ 1` integers. For every key
  `(a, s_1, …, s_k)` (`a` in `R_Q = (ℤ/Q)[z]/(z^n+1)`, each `s_i` in `ℤ[z]/(z^n+1)`), the function
  `F(x) = ⌊a ∏_i s_i^{x_i}⌉_p` on `{0,1}^k` is computed by a layered depth-3 threshold circuit with
  at most `t n (k(q_t-2)+1)` first-layer gates (non-negative integer weights at most `k(q_t-2)+1`),
  at most `n² p t (q_t-1)²/2` second-layer gates (weights of absolute value `< Q(q_t-1)²/4`, thresholds
  of absolute value `< Q t n (q_t-1)²/2`) and `n p` output gates with weights in `{-1, 0, 1}`, the output
  gate `(l, τ)` computing `[o_l(x) = τ]` for the `l`-th coefficient `o_l(x)` of `F(x)`.
* `PRF.wprf_window_depth2` (the display before Theorem 4.1, and Theorem 4.1(b)): for `ℓ ≥ 2`,
  `q = 2^ℓ` and every key `s ∈ ℤ_q^n`, the rounded inner product `F_s(x) = ⌊⟨a, s⟩⌉_2` (with
  `a_i = Σ_b x_{i,b} 2^b`) equals `[q/4 ≤ ⟨a, s⟩ mod q < 3q/4]`, and is computed by the depth-2
  circuit `[Σ_{r<N} ([S ≥ rq + q/4] − [S ≥ rq + 3q/4]) ≥ 1]` with `N = nℓ` and
  `S = Σ_{i,b} (2^b s_i mod q) x_{i,b}`.
* `PRF.primes_below` (Lemma 3.3), **assuming** `PRF.LinnikBound C₀ L`: for all `n, t ≥ 1` there are at
  least `t` primes `q < C₀ (16 n² t)^L` with `q ≡ 1 (mod 2n)` and `q > 2nt`.

**Outside theorem (named hypothesis).** `PRF.LinnikBound C₀ L` says: for every `m ≥ 1` and every `d`
coprime to `m` there is a prime `p ≡ d (mod m)` with `p < C₀ m^L`. This is Linnik's theorem
(Yu. V. Linnik, Mat. Sbornik 1944), in the form of Theorem 2.2 of A. De, P. P. Kurur, C. Saha and
R. Saptharishi, *Fast integer multiplication using modular arithmetic* (STOC 2008). Mathlib does not
have it, so it enters only as a hypothesis of `PRF.primes_below`; by Linnik's theorem it holds for some
constants `C₀, L`. `PRF.depth3_circuit` and `PRF.wprf_window_depth2` assume no outside theorem.
Bertrand's postulate is Mathlib's `Nat.exists_prime_lt_and_le_two_mul`.

**Source.** Theorem 3.1, Lemma 3.3, the display before Theorem 4.1 and Theorem 4.1(b) of T. Werby,
*Pseudorandom functions in depth-3 majority circuits and a natural-proofs barrier at threshold depth 3
from ring-LWE*, Hexagon 2612.02968 (version 3). The formalization follows the note's proofs.

**Not formalized:** every cryptographic statement of the note (Corollary 3.2(ii), Theorem 4.1(a),
Corollary 4.2, Lemma 6.1, Corollary 6.3 and the corollaries after it). These apply the reductions of
Banerjee–Peikert–Rosen and need polynomial-time distinguishers and negligible functions, which Mathlib
does not provide; the ring-LWE assumption therefore appears in no Lean statement. Also not formalized:
Lemma 2.1 (the weight-removal theorem of Goldmann–Håstad–Razborov and Goldmann–Karpinski) and the
majority-circuit forms built on it (Corollary 3.2(i), Theorem 4.1(c)); Remark 3.4; the paragraph
"Majority circuits in T_3"; Section 5.

**Differences from the note's wording.** A threshold gate is `[Σ w_i y_i ≥ θ]` with integer weights,
and the circuit is written out layer by layer inside the statement of `PRF.depth3_circuit`. Output-layer
weights lie in `{-1, 0, 1}`, `0` meaning no wire (the note: weights `±1` on the wires present). Bounds
with `/2` and `/4` are stated multiplied out. Lemma 3.3 is stated as "at least `t` such primes below the
bound", which is equivalent to the note's "the `t` least such primes are below the bound"; `C₀` and `L`
are natural numbers. Theorem 4.1(b) omits the hypotheses `n ≥ 1` and `ℓ ≤ poly(n)`, which the circuit
identity does not use. Details in the `fidelity` field of `formalization.yaml`.

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | the seven definitions and the three statements, each statement with proof `sorry` (the Palomar convention) |
| `Solution.lean` | the same three statements, proved from `PRF/` |
| `PRF/Defs.lean` | the definitions (as in `Challenge.lean`) |
| `PRF/Slots.lean` | roots of `z^n + 1` modulo each `q_j`, the inverse Vandermonde slot transform, discrete logarithms, the first layer |
| `PRF/Tele.lean`, `PRF/Main.lean` | telescoping, the Chinese remainder combination (second layer), the rounding thresholds (third layer), Theorem 3.1 |
| `PRF/WPRF.lean` | the window identity for `⌊·⌉_2` and the depth-2 circuit |
| `PRF/Primes.lean` | Lemma 3.3 from `LinnikBound` and Bertrand's postulate |
| `comparator.json`, `formalization.yaml` | metadata for the Palomar registry |

`PRF/Main.lean` and `PRF/WPRF.lean` each end with an `example` instance meeting every hypothesis of
Theorem 3.1 (`n = 2`, `t = 1`, `q_1 = 5`, `p = 2`, `k = 1`) and of Theorem 4.1(b) (`n = ℓ = 2`,
`s = (1, 3)`), so neither statement is vacuous.

## Build

Lean `v4.36.0` and Mathlib `v4.36.0` (see `lean-toolchain` and `lake-manifest.json`).

```
lake exe cache get   # optional: fetch the Mathlib build cache
lake build
```

`lake build` builds `PRF`, `Challenge` and `Solution`; `Challenge` reports the three expected `sorry`
warnings.

## Checks (December 2026)

* `lake build` exits 0.
* `#print axioms` for each of the three theorems lists only `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide` occurs in `PRF/` or `Solution.lean`.
* The Challenge and Solution statements and definitions print identically under `pp.all`.

## Review status and AI use

The Lean statements and proofs were written by an AI agent (Claude Opus 5.5, through Claude Code) from the
note's proofs. The note itself was produced with AI assistance, as disclosed there. The statements in
`Challenge.lean` were compared line by line with the note by a fresh instance of the same AI model that did not
write them; no independent human review of the Lean code has been done. See the `automation` and `review`
fields of `formalization.yaml`.

## License

Apache-2.0, see `LICENSE`.
