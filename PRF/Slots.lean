module

public import PRF.Tele

/-!
# Slots modulo one prime (proof of Theorem 3.1, paragraphs "Slots" and "Layer 1")

For a prime `q ≡ 1 (mod 2n)`:
* `PRF.exists_roots`: `z^n + 1` has `n` distinct roots in `𝔽_q` (odd powers of an element of order
  `2n`).
* `PRF.coeff_modXn_interp`: the coefficients of `w mod (z^n + 1)` are a fixed linear combination
  (the inverse Vandermonde matrix) of the values of `w` at those roots.
* `PRF.slot_coeff`: so `y_l(x) mod q` is that linear combination of the slot values
  `â_σ ∏_i ŝ_{i,σ}^{x_i}`.
* `PRF.slot_dlog`: a slot value is `φ_σ(S_σ(x))` for the integer sum `S_σ(x) = ∑_i L_{i,σ} x_i` of
  discrete logarithms (`L = Z` for a zero slot), with `φ_σ(v) = â_σ g^v` for `v < Z` and `0` after.
* `PRF.prime_data`: the integer data of layers 1 and 2 for one prime, with every bound used.
-/

@[expose] public section

namespace PRF

open Polynomial Finset Matrix

section Roots

variable {q : ℕ} [hq : Fact q.Prime]

lemma exists_roots (n : ℕ) (hn : 0 < n) (hmod : q % (2 * n) = 1) :
    ∃ ζ : Fin n → ZMod q, Function.Injective ζ ∧ ∀ σ, ζ σ ^ n = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hdvd : 2 * n ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := 2 * n) q
    rwa [hmod] at this
  have hq1 : q - 1 ≠ 0 := by have := hq.out.two_le; omega
  obtain ⟨e, he⟩ := hdvd
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    exact hq1 he
  have hω : orderOf (g ^ e) = 2 * n := by
    rw [orderOf_pow_of_dvd he0 ⟨2 * n, by rw [hord, he]; ring⟩, hord, he,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)]
  set ω := g ^ e with hωdef
  have hωn : ((ω ^ n : (ZMod q)ˣ) : ZMod q) = -1 := by
    have h1 : ((ω ^ n : (ZMod q)ˣ) : ZMod q) * ((ω ^ n : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← Units.val_mul, ← pow_add, ← two_mul, ← hω, pow_orderOf_eq_one, Units.val_one]
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exfalso
      have h' : ω ^ n = 1 := Units.ext (by rw [h, Units.val_one])
      exact pow_ne_one_of_lt_orderOf (by omega) (by rw [hω]; omega) h'
    · exact h
  refine ⟨fun σ => ((ω ^ (2 * (σ : ℕ) + 1) : (ZMod q)ˣ) : ZMod q), ?_, ?_⟩
  · intro σ τ h
    have h' : ω ^ (2 * (σ : ℕ) + 1) = ω ^ (2 * (τ : ℕ) + 1) := Units.ext h
    rw [pow_eq_pow_iff_modEq, hω] at h'
    unfold Nat.ModEq at h'
    have hσ := σ.isLt
    have hτ := τ.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext (by omega)
  · intro σ
    simp only
    rw [← Units.val_pow_eq_pow_val, ← pow_mul,
      show (2 * (σ : ℕ) + 1) * n = n * (2 * (σ : ℕ) + 1) by ring, pow_mul,
      Units.val_pow_eq_pow_val, hωn]
    exact Odd.neg_one_pow ⟨σ, by ring⟩

end Roots

/-- Coefficients from values at `n` distinct points (inverse Vandermonde matrix). -/
lemma interp {F : Type*} [Field F] (n : ℕ) (ζ : Fin n → F) (hζ : Function.Injective ζ)
    (r : F[X]) (hr : r.natDegree < n) (l : Fin n) :
    r.coeff l = ∑ σ, (Matrix.vandermonde ζ)⁻¹ l σ * r.eval (ζ σ) := by
  have hdet : IsUnit (Matrix.vandermonde ζ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hζ)
  let c : Fin n → F := fun j => r.coeff j
  have hval : (fun σ => r.eval (ζ σ)) = Matrix.vandermonde ζ *ᵥ c := by
    funext σ
    rw [eval_eq_sum_range' hr, Matrix.mulVec_apply_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Matrix.vandermonde_apply, mul_comm]
  have hc : c = (Matrix.vandermonde ζ)⁻¹ *ᵥ (Matrix.vandermonde ζ *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hl := congrFun hc l
  rw [← hval, Matrix.mulVec_apply_eq_sum] at hl
  exact hl

lemma eval_modByMonic_root {R : Type*} [CommRing R] (u D : R[X]) (z : R) (hz : D.eval z = 0) :
    (u %ₘ D).eval z = u.eval z := by
  conv_rhs => rw [← modByMonic_add_div u D]
  rw [eval_add, eval_mul, hz, zero_mul, add_zero]

lemma monic_Xn_add_one {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (X ^ n + 1 : R[X]).Monic := by
  simpa using monic_X_pow_add_C (R := R) (a := 1) hn.ne'

lemma natDegree_Xn_add_one {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (X ^ n + 1 : R[X]).natDegree = n := by
  simpa using natDegree_X_pow_add_C (R := R) (n := n) (r := 1)

lemma coeff_modXn_interp {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (ζ : Fin n → F)
    (hζ : Function.Injective ζ) (hroot : ∀ σ, ζ σ ^ n = -1) (w : F[X]) (l : Fin n) :
    (w %ₘ (X ^ n + 1)).coeff l = ∑ σ, (Matrix.vandermonde ζ)⁻¹ l σ * w.eval (ζ σ) := by
  have hD : (X ^ n + 1 : F[X]).Monic := monic_Xn_add_one hn
  have hD1 : (X ^ n + 1 : F[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_Xn_add_one, natDegree_one] at this
    omega
  have hdeg : (w %ₘ (X ^ n + 1)).natDegree < n := by
    have := natDegree_modByMonic_lt w hD hD1
    rwa [natDegree_Xn_add_one] at this
  rw [interp n ζ hζ _ hdeg l]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [eval_modByMonic_root w _ (ζ σ) (by simp [hroot σ])]

/-- `y_l(x) mod q_j` is the inverse-Vandermonde combination of the slot values. -/
lemma slot_coeff {Q qj n k : ℕ} [Fact qj.Prime] [NeZero Q] (hdvd : qj ∣ Q) (hn : 0 < n)
    (ζ : Fin n → ZMod qj) (hζ : Function.Injective ζ) (hroot : ∀ σ, ζ σ ^ n = -1)
    (a : (ZMod Q)[X]) (s : Fin k → ℤ[X]) (x : Fin k → Bool) (l : Fin n) :
    (((ringCoeff n Q k a s x l).val : ℕ) : ZMod qj) =
      ∑ σ, (Matrix.vandermonde ζ)⁻¹ l σ *
        ((a.map (ZMod.castHom hdvd (ZMod qj))).eval (ζ σ) *
          ∏ i, ((s i).map (Int.castRingHom (ZMod qj))).eval (ζ σ) ^ (x i).toNat) := by
  haveI : Nontrivial (ZMod Q) := by
    rcases Nat.lt_or_ge Q 2 with h | h
    · exfalso
      have h1 := (Fact.out : qj.Prime).two_le
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hdvd
      omega
    · exact ZMod.nontrivial_iff.mpr (by omega)
  have hD : (X ^ n + 1 : (ZMod Q)[X]).Monic := monic_Xn_add_one hn
  have hmapD : (X ^ n + 1 : (ZMod Q)[X]).map (ZMod.castHom hdvd (ZMod qj)) = X ^ n + 1 := by
    simp
  have h1 : (((ringCoeff n Q k a s x l).val : ℕ) : ZMod qj) =
      ZMod.castHom hdvd (ZMod qj) (ringCoeff n Q k a s x l) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hcomp : (ZMod.castHom hdvd (ZMod qj)).comp (Int.castRingHom (ZMod Q)) =
      Int.castRingHom (ZMod qj) := RingHom.ext_int _ _
  rw [h1]
  unfold ringCoeff
  rw [← coeff_map, map_modByMonic _ hD, hmapD, coeff_modXn_interp hn ζ hζ hroot]
  refine sum_congr rfl (fun σ _ => ?_)
  congr 1
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, eval_mul, eval_prod,
    eval_pow, Polynomial.map_map, hcomp]

/-- A slot value as a function of one integer sum of discrete logarithms. -/
lemma slot_dlog {qj k : ℕ} [Fact qj.Prime] (g : ZMod qj) (dl : ZMod qj → ℕ)
    (hdl : ∀ b, b ≠ 0 → dl b ≤ qj - 2 ∧ g ^ dl b = b)
    (A : ZMod qj) (sh : Fin k → ZMod qj) (L : Fin k → ℕ)
    (hL : ∀ i, L i = if sh i = 0 then k * (qj - 2) + 1 else dl (sh i)) (x : Fin k → Bool) :
    A * ∏ i, sh i ^ (x i).toNat =
      if (∑ i, L i * (x i).toNat) < k * (qj - 2) + 1 then
        A * g ^ (∑ i, L i * (x i).toNat) else 0 := by
  by_cases h : ∃ i, x i = true ∧ sh i = 0
  · obtain ⟨i, hx, hs⟩ := h
    have hge : k * (qj - 2) + 1 ≤ ∑ i, L i * (x i).toNat := by
      have : L i * (x i).toNat = k * (qj - 2) + 1 := by rw [hL i, if_pos hs, hx]; simp
      rw [← this]
      exact single_le_sum (f := fun i => L i * (x i).toNat) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    rw [if_neg (by omega)]
    have : ∏ i, sh i ^ (x i).toNat = 0 := prod_eq_zero (mem_univ i) (by rw [hx, hs]; simp)
    rw [this, mul_zero]
  · push_neg at h
    have hpow : ∀ i, sh i ^ (x i).toNat = g ^ (L i * (x i).toNat) := by
      intro i
      cases hxi : x i
      · simp
      · have hs : sh i ≠ 0 := h i hxi
        rw [hL i, if_neg hs, Bool.toNat_true, pow_one, mul_one]
        exact ((hdl _ hs).2).symm
    have hle : ∀ i ∈ univ, L i * (x i).toNat ≤ qj - 2 := by
      intro i _
      cases hxi : x i
      · simp
      · have hs : sh i ≠ 0 := h i hxi
        rw [hL i, if_neg hs, Bool.toNat_true, mul_one]
        exact (hdl _ hs).1
    have hsum := sum_le_card_nsmul univ (fun i => L i * (x i).toNat) (qj - 2) hle
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [if_pos (by omega), prod_congr rfl (fun i _ => hpow i), prod_pow_eq_pow_sum]

/-- The integer data of layers 1 and 2 for one prime `q_j`: discrete-log weights `L`, the
slot functions `fI σ v = φ_σ(v)` read in `{0, …, q_j - 1}`, and the inverse Vandermonde entries
read in the centered range. -/
lemma prime_data {Q qj n k : ℕ} [NeZero Q] (hprime : qj.Prime) (hdvd : qj ∣ Q) (hn : 0 < n)
    (hmod : qj % (2 * n) = 1) (a : (ZMod Q)[X]) (s : Fin k → ℤ[X]) :
    ∃ (L : Fin n → Fin k → ℕ) (fI : Fin n → ℕ → ℤ) (cen : Fin n → Fin n → ℤ),
      (∀ σ i, L σ i ≤ k * (qj - 2) + 1) ∧
      (∀ σ v, 0 ≤ fI σ v ∧ fI σ v ≤ (qj : ℤ) - 1) ∧
      (∀ l σ, 2 * |cen l σ| ≤ (qj : ℤ) - 1) ∧
      (∀ (x : Fin k → Bool) σ,
        fI σ 0 + ∑ v ∈ range (k * (qj - 2) + 1),
            (fI σ (v + 1) - fI σ v) * thr (∑ i, (L σ i : ℤ) * (x i).toNat) ((v + 1 : ℕ) : ℤ)
          = fI σ (∑ i, L σ i * (x i).toNat)) ∧
      ∀ (x : Fin k → Bool) (l : Fin n),
        (((∑ σ, cen l σ * fI σ (∑ i, L σ i * (x i).toNat) : ℤ)) : ZMod qj) =
          (((ringCoeff n Q k a s x l).val : ℕ) : ZMod qj) := by
  haveI := Fact.mk hprime
  haveI : NeZero qj := ⟨hprime.ne_zero⟩
  have h2 := hprime.two_le
  have hodd : qj % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd qj (dvd_mul_right 2 n), hmod]
  obtain ⟨ζ, hζ, hroot⟩ := exists_roots n hn hmod
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod qj)ˣ)
  have hord : orderOf g = qj - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hdl : ∀ b : ZMod qj, ∃ d : ℕ, b ≠ 0 → d ≤ qj - 2 ∧ (g : ZMod qj) ^ d = b := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, fun h => absurd hb h⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 b hb))
      have hpos : (0 : ℤ) < ((qj - 1 : ℕ) : ℤ) := by omega
      have hM0 : 0 ≤ m % ((qj - 1 : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
      have hM1 : m % ((qj - 1 : ℕ) : ℤ) < ((qj - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hpos
      have hgM : g ^ (m % ((qj - 1 : ℕ) : ℤ)).toNat = Units.mk0 b hb := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hM0, ← hord, zpow_mod_orderOf, hm]
      refine ⟨(m % ((qj - 1 : ℕ) : ℤ)).toNat, fun _ => ⟨by omega, ?_⟩⟩
      have := congrArg Units.val hgM
      rw [Units.val_pow_eq_pow_val, Units.val_mk0] at this
      exact this
  choose dl hdl' using hdl
  -- slot values of `a` and of the `s_i`
  let ah : Fin n → ZMod qj := fun σ => (a.map (ZMod.castHom hdvd (ZMod qj))).eval (ζ σ)
  let sh : Fin n → Fin k → ZMod qj := fun σ i =>
    ((s i).map (Int.castRingHom (ZMod qj))).eval (ζ σ)
  let L : Fin n → Fin k → ℕ := fun σ i =>
    if sh σ i = 0 then k * (qj - 2) + 1 else dl (sh σ i)
  let φv : Fin n → ℕ → ZMod qj := fun σ v =>
    if v < k * (qj - 2) + 1 then ah σ * (g : ZMod qj) ^ v else 0
  let fI : Fin n → ℕ → ℤ := fun σ v => ((φv σ v).val : ℤ)
  let cen : Fin n → Fin n → ℤ := fun l σ => ((Matrix.vandermonde ζ)⁻¹ l σ).valMinAbs
  have htele : ∀ (x : Fin k → Bool) σ,
      fI σ 0 + ∑ v ∈ range (k * (qj - 2) + 1),
          (fI σ (v + 1) - fI σ v) * thr (∑ i, (L σ i : ℤ) * (x i).toNat) ((v + 1 : ℕ) : ℤ)
        = fI σ (∑ i, L σ i * (x i).toNat) := by
    intro x σ
    have hS : (((∑ i, L σ i * (x i).toNat : ℕ)) : ℤ) = ∑ i, (L σ i : ℤ) * (x i).toNat := by
      simp only [Nat.cast_sum, Nat.cast_mul]
    have ht := tele (fI σ) (∑ i, L σ i * (x i).toNat) (k * (qj - 2) + 1) (by
      intro hZ
      have h1 : ¬ (∑ i, L σ i * (x i).toNat) < k * (qj - 2) + 1 := by omega
      have e1 : φv σ (∑ i, L σ i * (x i).toNat) = 0 := if_neg h1
      have e2 : φv σ (k * (qj - 2) + 1) = 0 := if_neg (lt_irrefl _)
      simp only [fI, e1, e2])
    rw [ht, hS]
  refine ⟨L, fI, cen, ?_, ?_, ?_, htele, ?_⟩
  · intro σ i
    have hk : 0 < k := Fin.pos i
    simp only [L]
    split_ifs with h
    · exact le_rfl
    · have := (hdl' _ h).1
      have : qj - 2 ≤ k * (qj - 2) := Nat.le_mul_of_pos_left _ hk
      omega
  · intro σ v
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have := ZMod.val_lt (φv σ v)
    simp only [fI]
    omega
  · intro l σ
    simp only [cen]
    have := ZMod.natAbs_valMinAbs_le ((Matrix.vandermonde ζ)⁻¹ l σ)
    rw [Int.abs_eq_natAbs]
    omega
  · intro x l
    rw [slot_coeff hdvd hn ζ hζ hroot a s x l, Int.cast_sum]
    refine sum_congr rfl (fun σ _ => ?_)
    simp only [cen, fI, φv]
    rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    exact (slot_dlog (g : ZMod qj) dl hdl' (ah σ) (sh σ) (L σ) (fun i => rfl) x).symm

end PRF
