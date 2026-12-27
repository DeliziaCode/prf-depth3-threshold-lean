module

public import PRF.Slots

/-!
# Theorem 3.1: the depth-3 threshold circuit for `F(x) = ⌊a ∏_i s_i^{x_i}⌉_p`

Assembly of the note's proof: layer 1 from `PRF.prime_data` (one block per prime `q_j`), layer 2
from the Chinese-remainder combination `T_l = T̄/2 + ∑_j E_j Y_{j,l}` with centered `u_j`, and
layer 3 from `PRF.layer3_tele`.  The bounds are those of the note: `T̄ = Q t n (q_t - 1)^2/2`,
written `2 Q t n h^2` with `q_t - 1 = 2h`.
-/

@[expose] public section

namespace PRF

open Polynomial Finset

lemma cube_lt {qj qt : ℕ} (hqj : 3 ≤ qj) (hle : qj ≤ qt) :
    ((qj : ℤ) - 1) ^ 3 < qj * ((qt : ℤ) - 1) ^ 2 := by
  have h1 : (0 : ℤ) < ((qj : ℤ) - 1) ^ 2 := pow_pos (by omega) 2
  have hA : ((qj : ℤ) - 1) ^ 3 < qj * ((qj : ℤ) - 1) ^ 2 := by nlinarith
  have hqq : (qj : ℤ) ≤ qt := by exact_mod_cast hle
  have hB : ((qj : ℤ) - 1) ^ 2 ≤ ((qt : ℤ) - 1) ^ 2 := by
    have h0 : (0 : ℤ) ≤ (qj : ℤ) - 1 := by omega
    nlinarith
  have hq0 : (0 : ℤ) ≤ qj := by positivity
  nlinarith

/-- One term `E_j Y_{j,l}` of the Chinese-remainder sum: `4|P u ∑ cen cv| < P q_j n (q_t - 1)^2`. -/
lemma EY_bound {P qj qt n : ℕ} {u : ℤ} {cen cv : Fin n → ℤ} (hqj : 3 ≤ qj) (hle : qj ≤ qt)
    (hP : 0 < P) (hn : 0 < n) (hu : 2 * |u| ≤ (qj : ℤ) - 1)
    (hcen : ∀ σ, 2 * |cen σ| ≤ (qj : ℤ) - 1) (hcv : ∀ σ, 0 ≤ cv σ ∧ cv σ ≤ (qj : ℤ) - 1) :
    4 * |(P : ℤ) * u * ∑ σ, cen σ * cv σ| < (P : ℤ) * qj * n * ((qt : ℤ) - 1) ^ 2 := by
  have hq1 : (0 : ℤ) ≤ (qj : ℤ) - 1 := by omega
  have h1 : 2 * |∑ σ, cen σ * cv σ| ≤ n * ((qj : ℤ) - 1) ^ 2 := by
    calc 2 * |∑ σ, cen σ * cv σ| ≤ 2 * ∑ σ, |cen σ * cv σ| := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ σ, (2 * |cen σ|) * |cv σ| := by
          rw [mul_sum]; refine sum_congr rfl (fun σ _ => ?_); rw [abs_mul]; ring
      _ ≤ ∑ _σ : Fin n, ((qj : ℤ) - 1) * ((qj : ℤ) - 1) := by
          refine sum_le_sum (fun σ _ => ?_)
          rw [abs_of_nonneg (hcv σ).1]
          exact mul_le_mul (hcen σ) (hcv σ).2 (hcv σ).1 hq1
      _ = n * ((qj : ℤ) - 1) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h2 : 4 * |(P : ℤ) * u * ∑ σ, cen σ * cv σ| =
      (P : ℤ) * (2 * |u|) * (2 * |∑ σ, cen σ * cv σ|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hP'.le]; ring
  rw [h2]
  have h3 : (P : ℤ) * (2 * |u|) * (2 * |∑ σ, cen σ * cv σ|) ≤
      (P : ℤ) * ((qj : ℤ) - 1) * (n * ((qj : ℤ) - 1) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu hP'.le) h1 (by positivity) (mul_nonneg hP'.le hq1)
  have h5 := mul_lt_mul_of_pos_left (cube_lt hqj hle) (mul_pos hP' hn')
  nlinarith [h3, h5]

/-- One layer-2 weight: `4|P u c Δ| < P q_j (q_t - 1)^2`. -/
lemma Λ_bound {P qj qt : ℕ} {u c Δ : ℤ} (hqj : 3 ≤ qj) (hle : qj ≤ qt) (hP : 0 < P)
    (hu : 2 * |u| ≤ (qj : ℤ) - 1) (hc : 2 * |c| ≤ (qj : ℤ) - 1) (hΔ : |Δ| ≤ (qj : ℤ) - 1) :
    4 * |(P : ℤ) * u * c * Δ| < (P : ℤ) * qj * ((qt : ℤ) - 1) ^ 2 := by
  have hq1 : (0 : ℤ) ≤ (qj : ℤ) - 1 := by omega
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have h2 : 4 * |(P : ℤ) * u * c * Δ| = (P : ℤ) * (2 * |u|) * (2 * |c|) * |Δ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hP'.le]; ring
  rw [h2]
  have h3 : (P : ℤ) * (2 * |u|) * (2 * |c|) * |Δ| ≤
      (P : ℤ) * ((qj : ℤ) - 1) * ((qj : ℤ) - 1) * ((qj : ℤ) - 1) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu hP'.le) hc (by positivity)
      (mul_nonneg hP'.le hq1)) hΔ (abs_nonneg _) (mul_nonneg (mul_nonneg hP'.le hq1) hq1)
  have h5 := mul_lt_mul_of_pos_left (cube_lt hqj hle) hP'
  nlinarith [h3, h5]

/-- **Theorem 3.1.** -/
theorem thm_depth3 (n t p k : ℕ) (hn : ∃ m, n = 2 ^ m) (ht : 0 < t) (q : Fin t → ℕ)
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
  intro Q qt
  -- basic facts
  have hn0 : 0 < n := by obtain ⟨m, rfl⟩ := hn; positivity
  have hp0 : 0 < p := by omega
  have hdvd : ∀ j, q j ∣ Q := fun j => dvd_prod_of_mem q (mem_univ j)
  have hQ0 : 0 < Q := prod_pos (fun j _ => (hprime j).pos)
  haveI : NeZero Q := ⟨hQ0.ne'⟩
  have hodd : ∀ j, q j % 2 = 1 := fun j => by
    rw [← Nat.mod_mod_of_dvd (q j) (dvd_mul_right 2 n), hmod j]
  have hq3 : ∀ j, 3 ≤ q j := fun j => by
    have := (hprime j).two_le; have := hodd j; omega
  have hqle : ∀ j, q j ≤ qt := fun j => hq.monotone (by
    rw [Fin.le_iff_val_le_val]; have := j.isLt; simp only; omega)
  have hqt3 : 3 ≤ qt := hq3 _
  have hoddt : qt % 2 = 1 := hodd _
  obtain ⟨hh, hhq⟩ : ∃ hh : ℕ, qt - 1 = 2 * hh := ⟨(qt - 1) / 2, by omega⟩
  have hqt1 : (qt : ℤ) - 1 = 2 * hh := by omega
  -- the data of each prime
  choose L fI cen hL hfI hcen htele hcoef using
    fun j => prime_data (Q := Q) (hprime j) (hdvd j) hn0 (hmod j) a s
  -- Chinese remaindering
  have hPex : ∀ j, ∃ P : ℕ, P * q j = Q ∧ Nat.Coprime (q j) P ∧ ∀ i, i ≠ j → q i ∣ P := by
    intro j
    refine ⟨∏ i ∈ univ.erase j, q i, prod_erase_mul _ _ (mem_univ j), ?_, ?_⟩
    · apply Nat.Coprime.prod_right
      intro i hi
      exact (Nat.coprime_primes (hprime j) (hprime i)).mpr
        (fun h => (ne_of_mem_erase hi) (hq.injective h).symm)
    · intro i hij
      exact dvd_prod_of_mem q (mem_erase.mpr ⟨hij, mem_univ i⟩)
  choose P hPQ hPcop hPdvd using hPex
  have hPpos : ∀ j, 0 < P j := fun j => Nat.pos_of_ne_zero (by
    intro h0; have := hPQ j; rw [h0, zero_mul] at this; omega)
  have hPQ' : ∀ j, (P j : ℤ) * q j = Q := fun j => by exact_mod_cast hPQ j
  have huex : ∀ j, ∃ u : ℤ, 2 * |u| ≤ (q j : ℤ) - 1 ∧ (((P j : ℤ) * u : ℤ) : ZMod (q j)) = 1 := by
    intro j
    haveI := Fact.mk (hprime j)
    haveI : NeZero (q j) := ⟨(hprime j).ne_zero⟩
    have hne : ((P j : ℕ) : ZMod (q j)) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact (hprime j).one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hPcop j) h)
    refine ⟨(((P j : ℕ) : ZMod (q j))⁻¹).valMinAbs, ?_, ?_⟩
    · have := ZMod.natAbs_valMinAbs_le (((P j : ℕ) : ZMod (q j))⁻¹)
      have := hodd j
      rw [Int.abs_eq_natAbs]; omega
    · rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast, mul_inv_cancel₀ hne]
  choose u hu hPu using huex
  obtain ⟨E, hE⟩ : ∃ E : Fin t → ℤ, ∀ j, E j = (P j : ℤ) * u j := ⟨_, fun _ => rfl⟩
  have hE1 : ∀ j, ((E j : ℤ) : ZMod (q j)) = 1 := fun j => by rw [hE j]; exact hPu j
  have hE0 : ∀ i j, i ≠ j → ((E i : ℤ) : ZMod (q j)) = 0 := by
    intro i j hij
    rw [hE i, Int.cast_mul, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff (P i) (q j)).mpr (hPdvd i j (Ne.symm hij)), zero_mul]
  -- the constants
  obtain ⟨Thalf, hThalf⟩ : ∃ T : ℤ, T = (Q : ℤ) * t * n * hh ^ 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 2 * t * n * hh ^ 2 := ⟨_, rfl⟩
  have hRQ : ((R * Q : ℕ) : ℤ) = 2 * Thalf := by rw [hThalf, hR]; push_cast; ring
  have hThalf0 : ∀ j, ((Thalf : ℤ) : ZMod (q j)) = 0 := by
    intro j
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hThalf]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (Int.natCast_dvd_natCast.mpr (hdvd j)) _) _) _
  -- the sums of layer 2
  have hterm : ∀ j (cv : Fin n → ℤ), (∀ σ, 0 ≤ cv σ ∧ cv σ ≤ (q j : ℤ) - 1) → ∀ l,
      |E j * ∑ σ, cen j l σ * cv σ| < (Q : ℤ) * n * hh ^ 2 := by
    intro j cv hcv l
    have h := EY_bound (P := P j) (qt := qt) (u := u j) (hq3 j) (hqle j) (hPpos j) hn0 (hu j)
      (hcen j l) hcv
    have h' : (P j : ℤ) * q j * n * ((qt : ℤ) - 1) ^ 2 = 4 * ((Q : ℤ) * n * hh ^ 2) := by
      rw [hqt1, ← hPQ' j]; ring
    rw [h'] at h
    rw [hE j]
    linarith
  have hsum : ∀ (cv : (j : Fin t) → Fin n → ℤ), (∀ j σ, 0 ≤ cv j σ ∧ cv j σ ≤ (q j : ℤ) - 1) →
      ∀ l, 0 < Thalf + ∑ j, E j * ∑ σ, cen j l σ * cv j σ ∧
        Thalf + ∑ j, E j * ∑ σ, cen j l σ * cv j σ < 2 * Thalf := by
    intro cv hcv l
    have hne : (univ : Finset (Fin t)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩
    have h1 : |∑ j, E j * ∑ σ, cen j l σ * cv j σ| < Thalf := by
      calc |∑ j, E j * ∑ σ, cen j l σ * cv j σ| ≤ ∑ j, |E j * ∑ σ, cen j l σ * cv j σ| :=
            abs_sum_le_sum_abs _ _
        _ < ∑ _j : Fin t, (Q : ℤ) * n * hh ^ 2 :=
            sum_lt_sum_of_nonempty hne (fun j _ => hterm j (cv j) (hcv j) l)
        _ = Thalf := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hThalf]; ring
    have h2 := abs_lt.mp h1
    constructor <;> linarith [h2.1, h2.2]
  obtain ⟨T, hT⟩ : ∃ T : Fin n → (Fin k → Bool) → ℤ, ∀ l x,
      T l x = Thalf + ∑ j, E j * ∑ σ, cen j l σ * fI j σ (∑ i, L j σ i * (x i).toNat) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → ℤ, ∀ l,
      κ l = Thalf + ∑ j, E j * ∑ σ, cen j l σ * fI j σ 0 := ⟨_, fun _ => rfl⟩
  have hTb : ∀ l x, 0 < T l x ∧ T l x < 2 * Thalf := fun l x => by
    rw [hT]; exact hsum (fun j σ => fI j σ (∑ i, L j σ i * (x i).toNat)) (fun j σ => hfI j σ _) l
  have hκb : ∀ l, 0 < κ l ∧ κ l < 2 * Thalf := fun l => by
    rw [hκ]; exact hsum (fun j σ => fI j σ 0) (fun j σ => hfI j σ 0) l
  -- `T_l ≡ y_l (mod Q)`
  have hcong : ∀ x l, (Q : ℤ) ∣ T l x - ((ringCoeff n Q k a s x l).val : ℤ) := by
    intro x l
    have hdj : ∀ j, (q j : ℤ) ∣ T l x - ((ringCoeff n Q k a s x l).val : ℤ) := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hT, Int.cast_sub, Int.cast_add, Int.cast_sum,
        sum_eq_single j]
      · rw [Int.cast_mul, hE1 j, one_mul, hcoef j x l, hThalf0 j, zero_add, Int.cast_natCast,
          sub_self]
      · intro i _ hij
        rw [Int.cast_mul, hE0 i j hij, zero_mul]
      · intro h; exact absurd (mem_univ j) h
    have hcop : Pairwise (Function.onFun IsCoprime fun j => (q j : ℤ)) := by
      intro i j hij
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (hprime i) (hprime j)).mpr (hq.injective.ne hij))
    have hQc : ((Q : ℕ) : ℤ) = ∏ j, (q j : ℤ) := Nat.cast_prod _ _
    rw [hQc]
    exact Fintype.prod_dvd_of_coprime hcop hdj
  have hTmod : ∀ x l, (T l x).toNat % Q = (ringCoeff n Q k a s x l).val := by
    intro x l
    have h0 := (hTb l x).1
    have hlt : (((ringCoeff n Q k a s x l).val : ℕ) : ℤ) < Q := by
      exact_mod_cast ZMod.val_lt _
    have hm : ((ringCoeff n Q k a s x l).val : ℤ) % Q = T l x % Q :=
      Int.modEq_iff_dvd.mpr (hcong x l)
    have h1 : T l x % Q = ((ringCoeff n Q k a s x l).val : ℤ) := by
      rw [← hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
    have h2 : (((T l x).toNat % Q : ℕ) : ℤ) = ((ringCoeff n Q k a s x l).val : ℤ) := by
      rw [Int.natCast_mod, Int.toNat_of_nonneg h0.le, h1]
    exact_mod_cast h2
  -- layers 1 and 2: `T_l = κ_l + ∑ (weights) · (layer-1 outputs)`
  have hTexp : ∀ l x, T l x = κ l + ∑ j, ∑ σ, ∑ v ∈ range (k * (q j - 2) + 1),
      E j * cen j l σ * (fI j σ (v + 1) - fI j σ v) *
        thr (∑ i, (L j σ i : ℤ) * ((x i).toNat : ℤ)) ((v + 1 : ℕ) : ℤ) := by
    intro l x
    rw [hT, hκ]
    simp only [← htele, mul_add, mul_sum, sum_add_distrib, mul_assoc]
    ring
  have hlay : ∀ l x, (∑ g : (Σ j : Fin t, Fin n × Fin (k * (q j - 2) + 1)),
      E g.1 * cen g.1 l g.2.1 * (fI g.1 g.2.1 ((g.2.2 : ℕ) + 1) - fI g.1 g.2.1 g.2.2) *
        thr (∑ i, (L g.1 g.2.1 i : ℤ) * ((x i).toNat : ℤ)) (((g.2.2 : ℕ) + 1 : ℕ) : ℤ)) =
      T l x - κ l := by
    intro l x
    rw [Fintype.sum_sigma, hTexp l x, add_sub_cancel_left]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl (fun σ _ => ?_)
    exact Fin.sum_univ_eq_sum_range (fun v => E j * cen j l σ * (fI j σ (v + 1) - fI j σ v) *
        thr (∑ i, (L j σ i : ℤ) * ((x i).toNat : ℤ)) ((v + 1 : ℕ) : ℤ)) _
  -- layer 3
  obtain ⟨fτ, hfτ⟩ : ∃ f : ZMod p → ℕ → ℤ, ∀ τ θ,
      f τ θ = if ((Hr p Q θ : ℕ) : ZMod p) = τ then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hf01 : ∀ τ θ, fτ τ θ = 0 ∨ fτ τ θ = 1 := fun τ θ => by
    rw [hfτ]; split_ifs <;> simp
  refine ⟨Σ j : Fin t, Fin n × Fin (k * (q j - 2) + 1), Fin n × Θs p Q R, inferInstance,
    inferInstance,
    fun g i => (L g.1 g.2.1 i : ℤ),
    fun g => (((g.2.2 : ℕ) + 1 : ℕ) : ℤ),
    fun l g => E g.1 * cen g.1 l g.2.1 * (fI g.1 g.2.1 ((g.2.2 : ℕ) + 1) - fI g.1 g.2.1 g.2.2),
    fun g => g.1,
    fun g => ((g.2 : ℕ) : ℤ) - κ g.1,
    fun l τ g => if g.1 = l then fτ τ g.2 - fτ τ ((g.2 : ℕ) - 1) else 0,
    fun l τ => 1 - fτ τ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i) number of layer-1 gates
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    calc ∑ j, n * (k * (q j - 2) + 1) ≤ ∑ _j : Fin t, n * (k * (qt - 2) + 1) :=
          sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hqle j) 2)) 1))
      _ = t * n * (k * (qt - 2) + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  · -- (i) layer-1 weights
    intro g i
    dsimp only
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1 := hL g.1 g.2.1 i
    have h3 : k * (q g.1 - 2) ≤ k * (qt - 2) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hqle g.1) 2)
    have h4 : ((k * (qt - 2) + 1 : ℕ) : ℤ) = k * ((qt : ℤ) - 2) + 1 := by
      push_cast [Nat.cast_sub (show 2 ≤ qt by omega)]; try ring
    rw [← h4]
    exact_mod_cast h1.trans (by omega)
  · -- (ii) number of layer-2 gates
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hc := card_Θs_le p Q R
    rw [hhq]
    calc 2 * (n * (Θs p Q R).card) ≤ 2 * (n * (p * R)) := by gcongr
      _ = n ^ 2 * p * t * (2 * hh) ^ 2 := by rw [hR]; ring
  · -- (ii) layer-2 weights
    intro l g
    obtain ⟨j, σ, v⟩ := g
    dsimp only
    have hΔ : |fI j σ ((v : ℕ) + 1) - fI j σ v| ≤ (q j : ℤ) - 1 := by
      have h1 := hfI j σ ((v : ℕ) + 1)
      have h2 := hfI j σ v
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h := Λ_bound (P := P j) (qt := qt) (u := u j) (hq3 j) (hqle j) (hPpos j) (hu j)
      (hcen j l σ) hΔ
    rw [hE j, ← hPQ' j]
    exact h
  · -- (ii) layer-2 thresholds
    rintro ⟨l, θ, hθ⟩
    dsimp only
    obtain ⟨h1, h2⟩ := Θs_bounds hp0 hQ0 hθ
    have h1' : (1 : ℤ) ≤ θ := by exact_mod_cast h1
    have h2' : (θ : ℤ) ≤ 2 * Thalf := by rw [← hRQ]; exact_mod_cast h2
    have hk1 := hκb l
    have hR4 : (Q : ℤ) * t * n * ((qt : ℤ) - 1) ^ 2 = 4 * Thalf := by
      rw [hqt1, hThalf]; ring
    rw [hR4]
    have : |(θ : ℤ) - κ l| < 2 * Thalf := by
      rw [abs_lt]; constructor <;> linarith [hk1.1, hk1.2]
    linarith
  · -- (iii) layer-3 weights in {-1, 0, 1}
    intro l τ g
    dsimp only
    split_ifs
    · rcases hf01 τ g.2 with h1 | h1 <;> rcases hf01 τ ((g.2 : ℕ) - 1) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · right; left; rfl
  · -- the circuit computes `[o_l(x) = τ]`
    intro x l τ
    dsimp only
    simp only [hlay, thr_sub_sub, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single l]
    swap
    · intro l' hl'
      simp only [if_neg hl', zero_mul, sum_const_zero]
    simp only [if_pos (rfl : l = l), ↓reduceIte]
    rw [sum_coe_sort (Θs p Q R) (fun θ => (fτ τ θ - fτ τ (θ - 1)) * thr (T l x) (θ : ℤ))]
    have hTnn := (hTb l x).1
    obtain ⟨TN, hTN⟩ : ∃ TN : ℕ, (TN : ℤ) = T l x :=
      ⟨(T l x).toNat, Int.toNat_of_nonneg hTnn.le⟩
    have hTle : TN ≤ R * Q := by
      have h' : (TN : ℤ) ≤ ((R * Q : ℕ) : ℤ) := by rw [hRQ, hTN]; exact (hTb l x).2.le
      exact_mod_cast h'
    have hTNmod : TN % Q = (ringCoeff n Q k a s x l).val := by
      have := hTmod x l
      rw [← hTN, Int.toNat_natCast] at this
      exact this
    have h3 := layer3_tele p Q R hp0 hQ0
      (fun h => if ((h : ℕ) : ZMod p) = τ then (1 : ℤ) else 0) TN hTle
    beta_reduce at h3
    simp only [← hfτ] at h3
    rw [← hTN]
    have hS : ∑ θ ∈ Θs p Q R, (fτ τ θ - fτ τ (θ - 1)) * thr (TN : ℤ) (θ : ℤ) =
        fτ τ TN - fτ τ 0 := by
      linarith [h3]
    rw [hS, thr_sub_sub, thr_one_of_cases (hf01 τ TN), hfτ, Hr_cast_mod p Q TN hQ0, hTNmod,
      ← roundTo_eq p Q _ hQ0]
    rfl

/-- An instance meeting every hypothesis of Theorem 3.1: `n = 2`, one prime `q_1 = 5`, `p = 2`,
`k = 1`, `a = 1`, `s_1 = z`. -/
example := thm_depth3 2 1 2 1 ⟨1, rfl⟩ one_pos ![5]
  (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _))
  (fun j => by fin_cases j; norm_num) (fun j => by fin_cases j; rfl) le_rfl le_rfl 1 ![X]

end PRF
