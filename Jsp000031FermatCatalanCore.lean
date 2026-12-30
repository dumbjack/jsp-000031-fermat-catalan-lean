import AbcConjecture.NumberFields.Foundations.Statement

namespace Jsp000031FermatCatalan

open AbcVojtaHyperbolicity Real

/-- JSP-000031 (Fermat–Catalan conjecture):
    The set of distinct coprime positive integer power triples `(a^p, b^q, c^r)`
    satisfying `a^p + b^q = c^r` with `1/p + 1/q + 1/r < 1`. -/
def FermatCatalanTriples : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ (a b c p q r : ℕ),
    0 < a ∧ 0 < b ∧ 0 < c ∧
    0 < p ∧ 0 < q ∧ 0 < r ∧
    (1 : ℝ) / p + 1 / q + 1 / r < 1 ∧
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    a ^ p + b ^ q = c ^ r ∧
    t = (a ^ p, b ^ q, c ^ r)}

private lemma nat_inv_sum_le_41_42_sorted {p q r : ℕ}
    (hp : 0 < p) (hq : p ≤ q) (hr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  have hp2 : 2 ≤ p := by
    by_contra hp1
    have : p = 1 := by omega
    subst this
    nlinarith
  by_cases hp3 : 3 ≤ p
  · by_cases hp4 : 4 ≤ p
    · have hq4 : 4 ≤ q := le_trans hp4 hq
      have hr4 : 4 ≤ r := le_trans hq4 hr
      have h1 : p * r ≤ q * r := Nat.mul_le_mul_right r hq
      have h2 : p * q ≤ q * r := by
        calc p * q ≤ q * q := Nat.mul_le_mul_right q hq
        _ ≤ q * r := Nat.mul_le_mul_left q hr
      have h3 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp4
      have h4 : p * (q * r) = p * q * r := by ring
      omega
    · have hp_eq : p = 3 := by omega
      subst hp_eq
      by_cases hq4 : 4 ≤ q
      · have hr4 : 4 ≤ r := le_trans hq4 hr
        nlinarith
      · have hq_eq : q = 3 := by omega
        subst hq_eq
        have hr4 : 4 ≤ r := by omega
        nlinarith
  · have hp_eq : p = 2 := by omega
    subst hp_eq
    have hq3 : 3 ≤ q := by
      by_contra hq2
      have : q = 2 := by omega
      subst this
      omega
    by_cases hq5 : 5 ≤ q
    · have hr5 : 5 ≤ r := le_trans hq5 hr
      nlinarith
    · by_cases hq4 : q = 4
      · subst hq4
        have hr5 : 5 ≤ r := by omega
        omega
      · have hq_eq : q = 3 := by omega
        subst hq_eq
        have hr7 : 7 ≤ r := by omega
        omega

private lemma nat_inv_sum_le_41_42 {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases le_total p q with hpq | hqp
  · rcases le_total q r with hqr | hrq
    · exact nat_inv_sum_le_41_42_sorted hp hpq hqr h
    · rcases le_total p r with hpr | hrp
      · have := nat_inv_sum_le_41_42_sorted hp hpr hrq (by linarith)
        linarith
      · have := nat_inv_sum_le_41_42_sorted hr hrp hpq (by linarith)
        linarith
  · rcases le_total p r with hpr | hrp
    · have := nat_inv_sum_le_41_42_sorted hq hqp hpr (by linarith)
      linarith
    · rcases le_total q r with hqr | hrq
      · have := nat_inv_sum_le_41_42_sorted hq hqr hrp (by linarith)
        linarith
      · have := nat_inv_sum_le_41_42_sorted hr hrq hqp (by linarith)
        linarith

/-- Sharp upper bound: for positive integers `p, q, r` with `1/p + 1/q + 1/r < 1`,
    necessarily `1/p + 1/q + 1/r ≤ 41/42` (attained at `{2, 3, 7}`). -/
theorem reciprocal_sum_le_41_42 {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hpqr : (0 : ℝ) < p * q * r := by positivity
  have hnat_real : ((q * r + p * r + p * q : ℕ) : ℝ) < ((p * q * r : ℕ) : ℝ) := by
    have hmul : ((1 : ℝ) / p + 1 / q + 1 / r) * (p * q * r) < 1 * (p * q * r) :=
      mul_lt_mul_of_pos_right h hpqr
    have heq : ((1 : ℝ) / p + 1 / q + 1 / r) * (p * q * r) =
        ((q * r + p * r + p * q : ℕ) : ℝ) := by
      push_cast
      field_simp
    have heq2 : 1 * ((p : ℝ) * q * r) = ((p * q * r : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hnat : q * r + p * r + p * q < p * q * r := Nat.cast_lt.1 hnat_real
  have h42 : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) :=
    nat_inv_sum_le_41_42 hp hq hr hnat
  have h42r : (42 : ℝ) * ((q * r + p * r + p * q : ℕ) : ℝ) ≤ 41 * ((p * q * r : ℕ) : ℝ) := by
    exact_mod_cast h42
  have hsum : (1 : ℝ) / p + 1 / q + 1 / r = ((q * r + p * r + p * q : ℕ) : ℝ) / ((p * q * r : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsum, div_le_iff₀ (by exact_mod_cast (show 0 < p * q * r by positivity))]
  linarith

/-- The radical of `a^p * b^q * c^r` is at most `a * b * c`. -/
theorem natRadical_pow_mul_le {a b c p q r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    natRadical (a ^ p * b ^ q * c ^ r) ≤ a * b * c := by
  have habc : 0 < a * b * c := by positivity
  have hsub : (a ^ p * b ^ q * c ^ r).primeFactors ⊆ (a * b * c).primeFactors := by
    intro s hs
    rw [Nat.mem_primeFactors] at hs ⊢
    refine ⟨hs.1, ?_, habc.ne'⟩
    rcases hs.1.dvd_mul.1 hs.2.1 with h1 | h2
    · rcases hs.1.dvd_mul.1 h1 with ha' | hb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hs.1.dvd_of_dvd_pow ha') b) c
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hs.1.dvd_of_dvd_pow hb') a) c
    · exact dvd_mul_of_dvd_right (hs.1.dvd_of_dvd_pow h2) (a * b)
  calc
    natRadical (a ^ p * b ^ q * c ^ r)
        = ∏ s ∈ (a ^ p * b ^ q * c ^ r).primeFactors, s := rfl
    _ ≤ ∏ s ∈ (a * b * c).primeFactors, s :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun s hs _ => (Nat.prime_of_mem_primeFactors hs).one_le)
    _ ≤ a * b * c := Nat.le_of_dvd habc (Nat.prod_primeFactors_dvd (a * b * c))

private lemma real_le_rpow_inv {x y : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hn : 0 < n) (h : x ^ n ≤ y) :
    x ≤ y ^ ((1 : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (x ^ (n : ℝ)) ^ ((1 : ℝ) / n) ≤ y ^ ((1 : ℝ) / n) := by
    apply Real.rpow_le_rpow (Real.rpow_nonneg hx _)
    · rwa [Real.rpow_natCast]
    · positivity
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hn'.ne', Real.rpow_one] at h1

/-- Explicit height bound for any Fermat–Catalan solution from `NatAt (1/84) K`. -/
theorem fermat_catalan_bound_of_natAt {K : ℝ} (hK : NatAt (1 / 84) K)
    {a b c p q r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hexp : (1 : ℝ) / p + 1 / q + 1 / r < 1)
    (hcop : a.Coprime b)
    (heq : a ^ p + b ^ q = c ^ r) :
    ((c ^ r : ℕ) : ℝ) ≤ (max K 1) ^ ((3528 : ℝ) / 43) := by
  have hap : 0 < a ^ p := pow_pos ha p
  have hbq : 0 < b ^ q := pow_pos hb q
  have hcr : 0 < c ^ r := pow_pos hc r
  have hcop_pow : (a ^ p).Coprime (b ^ q) := hcop.pow p q
  have habc_ineq : ((c ^ r : ℕ) : ℝ) ≤ K * (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ^ (1 + (1 : ℝ) / 84) :=
    hK (a ^ p) (b ^ q) (c ^ r) hap hbq hcop_pow heq
  have hrad_le : (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ≤ ((a * b * c : ℕ) : ℝ) := by
    exact_mod_cast natRadical_pow_mul_le (p := p) (q := q) (r := r) ha hb hc
  have hcr_ge1 : (1 : ℝ) ≤ ((c ^ r : ℕ) : ℝ) := by exact_mod_cast hcr
  have hcr_pos : (0 : ℝ) < ((c ^ r : ℕ) : ℝ) := by exact_mod_cast hcr
  have ha_le : (a : ℝ) ≤ ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / p) := by
    apply real_le_rpow_inv (Nat.cast_nonneg a) hp
    have : a ^ p ≤ c ^ r := by omega
    exact_mod_cast this
  have hb_le : (b : ℝ) ≤ ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / q) := by
    apply real_le_rpow_inv (Nat.cast_nonneg b) hq
    have : b ^ q ≤ c ^ r := by omega
    exact_mod_cast this
  have hc_le : (c : ℝ) ≤ ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / r) := by
    apply real_le_rpow_inv (Nat.cast_nonneg c) hr
    exact_mod_cast (le_refl (c ^ r))
  have habc_prod : ((a * b * c : ℕ) : ℝ) ≤ ((c ^ r : ℕ) : ℝ) ^ ((41 : ℝ) / 42) := by
    have h41 : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := reciprocal_sum_le_41_42 hp hq hr hexp
    have hmul : (a : ℝ) * b * c ≤
        ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / p) * ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / q) * ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / r) := by
      have h1 : (a : ℝ) * b ≤ ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / p) * ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / q) :=
        mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Real.rpow_nonneg hcr_pos.le _)
      exact mul_le_mul h1 hc_le (Nat.cast_nonneg c) (by positivity)
    calc
      ((a * b * c : ℕ) : ℝ) = (a : ℝ) * b * c := by push_cast; ring
      _ ≤ ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / p) * ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / q) * ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / r) := hmul
      _ = ((c ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / p + 1 / q + 1 / r) := by
          rw [← Real.rpow_add hcr_pos, ← Real.rpow_add hcr_pos]
      _ ≤ ((c ^ r : ℕ) : ℝ) ^ ((41 : ℝ) / 42) := Real.rpow_le_rpow_of_exponent_le hcr_ge1 h41
  have hK' : K ≤ max K 1 := le_max_left K 1
  have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hrad_pow : (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ^ (1 + (1 : ℝ) / 84) ≤
      ((c ^ r : ℕ) : ℝ) ^ ((3485 : ℝ) / 3528) := by
    have h1 : (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ^ (1 + (1 : ℝ) / 84) ≤
        (((c ^ r : ℕ) : ℝ) ^ ((41 : ℝ) / 42)) ^ (1 + (1 : ℝ) / 84) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hrad_le.trans habc_prod) (by norm_num)
    rw [← Real.rpow_mul hcr_pos.le] at h1
    convert h1 using 2
    norm_num
  have hstep : ((c ^ r : ℕ) : ℝ) ≤ (max K 1) * ((c ^ r : ℕ) : ℝ) ^ ((3485 : ℝ) / 3528) := by
    calc
      ((c ^ r : ℕ) : ℝ) ≤ K * (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ^ (1 + (1 : ℝ) / 84) := habc_ineq
      _ ≤ (max K 1) * (natRadical (a ^ p * b ^ q * c ^ r) : ℝ) ^ (1 + (1 : ℝ) / 84) :=
          mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (max K 1) * ((c ^ r : ℕ) : ℝ) ^ ((3485 : ℝ) / 3528) :=
          mul_le_mul_of_nonneg_left hrad_pow hK_pos.le
  have hpow_pos : (0 : ℝ) < ((c ^ r : ℕ) : ℝ) ^ ((3485 : ℝ) / 3528) := Real.rpow_pos_of_pos hcr_pos _
  have hdiv : ((c ^ r : ℕ) : ℝ) ^ ((43 : ℝ) / 3528) ≤ max K 1 := by
    have hmul_eq : ((c ^ r : ℕ) : ℝ) ^ ((43 : ℝ) / 3528) * ((c ^ r : ℕ) : ℝ) ^ ((3485 : ℝ) / 3528) =
        ((c ^ r : ℕ) : ℝ) := by
      rw [← Real.rpow_add hcr_pos]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right (le_refl (max K 1)) hpow_pos.le]
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hcr_pos.le _) hdiv (show (0 : ℝ) ≤ 3528 / 43 by norm_num)
  rw [← Real.rpow_mul hcr_pos.le] at hfinal
  have hexp1 : ((43 : ℝ) / 3528) * (3528 / 43) = 1 := by norm_num
  rw [hexp1, Real.rpow_one] at hfinal
  exact hfinal

/-- Fermat–Catalan finiteness from `NatAt (1/84) K`. -/
theorem fermat_catalan_of_natAt {K : ℝ} (hK : NatAt (1 / 84) K) :
    FermatCatalanTriples.Finite := by
  let B : ℕ := Nat.ceil ((max K 1) ^ ((3528 : ℝ) / 43))
  have hsub : FermatCatalanTriples ⊆
      ((Finset.Icc 0 B ×ˢ Finset.Icc 0 B ×ˢ Finset.Icc 0 B : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    rintro t ⟨a, b, c, p, q, r, ha, hb, hc, hp, hq, hr, hexp, hcop, _, _, heq, rfl⟩
    have hcr_real := fermat_catalan_bound_of_natAt hK ha hb hc hp hq hr hexp hcop heq
    have hcr_le : c ^ r ≤ B := Nat.le_ceil _ |> fun h => by
      exact_mod_cast (hcr_real.trans h)
    have hap_le : a ^ p ≤ B := by omega
    have hbq_le : b ^ q ≤ B := by omega
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hap_le⟩, ⟨Nat.zero_le _, hbq_le⟩, ⟨Nat.zero_le _, hcr_le⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/-- Fermat–Catalan finiteness from `AbcOverIntegers`. -/
theorem fermat_catalan_of_abcOverIntegers (h : AbcOverIntegers) :
    FermatCatalanTriples.Finite := by
  obtain ⟨K, hK⟩ := h (1 / 84) (by norm_num)
  exact fermat_catalan_of_natAt hK

/-- Fermat–Catalan finiteness from `AbcQEff`. -/
theorem fermat_catalan_of_abcQEff (h : AbcQEff) :
    FermatCatalanTriples.Finite := by
  obtain ⟨K, _, hK⟩ := h
  have h83 : NatAt (1 / 84) (K 83) := by
    have := hK 83
    norm_num at this ⊢
    exact this
  exact fermat_catalan_of_natAt h83

#print axioms fermat_catalan_of_natAt
#print axioms fermat_catalan_of_abcOverIntegers
#print axioms fermat_catalan_of_abcQEff

end Jsp000031FermatCatalan
