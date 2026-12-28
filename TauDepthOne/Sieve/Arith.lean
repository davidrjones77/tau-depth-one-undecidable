/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Sieve.Bounds

/-!
# Arithmetic for the supply lemma

Divisor counts bounded through the number of prime factors, forbidden residues of integer shifts,
residues modulo prime powers, and the covering of the primes by bands.
-/

open Finset

namespace TauDepthOne.Sieve

/-! ## Divisor counts and the number of prime factors -/

/-- The number of prime factors counted with multiplicity, `Ω(m)`. -/
def bigOmega (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, m.factorization p

theorem card_divisors_le {m : ℕ} (hm : m ≠ 0) : m.divisors.card ≤ 2 ^ bigOmega m := by
  rw [Nat.card_divisors hm, bigOmega, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p _ => Nat.lt_two_pow_self

theorem two_mul_add_one_le_three_pow (e : ℕ) : 2 * e + 1 ≤ 3 ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; omega

theorem card_divisors_sq_le {m : ℕ} (hm : m ≠ 0) : (m ^ 2).divisors.card ≤ 3 ^ bigOmega m := by
  rw [Nat.card_divisors (pow_ne_zero 2 hm), Nat.primeFactors_pow m (by norm_num),
      Nat.factorization_pow,
    bigOmega, ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun p _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact two_mul_add_one_le_three_pow _

/-- If the primes in `Q ⊆ primeFactors m` are all at least `Y`, then `Y ^ Σ_{p ∈ Q} e_p ≤ m`. -/
theorem pow_sum_factorization_le {m : ℕ} (hm : m ≠ 0) {Q : Finset ℕ} (hQ : Q ⊆ m.primeFactors)
    {Y : ℕ}
    (hY : ∀ p ∈ Q, Y ≤ p) : Y ^ (∑ p ∈ Q, m.factorization p) ≤ m := by
  rw [← prod_pow_eq_pow_sum]
  calc ∏ p ∈ Q, Y ^ m.factorization p ≤ ∏ p ∈ Q, p ^ m.factorization p :=
        prod_le_prod fun p hp => Nat.pow_le_pow_left (hY p hp) _
    _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        prod_le_prod_of_subset_of_one_le hQ fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    _ = m := Nat.prod_factorization_pow_eq_self hm

/-- `Y ^ Ω(m) ≤ m` when every prime factor of `m` is at least `Y`. -/
theorem pow_bigOmega_le {m : ℕ} (hm : m ≠ 0) {Y : ℕ} (hY : ∀ p ∈ m.primeFactors, Y ≤ p) :
    Y ^ bigOmega m ≤ m :=
  pow_sum_factorization_le hm (subset_refl _) hY

/-- If `2^(2^s) ^ e < 2^(2^u)`, then `e < 2^(u - s)` (for `s ≤ u`). -/
theorem exp_lt_of_pow_lt {s u e : ℕ} (hsu : s ≤ u) (h : (2 ^ 2 ^ s) ^ e < 2 ^ 2 ^ u) : e < 2 ^
    (u - s) := by
  rw [← pow_mul] at h
  have h1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h
  have h2 : 2 ^ u = 2 ^ s * 2 ^ (u - s) := by rw [← pow_add]; congr 1; omega
  rw [h2] at h1
  exact (Nat.mul_lt_mul_left (by positivity)).mp h1

/-- `Ω(m)` is at most `P (L - 1) + E` if each prime `p ≤ P` divides `m` fewer than `L` times and the
primes above `P` contribute at most `E`. -/
theorem bigOmega_le_split {m P L E : ℕ} (hsmall : ∀ p ∈ m.primeFactors, p ≤ P → m.factorization p ≤
    L - 1)
    (hlarge : ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ P), m.factorization p ≤ E) :
    bigOmega m ≤ P * (L - 1) + E := by
  unfold bigOmega
  rw [← sum_filter_add_sum_filter_not m.primeFactors (fun p => p ≤ P)]
  refine add_le_add ?_ hlarge
  calc ∑ p ∈ m.primeFactors.filter (· ≤ P), m.factorization p
      ≤ ∑ _p ∈ m.primeFactors.filter (· ≤ P), (L - 1) :=
        sum_le_sum fun p hp => by
          rw [mem_filter] at hp; exact hsmall p hp.1 hp.2
    _ = (m.primeFactors.filter (· ≤ P)).card * (L - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ P * (L - 1) := by
        refine Nat.mul_le_mul_right _ ?_
        calc (m.primeFactors.filter (· ≤ P)).card ≤ (Icc 1 P).card :=
              card_le_card fun p hp => by
                rw [mem_filter] at hp
                rw [mem_Icc]
                exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, hp.2⟩
          _ = P := by simp

theorem factorization_lt_of_not_dvd {m p L : ℕ} (h : ¬ p ^ L ∣ m) :
    m.factorization p ≤ L - 1 := by
  by_contra hc
  push Not at hc
  exact h ((Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd m p))

/-! ## Forbidden residues of integer shifts -/

/-- The residue of `r` modulo `p` at which `p ∣ r + h`. -/
def res (p : ℕ) (h : ℤ) : ℕ := ((-h) % (p : ℤ)).toNat

theorem res_lt {p : ℕ} (hp : 0 < p) (h : ℤ) : res p h < p := by
  unfold res
  have h1 : 0 ≤ (-h) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h2 : (-h) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

theorem mod_eq_res_iff {p : ℕ} (hp : 0 < p) (r : ℕ) (h : ℤ) :
    r % p = res p h ↔ (p : ℤ) ∣ (r : ℤ) + h := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : 0 ≤ (-h) % (p : ℤ) := Int.emod_nonneg _ hp'
  have key : (r % p : ℕ) = res p h ↔ ((r : ℤ) % p = (-h) % p) := by
    unfold res
    constructor
    · intro e
      have : ((r % p : ℕ) : ℤ) = (((-h) % (p : ℤ)).toNat : ℤ) := by exact_mod_cast e
      rw [Int.toNat_of_nonneg h1] at this
      exact_mod_cast this
    · intro e
      have : ((r % p : ℕ) : ℤ) = (((-h) % (p : ℤ)).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg h1]; exact_mod_cast e
      exact_mod_cast this
  rw [key, ← Int.ModEq, Int.modEq_iff_dvd]
  constructor
  · intro hd; have := dvd_neg.mpr hd; rw [neg_sub] at this; simpa [sub_neg_eq_add, add_comm] using
      this
  · intro hd; rw [← dvd_neg, neg_sub]; simpa [sub_neg_eq_add, add_comm] using hd

/-- The forbidden residues of a set of shifts. -/
def forb (p : ℕ) (H : Finset ℤ) : Finset ℕ := H.image (res p)

theorem forb_subset {p : ℕ} (hp : 0 < p) (H : Finset ℤ) : forb p H ⊆ range p := by
  intro ρ hρ
  simp only [forb, mem_image] at hρ
  obtain ⟨h, _, rfl⟩ := hρ
  exact mem_range.mpr (res_lt hp h)

theorem card_forb_le (p : ℕ) (H : Finset ℤ) : (forb p H).card ≤ H.card := card_image_le

theorem mem_forb_iff {p : ℕ} (hp : 0 < p) (r : ℕ) (H : Finset ℤ) :
    r % p ∈ forb p H ↔ ∃ h ∈ H, (p : ℤ) ∣ (r : ℤ) + h := by
  simp only [forb, mem_image]
  constructor
  · rintro ⟨h, hh, e⟩; exact ⟨h, hh, (mod_eq_res_iff hp r h).mp e.symm⟩
  · rintro ⟨h, hh, d⟩; exact ⟨h, hh, ((mod_eq_res_iff hp r h).mpr d).symm⟩

/-! ## Bands cover the primes -/

theorem exists_band {p T : ℕ} (hp : p.Prime) (h2 : 2 < p) (hT : p ≤ 2 ^ 2 ^ T) :
    ∃ t, 1 ≤ t ∧ t ≤ T ∧ p ∈ band t := by
  set m := Nat.log 2 (p - 1)
  have hm1 : 2 ^ m ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
  have hm2 : p - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hm0 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  set t := Nat.log 2 m + 1
  have ht1 : 2 ^ (t - 1) ≤ m := by
    simp only [t, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have ht2 : m < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨t, by omega, ?_, ?_⟩
  · have hmT : m < 2 ^ T := by
      by_contra hc; push Not at hc
      have : 2 ^ 2 ^ T ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hc
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hmT
    omega
  · simp only [band, mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hp⟩
    · have : 2 ^ 2 ^ (t - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) ht1
      omega
    · have : 2 ^ (m + 1) ≤ 2 ^ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem band_disjoint {t t' : ℕ} (h : t ≠ t') : Disjoint (band t) (band t') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [band, mem_filter, mem_Ioc] at hp hp'
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : 2 ^ 2 ^ t ≤ 2 ^ 2 ^ (t' - 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · have : 2 ^ 2 ^ t' ≤ 2 ^ 2 ^ (t - 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

theorem le_of_mem_band {t p : ℕ} (hp : p ∈ band t) : 1 ≤ p ∧ p ≤ 2 ^ 2 ^ t := by
  simp only [band, mem_filter, mem_Ioc] at hp
  have : 1 ≤ 2 ^ 2 ^ (t - 1) := Nat.one_le_two_pow
  exact ⟨by omega, hp.1.2⟩

/-! ## Residues modulo prime powers -/

/-- Lifting a residue `ρ₀ mod p` that avoids the main shifts to a residue modulo `p^L` that also
avoids divisibility by `p^L` of every shift in `H`, when `|H| < p^(L-1)`. -/
theorem exists_lift {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) {Hm H : Finset ℤ} {ρ₀ : ℕ} (hρ₀ : ρ₀ < p)
    (h0 : ∀ h ∈ Hm, ¬ (p : ℤ) ∣ (ρ₀ : ℤ) + h) (hH : H.card < p ^ (L - 1)) :
    ∃ ρ < p ^ L, (∀ h ∈ Hm, ¬ (p : ℤ) ∣ (ρ : ℤ) + h) ∧ ∀ h ∈ H, ¬ ((p ^ L : ℕ) : ℤ) ∣ (ρ : ℤ) + h
        := by
  classical
  set B := (range (p ^ (L - 1))).filter fun i => ∃ h ∈ H, ((p ^ L : ℕ) : ℤ) ∣
      ((ρ₀ + p * i : ℕ) : ℤ) + h
  have hB : B.card ≤ H.card := by
    have hsub : B ⊆ H.biUnion fun h => (range (p ^ (L - 1))).filter
        fun i => ((p ^ L : ℕ) : ℤ) ∣ ((ρ₀ + p * i : ℕ) : ℤ) + h := by
      intro i hi
      simp only [B, mem_filter] at hi
      obtain ⟨hi, h, hh, hd⟩ := hi
      simp only [mem_biUnion, mem_filter]
      exact ⟨h, hh, hi, hd⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ h ∈ H, ((range (p ^ (L - 1))).filter
            fun i => ((p ^ L : ℕ) : ℤ) ∣ ((ρ₀ + p * i : ℕ) : ℤ) + h).card
        ≤ ∑ _h ∈ H, 1 := by
          refine sum_le_sum fun h _ => card_le_one.mpr fun i hi i' hi' => ?_
          simp only [mem_filter, mem_range] at hi hi'
          have hd : ((p ^ L : ℕ) : ℤ) ∣ (p : ℤ) * ((i : ℤ) - i') := by
            have := dvd_sub hi.2 hi'.2; push_cast at this ⊢
            convert this using 1; ring
          have hpL : ((p ^ L : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (L - 1) := by
            push_cast; rw [← pow_succ']; congr 1; omega
          rw [hpL] at hd
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hd' := (mul_dvd_mul_iff_left hp0).mp hd
          have hlt : |(i : ℤ) - i'| < (p : ℤ) ^ (L - 1) := by
            rw [abs_lt]; constructor <;> push_cast at hi hi' ⊢ <;> [skip; skip] <;>
              · have := hi.1; have := hi'.1
                have : ((p ^ (L - 1) : ℕ) : ℤ) = (p : ℤ) ^ (L - 1) := by push_cast; rfl
                omega
          have := Int.eq_zero_of_abs_lt_dvd hd' hlt
          omega
      _ = H.card := by simp
  have hex : ∃ i ∈ range (p ^ (L - 1)), i ∉ B := by
    by_contra hc
    push Not at hc
    have : range (p ^ (L - 1)) ⊆ B := fun i hi => hc i hi
    have := card_le_card this
    rw [card_range] at this
    omega
  obtain ⟨i, hi, hiB⟩ := hex
  rw [mem_range] at hi
  refine ⟨ρ₀ + p * i, ?_, ?_, ?_⟩
  · calc ρ₀ + p * i < p + p * i := by omega
      _ = p * (i + 1) := by ring
      _ ≤ p * p ^ (L - 1) := Nat.mul_le_mul_left _ hi
      _ = p ^ L := by rw [← pow_succ']; congr 1; omega
  · intro h hh hd
    apply h0 h hh
    have : ((ρ₀ + p * i : ℕ) : ℤ) + h = ((ρ₀ : ℤ) + h) + p * i := by push_cast; ring
    rw [this] at hd
    exact (dvd_add_left (dvd_mul_right _ _)).mp hd
  · intro h hh hd
    exact hiB (mem_filter.mpr ⟨mem_range.mpr hi, h, hh, hd⟩)

/-- A residue modulo `p` that avoids the three shifts `0, 6x, 12x`. -/
theorem exists_base_residue (x : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ ρ₀ < p, ∀ j ∈ range 3, ¬ (p : ℤ) ∣ (ρ₀ : ℤ) + 6 * j * x := by
  by_cases hp3 : p ≤ 3
  · refine ⟨1, hp.one_lt, fun j _ hd => ?_⟩
    have h6 : (p : ℤ) ∣ 6 * j * x := by
      have : (p : ℤ) ∣ 6 := by
        interval_cases p
        · exact absurd hp Nat.not_prime_zero
        · exact absurd hp Nat.not_prime_one
        · exact ⟨3, by norm_num⟩
        · exact ⟨2, by norm_num⟩
      exact (this.mul_right _).mul_right _
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub hd h6; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.one_lt; omega
  · classical
    set B := (range 4).filter fun ρ : ℕ => ∃ j ∈ range 3, (p : ℤ) ∣ (ρ : ℤ) + 6 * j * x
    have hB : B.card ≤ 3 := by
      have hsub : B ⊆ (range 3).biUnion fun j => (range 4).filter
          fun ρ : ℕ => (p : ℤ) ∣ (ρ : ℤ) + 6 * j * x := by
        intro ρ hρ
        simp only [B, mem_filter] at hρ
        obtain ⟨hρ, j, hj, hd⟩ := hρ
        simp only [mem_biUnion, mem_filter]
        exact ⟨j, hj, hρ, hd⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ j ∈ range 3, ((range 4).filter fun ρ : ℕ => (p : ℤ) ∣ (ρ : ℤ) + 6 * j * x).card
          ≤ ∑ _j ∈ range 3, 1 := by
            refine sum_le_sum fun j _ => card_le_one.mpr fun ρ hρ ρ' hρ' => ?_
            simp only [mem_filter, mem_range] at hρ hρ'
            have hd := dvd_sub hρ.2 hρ'.2
            have e : (ρ : ℤ) + 6 * j * x - ((ρ' : ℤ) + 6 * j * x) = (ρ : ℤ) - ρ' := by ring
            rw [e] at hd
            have hlt : |(ρ : ℤ) - ρ'| < p := by rw [abs_lt]; constructor <;> omega
            have := Int.eq_zero_of_abs_lt_dvd hd hlt
            omega
        _ = 3 := by simp
    have hex : ∃ ρ ∈ range 4, ρ ∉ B := by
      by_contra hc
      push Not at hc
      have := card_le_card (fun ρ hρ => hc ρ hρ : range 4 ⊆ B)
      rw [card_range] at this; omega
    obtain ⟨ρ, hρ, hρB⟩ := hex
    rw [mem_range] at hρ
    exact ⟨ρ, by omega, fun j hj hd => hρB (mem_filter.mpr ⟨mem_range.mpr hρ, j, hj, hd⟩)⟩

end TauDepthOne.Sieve
