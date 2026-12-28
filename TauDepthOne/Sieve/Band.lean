/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# An elementary band sieve

Counting integers in an interval that avoid residue classes modulo the primes of finitely many
bands: the Chinese remainder theorem, truncated inclusion–exclusion (Bonferroni) in each band, and
the resulting lower bound for the survivors (`TauDepthOne.Sieve.exists_survivor`).
-/

open Finset

namespace TauDepthOne.Sieve

/-! ## Counting by the Chinese remainder theorem -/

/-- Two coprime moduli: conditions on `r mod m` and `r mod n` are independent on `[0, mn)`. -/
theorem card_filter_mod_mul {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter fun r => P (r % m) ∧ Q (r % n)).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← card_product]
  refine card_bij (fun r _ => (r % m, r % n)) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    simp only [mem_product, mem_filter, mem_range]
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), hr.2.1⟩, Nat.mod_lt _ (Nat.pos_of_ne_zero hn),
        hr.2.2⟩
  · intro r hr r' hr' h
    simp only [mem_filter, mem_range] at hr hr'
    simp only [Prod.mk.injEq] at h
    have := (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h.1, h.2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at this
    exact this
  · rintro ⟨s, t⟩ hst
    simp only [mem_product, mem_filter, mem_range] at hst
    obtain ⟨⟨hs, hP⟩, ht, hQ⟩ := hst
    let k := Nat.chineseRemainder hmn s t
    refine ⟨k, ?_, ?_⟩
    · have h1 : (k : ℕ) % m = s := by
        have := k.prop.1; rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at this; exact this
      have h2 : (k : ℕ) % n = t := by
        have := k.prop.2; rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at this; exact this
      simp only [mem_filter, mem_range, h1, h2]
      exact ⟨Nat.chineseRemainder_lt_mul hmn s t hm hn, hP, hQ⟩
    · have h1 := k.prop.1; have h2 := k.prop.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at h2
      simp [h1, h2]

/-- **CRT count.** For pairwise coprime moduli `q i` and allowed residues `A i ⊆ [0, q i)`, the
number of `r < ∏ q i` with `r mod q i ∈ A i` for every `i` is `∏ |A i|`. -/
theorem card_filter_mod_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (A : ι → Finset ℕ)
    (hq : ∀ i ∈ s, q i ≠ 0) (hA : ∀ i ∈ s, A i ⊆ range (q i))
    (hco : (s : Set ι).Pairwise fun i j => (q i).Coprime (q j)) :
    ((range (∏ i ∈ s, q i)).filter fun r => ∀ i ∈ s, r % q i ∈ A i).card = ∏ i ∈ s, (A i).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hq' : ∀ i ∈ s, q i ≠ 0 := fun i hi => hq i (mem_insert_of_mem hi)
    have hA' : ∀ i ∈ s, A i ⊆ range (q i) := fun i hi => hA i (mem_insert_of_mem hi)
    have hco' : (s : Set ι).Pairwise fun i j => (q i).Coprime (q j) :=
      hco.mono (by simp [Set.subset_insert])
    have hcop : (q j).Coprime (∏ i ∈ s, q i) := by
      refine Nat.Coprime.prod_right fun i hi => hco (by simp) (by simp [hi]) ?_
      rintro rfl; exact hj hi
    have hQ : ∏ i ∈ s, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr hq'
    rw [prod_insert hj, prod_insert hj]
    have key : ∀ r, (∀ i ∈ insert j s, r % q i ∈ A i) ↔
        (r % q j ∈ A j ∧ ∀ i ∈ s, (r % ∏ i ∈ s, q i) % q i ∈ A i) := by
      intro r
      simp only [mem_insert, forall_eq_or_imp]
      refine and_congr Iff.rfl (forall₂_congr fun i hi => ?_)
      rw [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem q hi)]
    simp_rw [key]
    have h2 := card_filter_mod_mul hcop (hq j (mem_insert_self j s)) hQ (fun t => t ∈ A j)
      (fun t => ∀ i ∈ s, t % q i ∈ A i)
    rw [h2, ih hq' hA' hco']
    congr 1
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hA j (mem_insert_self j s))]

/-! ## Sums over intervals of periodic functions -/

theorem sum_Ico_period {g : ℕ → ℝ} {N : ℕ} (hg : ∀ r, g (r + N) = g r) (A : ℕ) :
    ∑ r ∈ Ico A (A + N), g r = ∑ r ∈ range N, g r := by
  induction A with
  | zero => rw [zero_add, range_eq_Ico]
  | succ A ih =>
    rw [← ih]
    have h1 : ∑ r ∈ Ico A (A + 1 + N), g r = g A + ∑ r ∈ Ico (A + 1) (A + 1 + N), g r :=
      sum_eq_sum_Ico_succ_bot (by omega) _
    have h2 : ∑ r ∈ Ico A (A + 1 + N), g r = ∑ r ∈ Ico A (A + N), g r + g (A + N) := by
      rw [show A + 1 + N = A + N + 1 by omega, sum_Ico_succ_top (by omega)]
    rw [hg] at h2
    linarith

theorem sum_Ico_periods {g : ℕ → ℝ} {N : ℕ} (hg : ∀ r, g (r + N) = g r) (A q : ℕ) :
    ∑ r ∈ Ico A (A + q * N), g r = q * ∑ r ∈ range N, g r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show A + (q + 1) * N = A + q * N + N by ring,
      ← sum_Ico_consecutive _ (Nat.le_add_right A (q * N)) (Nat.le_add_right _ N), ih,
          sum_Ico_period hg]
    push_cast; ring

/-- **Periodic count.** For a nonnegative function of period `N`, the sum over any interval of
length `L` is `L/N` times the sum over a period, up to the sum over a period. -/
theorem abs_sum_Ico_sub_le {g : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (hg : ∀ r, g (r + N) = g r)
    (h0 : ∀ r, 0 ≤ g r) (A L : ℕ) :
    |∑ r ∈ Ico A (A + L), g r - L / N * ∑ r ∈ range N, g r| ≤ ∑ r ∈ range N, g r := by
  set S := ∑ r ∈ range N, g r
  obtain ⟨q, ρ, hρ, rfl⟩ : ∃ q ρ, ρ < N ∧ L = q * N + ρ :=
    ⟨L / N, L % N, Nat.mod_lt _ hN, (Nat.div_add_mod' L N).symm⟩
  have hsplit : ∑ r ∈ Ico A (A + (q * N + ρ)), g r =
      q * S + ∑ r ∈ Ico (A + q * N) (A + q * N + ρ), g r := by
    rw [← add_assoc, ← sum_Ico_consecutive _ (Nat.le_add_right A (q * N)) (Nat.le_add_right _ ρ),
      sum_Ico_periods hg]
  have hR0 : 0 ≤ ∑ r ∈ Ico (A + q * N) (A + q * N + ρ), g r := sum_nonneg fun r _ => h0 r
  have hRS : ∑ r ∈ Ico (A + q * N) (A + q * N + ρ), g r ≤ S := by
    rw [show S = ∑ r ∈ Ico (A + q * N) (A + q * N + N), g r from (sum_Ico_period hg _).symm]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun r _ _ => h0 r
  have hS0 : 0 ≤ S := sum_nonneg fun r _ => h0 r
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfrac : (0 : ℝ) ≤ ρ / N ∧ (ρ : ℝ) / N ≤ 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hρ.le)⟩
  have hL : ((q * N + ρ : ℕ) : ℝ) / N * S = q * S + ρ / N * S := by
    push_cast; field_simp
  rw [hsplit, hL, abs_le]
  constructor <;> nlinarith [hfrac.1, hfrac.2]

/-! ## One term: a fixed set of sieving primes -/

/-- The indicator that `r` lies in the base set `R₀` modulo `M`. -/
def base (M : ℕ) (R₀ : Finset ℕ) (r : ℕ) : ℝ := if r % M ∈ R₀ then 1 else 0

/-- The indicator that `r` lies in a forbidden class modulo `p`. -/
def bad (F : ℕ → Finset ℕ) (p r : ℕ) : ℝ := if r % p ∈ F p then 1 else 0

/-- The density `|F p| / p` of the forbidden classes. -/
noncomputable def density (F : ℕ → Finset ℕ) (p : ℕ) : ℝ := (F p).card / p

theorem base_nonneg (M : ℕ) (R₀ : Finset ℕ) (r : ℕ) : 0 ≤ base M R₀ r := by
  unfold base; split_ifs <;> norm_num

theorem bad_nonneg (F : ℕ → Finset ℕ) (p r : ℕ) : 0 ≤ bad F p r := by
  unfold bad; split_ifs <;> norm_num

theorem bad_le_one (F : ℕ → Finset ℕ) (p r : ℕ) : bad F p r ≤ 1 := by
  unfold bad; split_ifs <;> norm_num

/-- Hypotheses on the sieving primes: primes not dividing `M`, with forbidden classes in `[0, p)`.
-/
def Admissible (M : ℕ) (F : ℕ → Finset ℕ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, p.Prime ∧ ¬ p ∣ M ∧ F p ⊆ range p

/-- **One term.** The number of `r` in an interval of length `L` with `r mod M ∈ R₀` and
`r mod p ∈ F p` for every `p ∈ T` is `L (|R₀|/M) ∏ u_p`, up to `|R₀| ∏ |F p|`. -/
theorem abs_sum_term_sub_le {M : ℕ} (hM : 0 < M) {R₀ : Finset ℕ} (hR₀ : R₀ ⊆ range M)
    {F : ℕ → Finset ℕ} {T : Finset ℕ} (hT : Admissible M F T) (A L : ℕ) :
    |∑ r ∈ Ico A (A + L), base M R₀ r * ∏ p ∈ T, bad F p r -
        L * (R₀.card / M) * ∏ p ∈ T, density F p| ≤ R₀.card * ∏ p ∈ T, ((F p).card : ℝ) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ∏ p ∈ T, p := ⟨_, rfl⟩
  have hQ0 : Q ≠ 0 := hQdef ▸ prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hN : 0 < M * Q := Nat.mul_pos hM (Nat.pos_of_ne_zero hQ0)
  have hdvd : ∀ p ∈ T, p ∣ Q := fun p hp => hQdef ▸ Finset.dvd_prod_of_mem _ hp
  have hper : ∀ r, base M R₀ (r + M * Q) * ∏ p ∈ T, bad F p (r + M * Q) =
      base M R₀ r * ∏ p ∈ T, bad F p r := by
    intro r
    have hMN : (r + M * Q) % M = r % M := Nat.add_mul_mod_self_left r M Q
    have hpN : ∀ p ∈ T, (r + M * Q) % p = r % p := by
      intro p hp
      obtain ⟨k, hk⟩ := hdvd p hp
      rw [hk, show M * (p * k) = p * (M * k) by ring, Nat.add_mul_mod_self_left]
    unfold base bad
    rw [hMN, prod_congr rfl fun p hp => by rw [hpN p hp]]
  have hnn : ∀ r, 0 ≤ base M R₀ r * ∏ p ∈ T, bad F p r := fun r =>
    mul_nonneg (base_nonneg _ _ _) (prod_nonneg fun p _ => bad_nonneg _ _ _)
  have hcop : M.Coprime Q := by
    rw [hQdef]
    exact Nat.Coprime.prod_right fun p hp =>
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hT p hp).1).mpr (hT p hp).2.1)
  have h1 : ∀ r, base M R₀ r * ∏ p ∈ T, bad F p r =
      if r % M ∈ R₀ ∧ ∀ p ∈ T, (r % Q) % p ∈ F p then 1 else 0 := by
    intro r
    have hiff : (∀ p ∈ T, r % p ∈ F p) ↔ ∀ p ∈ T, (r % Q) % p ∈ F p :=
      forall₂_congr fun p hp => by rw [Nat.mod_mod_of_dvd _ (hdvd p hp)]
    unfold base bad
    rw [prod_boole]
    by_cases ha : r % M ∈ R₀
    · by_cases hb : ∀ p ∈ T, r % p ∈ F p
      · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hiff.mp hb⟩, one_mul]
      · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right fun h => hb (hiff.mpr h.2), mul_zero]
    · rw [ite_eq_right ha, zero_mul, ite_eq_right fun h => ha h.1]
  have hperiod : ∑ r ∈ range (M * Q), base M R₀ r * ∏ p ∈ T, bad F p r =
      R₀.card * ∏ p ∈ T, ((F p).card : ℝ) := by
    simp_rw [h1]
    rw [sum_boole]
    have h2 := card_filter_mod_mul hcop hM.ne' hQ0 (fun t => t ∈ R₀)
      (fun t => ∀ p ∈ T, t % p ∈ F p)
    rw [h2, filter_mem_eq_inter, inter_eq_right.mpr hR₀]
    have h3 := card_filter_mod_prod T id F (fun p hp => (hT p hp).1.ne_zero)
      (fun p hp => (hT p hp).2.2)
      (fun p hp p' hp' hne => (Nat.coprime_primes (hT p hp).1 (hT p' hp').1).mpr hne)
    simp only [id] at h3
    rw [hQdef, h3]
    push_cast
    rfl
  have key := abs_sum_Ico_sub_le hN hper hnn A L
  rw [hperiod] at key
  have hmain : (L : ℝ) / ((M * Q : ℕ) : ℝ) * (R₀.card * ∏ p ∈ T, ((F p).card : ℝ)) =
      L * (R₀.card / M) * ∏ p ∈ T, density F p := by
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hQr : (∏ p ∈ T, (p : ℝ)) ≠ 0 := by
      rw [prod_ne_zero_iff]; intro p hp; exact_mod_cast (hT p hp).1.ne_zero
    have hQc : ((Q : ℕ) : ℝ) = ∏ p ∈ T, (p : ℝ) := by rw [hQdef]; push_cast; rfl
    unfold density
    rw [prod_div_distrib, Nat.cast_mul, hQc]
    generalize (∏ p ∈ T, ((F p).card : ℝ)) = a
    generalize (∏ p ∈ T, (p : ℝ)) = b at hQr ⊢
    field_simp
  rw [hmain] at key
  exact key

/-! ## Several bands -/

section Bands

variable {nb : ℕ}

/-- The weight of band `j` at `r`: `Σ_{T ∈ 𝒯 j} c j T ∏_{p ∈ T} 1[r bad at p]`. -/
def Ψ (F : ℕ → Finset ℕ) (𝒯 : Fin nb → Finset (Finset ℕ)) (c : Fin nb → Finset ℕ → ℝ) (j : Fin nb)
    (r : ℕ) : ℝ :=
  ∑ T ∈ 𝒯 j, c j T * ∏ p ∈ T, bad F p r

/-- The model value of the weight of band `j`: each indicator replaced by its density. -/
noncomputable def ψ (F : ℕ → Finset ℕ) (𝒯 : Fin nb → Finset (Finset ℕ)) (c : Fin nb → Finset ℕ → ℝ)
    (j : Fin nb) : ℝ :=
  ∑ T ∈ 𝒯 j, c j T * ∏ p ∈ T, density F p

theorem prod_Ψ {S : Fin nb → Finset ℕ}
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (𝒯 : Fin nb → Finset (Finset ℕ))
    (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, T ⊆ S j) (c : Fin nb → Finset ℕ → ℝ) (w : ℕ → ℝ) :
    ∏ j, ∑ T ∈ 𝒯 j, c j T * ∏ p ∈ T, w p =
      ∑ f ∈ Fintype.piFinset 𝒯, (∏ j, c j (f j)) * ∏ p ∈ univ.biUnion f, w p := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [prod_mul_distrib, prod_biUnion]
  intro i _ j _ hij
  rw [Fintype.mem_piFinset] at hf
  exact (hS i j hij).mono (h𝒯 i _ (hf i)) (h𝒯 j _ (hf j))

/-- **Bands.** The sum over an interval of the product of the band weights is its model value, up to
`|R₀| ∏_j Σ_{T ∈ 𝒯 j} ∏_{p ∈ T} |F p|`. -/
theorem abs_sum_bands_sub_le {M : ℕ} (hM : 0 < M) {R₀ : Finset ℕ} (hR₀ : R₀ ⊆ range M)
    {F : ℕ → Finset ℕ} {S : Fin nb → Finset ℕ}
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hadm : Admissible M F (univ.biUnion S)) (𝒯 : Fin nb → Finset (Finset ℕ))
    (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, T ⊆ S j) (c : Fin nb → Finset ℕ → ℝ) (hc : ∀ j T, |c j T| ≤ 1)
    (A L : ℕ) :
    |∑ r ∈ Ico A (A + L), base M R₀ r * ∏ j, Ψ F 𝒯 c j r -
        L * (R₀.card / M) * ∏ j, ψ F 𝒯 c j| ≤
      R₀.card * ∏ j, ∑ T ∈ 𝒯 j, ∏ p ∈ T, ((F p).card : ℝ) := by
  have hsub : ∀ f ∈ Fintype.piFinset 𝒯, univ.biUnion f ⊆ univ.biUnion S := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    intro p hp
    simp only [mem_biUnion, mem_univ, true_and] at hp ⊢
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, h𝒯 j _ (hf j) hj⟩
  have hadm' : ∀ f ∈ Fintype.piFinset 𝒯, Admissible M F (univ.biUnion f) :=
    fun f hf p hp => hadm p (hsub f hf hp)
  have hC : ∀ f : (∀ j : Fin nb, Finset ℕ), |∏ j, c j (f j)| ≤ 1 := by
    intro f
    rw [abs_prod]
    exact prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => hc j (f j)
  simp only [Ψ, ψ]
  simp_rw [prod_Ψ hS 𝒯 h𝒯 c]
  have e1 : ∑ r ∈ Ico A (A + L), base M R₀ r * ∑ f ∈ Fintype.piFinset 𝒯,
      (∏ j, c j (f j)) * ∏ p ∈ univ.biUnion f, bad F p r =
      ∑ f ∈ Fintype.piFinset 𝒯, (∏ j, c j (f j)) *
        ∑ r ∈ Ico A (A + L), base M R₀ r * ∏ p ∈ univ.biUnion f, bad F p r := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun r _ => by ring
  have e2 : (L : ℝ) * (R₀.card / M) * ∑ f ∈ Fintype.piFinset 𝒯,
      (∏ j, c j (f j)) * ∏ p ∈ univ.biUnion f, density F p =
      ∑ f ∈ Fintype.piFinset 𝒯, (∏ j, c j (f j)) *
        (L * (R₀.card / M) * ∏ p ∈ univ.biUnion f, density F p) := by
    rw [mul_sum]; refine sum_congr rfl fun f _ => by ring
  rw [e1, e2, ← sum_sub_distrib]
  calc |∑ f ∈ Fintype.piFinset 𝒯, ((∏ j, c j (f j)) *
          ∑ r ∈ Ico A (A + L), base M R₀ r * ∏ p ∈ univ.biUnion f, bad F p r -
        (∏ j, c j (f j)) * (L * (R₀.card / M) * ∏ p ∈ univ.biUnion f, density F p))|
      ≤ ∑ f ∈ Fintype.piFinset 𝒯, |(∏ j, c j (f j)) *
          ∑ r ∈ Ico A (A + L), base M R₀ r * ∏ p ∈ univ.biUnion f, bad F p r -
        (∏ j, c j (f j)) * (L * (R₀.card / M) * ∏ p ∈ univ.biUnion f, density F p)| :=
            abs_sum_le_sum_abs
            _ _
    _ ≤ ∑ f ∈ Fintype.piFinset 𝒯, R₀.card * ∏ p ∈ univ.biUnion f, ((F p).card : ℝ) := by
      refine sum_le_sum fun f hf => ?_
      rw [← mul_sub, abs_mul]
      have h1 := abs_sum_term_sub_le hM hR₀ (hadm' f hf) A L
      have h2 : (0 : ℝ) ≤ R₀.card * ∏ p ∈ univ.biUnion f, ((F p).card : ℝ) := by positivity
      calc |∏ j, c j (f j)| * |∑ r ∈ Ico A (A + L), base M R₀ r * ∏ p ∈ univ.biUnion f, bad F p r -
              L * (R₀.card / M) * ∏ p ∈ univ.biUnion f, density F p|
          ≤ 1 * (R₀.card * ∏ p ∈ univ.biUnion f, ((F p).card : ℝ)) :=
            mul_le_mul (hC f) h1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = R₀.card * ∏ j, ∑ T ∈ 𝒯 j, ∏ p ∈ T, ((F p).card : ℝ) := by
      rw [← mul_sum]
      congr 1
      have := prod_Ψ hS 𝒯 h𝒯 (fun _ _ => 1) (fun p => ((F p).card : ℝ))
      simp only [one_mul, prod_const_one] at this
      exact this.symm

end Bands

/-! ## Truncated inclusion–exclusion -/

section Bonferroni

/-- The truncated inclusion–exclusion sum `P_l(S) = Σ_{T ⊆ S, |T| ≤ l} (-1)^|T| ∏_{p ∈ T} w p`. -/
def trunc (l : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, if T.card ≤ l then (-1) ^ T.card * ∏ p ∈ T, w p else 0

/-- The elementary symmetric sum `e_m(S) = Σ_{T ⊆ S, |T| = m} ∏_{p ∈ T} w p`. -/
def esym (m : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, if T.card = m then ∏ p ∈ T, w p else 0

theorem trunc_empty (l : ℕ) (w : ℕ → ℝ) : trunc l ∅ w = 1 := by simp [trunc]

theorem trunc_zero (S : Finset ℕ) (w : ℕ → ℝ) : trunc 0 S w = 1 := by
  unfold trunc
  rw [sum_eq_single ∅ (fun T _ hT => by simp [Finset.card_eq_zero, hT]) (by simp)]
  simp

theorem trunc_insert {q : ℕ} {S : Finset ℕ} (hq : q ∉ S) (l : ℕ) (w : ℕ → ℝ) :
    trunc (l + 1) (insert q S) w = trunc (l + 1) S w - w q * trunc l S w := by
  unfold trunc
  rw [sum_powerset_insert hq, sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hqT : q ∉ T := fun h => hq (mem_powerset.mp hT h)
  rw [card_insert_of_notMem hqT, prod_insert hqT]
  by_cases h : T.card ≤ l
  · rw [ite_eq_left (by omega : T.card + 1 ≤ l + 1), ite_eq_left h]; ring
  · rw [ite_eq_right (by omega : ¬ T.card + 1 ≤ l + 1), ite_eq_right h]; ring

theorem esym_zero (S : Finset ℕ) (w : ℕ → ℝ) : esym 0 S w = 1 := by
  unfold esym
  rw [sum_eq_single ∅ (fun T _ hT => by simp [Finset.card_eq_zero, hT]) (by simp)]
  simp

theorem esym_empty (m : ℕ) (w : ℕ → ℝ) : esym (m + 1) ∅ w = 0 := by simp [esym]

theorem esym_insert {q : ℕ} {S : Finset ℕ} (hq : q ∉ S) (m : ℕ) (w : ℕ → ℝ) :
    esym (m + 1) (insert q S) w = esym (m + 1) S w + w q * esym m S w := by
  unfold esym
  rw [sum_powerset_insert hq, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hqT : q ∉ T := fun h => hq (mem_powerset.mp hT h)
  rw [card_insert_of_notMem hqT, prod_insert hqT]
  by_cases h : T.card = m
  · rw [ite_eq_left (by omega : T.card + 1 = m + 1), ite_eq_left h]
  · rw [ite_eq_right (by omega : ¬ T.card + 1 = m + 1), ite_eq_right h, mul_zero]

theorem trunc_succ (l : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    trunc (l + 1) S w = trunc l S w + (-1) ^ (l + 1) * esym (l + 1) S w := by
  unfold trunc esym
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases h1 : T.card ≤ l
  · rw [ite_eq_left (by omega : T.card ≤ l + 1), ite_eq_left h1, ite_eq_right
      (by omega : T.card ≠ l + 1)]
    ring
  · by_cases h2 : T.card = l + 1
    · rw [ite_eq_left (by omega : T.card ≤ l + 1), ite_eq_right h1, ite_eq_left h2, h2]; ring
    · rw [ite_eq_right (by omega : ¬ T.card ≤ l + 1), ite_eq_right h1, ite_eq_right h2]; ring

/-- **Bonferroni.** For weights in `[0, 1]`, the truncation at an even level is at least
`∏ (1 - w)`, and at an odd level at most. -/
theorem trunc_bonferroni (S : Finset ℕ) (w : ℕ → ℝ) (h0 : ∀ p ∈ S, 0 ≤ w p)
    (h1 : ∀ p ∈ S, w p ≤ 1) :
    ∀ l, (Even l → ∏ p ∈ S, (1 - w p) ≤ trunc l S w) ∧
      (Odd l → trunc l S w ≤ ∏ p ∈ S, (1 - w p)) := by
  induction S using Finset.induction_on with
  | empty => intro l; simp [trunc_empty]
  | @insert q S hq ih =>
    have h0' : ∀ p ∈ S, 0 ≤ w p := fun p hp => h0 p (mem_insert_of_mem hp)
    have h1' : ∀ p ∈ S, w p ≤ 1 := fun p hp => h1 p (mem_insert_of_mem hp)
    have hq0 := h0 q (mem_insert_self q S)
    have hq1 := h1 q (mem_insert_self q S)
    have ih' := ih h0' h1'
    have hV0 : 0 ≤ ∏ p ∈ S, (1 - w p) := prod_nonneg fun p hp => by linarith [h1' p hp]
    have hV1 : ∏ p ∈ S, (1 - w p) ≤ 1 :=
      prod_le_one₀ (fun p hp => by linarith [h1' p hp]) fun p hp => by linarith [h0' p hp]
    intro l
    rw [prod_insert hq]
    rcases l with _ | l
    · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [trunc_zero]
      nlinarith
    · rw [trunc_insert hq]
      constructor
      · intro he
        have h1 := (ih' (l + 1)).1 he
        have h2 := (ih' l).2 (by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
        nlinarith
      · intro ho
        have h1 := (ih' (l + 1)).2 ho
        have h2 := (ih' l).1 (by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩)
        nlinarith

/-- At an even level `l`, the truncation exceeds `∏ (1 - w)` by at most `e_{l+1}`. -/
theorem trunc_sub_le_esym {S : Finset ℕ} {w : ℕ → ℝ} (h0 : ∀ p ∈ S, 0 ≤ w p)
    (h1 : ∀ p ∈ S, w p ≤ 1) {l : ℕ} (hl : Even l) :
    trunc l S w - ∏ p ∈ S, (1 - w p) ≤ esym (l + 1) S w := by
  have := (trunc_bonferroni S w h0 h1 (l + 1)).2 (Even.add_one hl)
  have hneg : ((-1 : ℝ) ^ (l + 1)) = -1 := by rw [pow_succ, Even.neg_one_pow hl]; ring
  rw [trunc_succ, hneg] at this
  linarith

theorem esym_nonneg {S : Finset ℕ} {w : ℕ → ℝ} (h0 : ∀ p ∈ S, 0 ≤ w p) (m : ℕ) :
    0 ≤ esym m S w := by
  unfold esym
  refine sum_nonneg fun T hT => ?_
  split_ifs
  · exact prod_nonneg fun p hp => h0 p (mem_powerset.mp hT hp)
  · exact le_rfl

theorem add_pow_ge (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (m : ℕ) :
    s ^ (m + 1) + (m + 1) * v * s ^ m ≤ (s + v) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : 0 ≤ s ^ m := pow_nonneg hs m
    have hsv : s ≤ s + v := by linarith
    calc s ^ (m + 1 + 1) + ((m + 1 : ℕ) + 1) * v * s ^ (m + 1)
        = s * (s ^ (m + 1) + (m + 1) * v * s ^ m) + v * s ^ (m + 1) := by push_cast; ring
      _ ≤ (s + v) * (s + v) ^ (m + 1) := by
          have h3 : v * s ^ (m + 1) ≤ v * (s + v) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsv _) hv
          have h4 : s * (s ^ (m + 1) + (m + 1) * v * s ^ m) ≤ s * (s + v) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left ih hs
          nlinarith
      _ = (s + v) ^ (m + 1 + 1) := by ring

/-- `e_m(S) ≤ (Σ_{p ∈ S} w p)^m / m!` for nonnegative weights. -/
theorem esym_le {S : Finset ℕ} {w : ℕ → ℝ} (h0 : ∀ p ∈ S, 0 ≤ w p) :
    ∀ m, esym m S w ≤ (∑ p ∈ S, w p) ^ m / m.factorial := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    rcases m with _ | m
    · simp [esym_zero]
    · rw [esym_empty]; simp
  | @insert q S hq ih =>
    have h0' : ∀ p ∈ S, 0 ≤ w p := fun p hp => h0 p (mem_insert_of_mem hp)
    have hq0 := h0 q (mem_insert_self q S)
    intro m
    rcases m with _ | m
    · simp [esym_zero]
    · rw [esym_insert hq, sum_insert hq]
      have hs : 0 ≤ ∑ p ∈ S, w p := sum_nonneg h0'
      have e1 := ih h0' (m + 1)
      have e2 := ih h0' m
      have hfac : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hf0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      have key := add_pow_ge (∑ p ∈ S, w p) (w q) hs hq0 m
      rw [hfac] at e1 ⊢
      rw [add_comm (w q)]
      calc esym (m + 1) S w + w q * esym m S w
          ≤ (∑ p ∈ S, w p) ^ (m + 1) / ((m + 1) * m.factorial) +
              w q * ((∑ p ∈ S, w p) ^ m / m.factorial) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 hq0)
        _ = ((∑ p ∈ S, w p) ^ (m + 1) + (m + 1) * w q * (∑ p ∈ S, w p) ^ m) /
              ((m + 1) * m.factorial) := by field_simp
        _ ≤ (∑ p ∈ S, w p + w q) ^ (m + 1) / ((m + 1) * m.factorial) :=
            div_le_div_of_nonneg_right key (by positivity)

end Bonferroni

/-! ## The survivor bound -/

section Survivors

/-- A product of truncations is within `Σ_j E_j ∏_{i ≠ j} U_i` above the product of indicators. -/
theorem prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (I U E : ι → ℝ)
    (hI : ∀ j ∈ s, 0 ≤ I j) (hIU : ∀ j ∈ s, I j ≤ U j) (hUE : ∀ j ∈ s, U j - I j ≤ E j) :
    0 ≤ ∏ j ∈ s, U j - ∏ j ∈ s, I j ∧
      ∏ j ∈ s, U j - ∏ j ∈ s, I j ≤ ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨d0, d1⟩ := ih (fun j hj => hI j (mem_insert_of_mem hj))
      (fun j hj => hIU j (mem_insert_of_mem hj)) (fun j hj => hUE j (mem_insert_of_mem hj))
    have hIa := hI a (mem_insert_self a s)
    have hIUa := hIU a (mem_insert_self a s)
    have hUEa := hUE a (mem_insert_self a s)
    have hU0 : 0 ≤ ∏ j ∈ s, U j :=
      prod_nonneg fun j hj => (hI j (mem_insert_of_mem hj)).trans (hIU j (mem_insert_of_mem hj))
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hrest : ∑ j ∈ s, E j * ∏ i ∈ (insert a s).erase j, U i =
        U a * ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [erase_insert_of_ne hja.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [hrest]
    have e : U a * ∏ j ∈ s, U j - I a * ∏ j ∈ s, I j =
        (U a - I a) * ∏ j ∈ s, U j + I a * (∏ j ∈ s, U j - ∏ j ∈ s, I j) := by ring
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) hU0) (mul_nonneg hIa d0)
    · have h1 : (U a - I a) * ∏ j ∈ s, U j ≤ E a * ∏ j ∈ s, U j := mul_le_mul_of_nonneg_right hUEa
        hU0
      have h2 : I a * (∏ j ∈ s, U j - ∏ j ∈ s, I j) ≤ U a * ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i :=
        mul_le_mul hIUa d1 d0 (hIa.trans hIUa)
      linarith

variable {nb : ℕ}

/-- The subsets of band `j` used by the weights: at most `l j + 1` primes. -/
def fam (S : Fin nb → Finset ℕ) (l : Fin nb → ℕ) (j : Fin nb) : Finset (Finset ℕ) :=
  (S j).powerset.filter fun T => T.card ≤ l j + 1

/-- Coefficients of the truncation. -/
def cU (l : Fin nb → ℕ) (j : Fin nb) (T : Finset ℕ) : ℝ := if T.card ≤ l j then (-1) ^ T.card else 0

/-- Coefficients of the error term. -/
def cE (l : Fin nb → ℕ) (j : Fin nb) (T : Finset ℕ) : ℝ := if T.card = l j + 1 then 1 else 0

theorem abs_cU_le (l : Fin nb → ℕ) (j : Fin nb) (T : Finset ℕ) : |cU l j T| ≤ 1 := by
  unfold cU; split_ifs <;> simp

theorem abs_cE_le (l : Fin nb → ℕ) (j : Fin nb) (T : Finset ℕ) : |cE l j T| ≤ 1 := by
  unfold cE; split_ifs <;> simp

theorem sum_fam_cU (S : Fin nb → Finset ℕ) (l : Fin nb → ℕ) (j : Fin nb) (w : ℕ → ℝ) :
    ∑ T ∈ fam S l j, cU l j T * ∏ p ∈ T, w p = trunc (l j) (S j) w := by
  unfold fam trunc cU
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T.card ≤ l j
  · rw [ite_eq_left (by omega : T.card ≤ l j + 1), ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]; split_ifs <;> rfl

theorem sum_fam_cE (S : Fin nb → Finset ℕ) (l : Fin nb → ℕ) (j : Fin nb) (w : ℕ → ℝ) :
    ∑ T ∈ fam S l j, cE l j T * ∏ p ∈ T, w p = esym (l j + 1) (S j) w := by
  unfold fam esym cE
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T.card = l j + 1
  · rw [ite_eq_left (by omega : T.card ≤ l j + 1), ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]; split_ifs <;> rfl

theorem fam_subset (S : Fin nb → Finset ℕ) (l : Fin nb → ℕ) (j : Fin nb) :
    ∀ T ∈ fam S l j, T ⊆ S j := fun _ hT => mem_powerset.mp (mem_filter.mp hT).1

/-- **Survivors.** If the model main term exceeds `(nb + 1)` times the error bound, some `r` in the
interval lies in the base set and avoids every forbidden class. -/
theorem exists_survivor {M : ℕ} (hM : 0 < M) {R₀ : Finset ℕ} (hR₀ : R₀ ⊆ range M)
    {F : ℕ → Finset ℕ} {S : Fin nb → Finset ℕ} (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hadm : Admissible M F (univ.biUnion S)) (l : Fin nb → ℕ) (hl : ∀ j, Even (l j)) (A L : ℕ)
    (h : (nb + 1) * (R₀.card * ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ)) <
      L * (R₀.card / M) * (∏ j, trunc (l j) (S j) (density F) -
        ∑ j, esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i) (density F)))
            :
    ∃ r ∈ Ico A (A + L), r % M ∈ R₀ ∧ ∀ j, ∀ p ∈ S j, r % p ∉ F p := by
  set Err := R₀.card * ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ)
  set K : ℝ := L * (R₀.card / M)
  have hbad01 : ∀ r j, ∀ p ∈ S j, 0 ≤ bad F p r ∧ bad F p r ≤ 1 :=
    fun r j p _ => ⟨bad_nonneg _ _ _, bad_le_one _ _ _⟩
  -- pointwise
  have hpt : ∀ r, ∏ j, trunc (l j) (S j) (fun p => bad F p r) -
      ∑ j, esym (l j + 1) (S j) (fun p => bad F p r) *
        ∏ i ∈ univ.erase j, trunc (l i) (S i) (fun p => bad F p r) ≤
      ∏ j, ∏ p ∈ S j, (1 - bad F p r) := by
    intro r
    have := (prod_sub_prod_le univ (fun j => ∏ p ∈ S j, (1 - bad F p r))
      (fun j => trunc (l j) (S j) (fun p => bad F p r))
      (fun j => esym (l j + 1) (S j) (fun p => bad F p r))
      (fun j _ => prod_nonneg fun p hp => by linarith [(hbad01 r j p hp).2])
      (fun j _ => (trunc_bonferroni (S j) _ (fun p hp => (hbad01 r j p hp).1)
        (fun p hp => (hbad01 r j p hp).2) (l j)).1 (hl j))
      (fun j _ => trunc_sub_le_esym (fun p hp => (hbad01 r j p hp).1)
        (fun p hp => (hbad01 r j p hp).2) (hl j))).2
    linarith
  -- the band sums
  have hfam := fam_subset S l
  have hU := abs_sum_bands_sub_le hM hR₀ hS hadm (fam S l) hfam (cU l) (abs_cU_le l) A L
  simp only [Ψ, ψ, sum_fam_cU] at hU
  change |_ - K * _| ≤ Err at hU
  have hE : ∀ j, |∑ r ∈ Ico A (A + L), base M R₀ r *
      (esym (l j + 1) (S j) (fun p => bad F p r) *
        ∏ i ∈ univ.erase j, trunc (l i) (S i) (fun p => bad F p r)) -
      K * (esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i) (density F))| ≤
          Err := by
    intro j
    let c : Fin nb → Finset ℕ → ℝ := fun i => if i = j then cE l i else cU l i
    have hc : ∀ i T, |c i T| ≤ 1 := by
      intro i T; simp only [c]; split_ifs
      · exact abs_cE_le l i T
      · exact abs_cU_le l i T
    have key := abs_sum_bands_sub_le hM hR₀ hS hadm (fam S l) hfam c hc A L
    have hw : ∀ w : ℕ → ℝ, ∏ i, ∑ T ∈ fam S l i, c i T * ∏ p ∈ T, w p =
        esym (l j + 1) (S j) w * ∏ i ∈ univ.erase j, trunc (l i) (S i) w := by
      intro w
      rw [← mul_prod_erase univ _ (mem_univ j)]
      congr 1
      · simp only [c, ite_true]; exact sum_fam_cE S l j w
      · refine prod_congr rfl fun i hi => ?_
        simp only [c, ite_eq_right (ne_of_mem_erase hi)]
        exact sum_fam_cU S l i w
    simp only [Ψ, ψ, hw] at key
    exact key
  -- assemble
  by_contra hno
  push Not at hno
  have hzero : ∀ r ∈ Ico A (A + L), base M R₀ r * ∏ j, ∏ p ∈ S j, (1 - bad F p r) = 0 := by
    intro r hr
    unfold base
    by_cases hb : r % M ∈ R₀
    · obtain ⟨j, p, hp, hpF⟩ := hno r hr hb
      rw [ite_eq_left hb, one_mul]
      refine prod_eq_zero (mem_univ j) (prod_eq_zero hp ?_)
      unfold bad; rw [ite_eq_left (by simpa using hpF)]; ring
    · rw [ite_eq_right hb, zero_mul]
  have hsum0 : ∑ r ∈ Ico A (A + L), base M R₀ r * ∏ j, ∏ p ∈ S j, (1 - bad F p r) = 0 :=
    sum_eq_zero hzero
  have hlow : ∑ r ∈ Ico A (A + L), base M R₀ r * (∏ j, trunc (l j) (S j) (fun p => bad F p r) -
      ∑ j, esym (l j + 1) (S j) (fun p => bad F p r) *
        ∏ i ∈ univ.erase j, trunc (l i) (S i) (fun p => bad F p r)) ≤ 0 := by
    rw [← hsum0]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpt r) (base_nonneg _ _ _)
  have hsplit : ∑ r ∈ Ico A (A + L), base M R₀ r * (∏ j, trunc (l j) (S j) (fun p => bad F p r) -
      ∑ j, esym (l j + 1) (S j) (fun p => bad F p r) *
        ∏ i ∈ univ.erase j, trunc (l i) (S i) (fun p => bad F p r)) =
      ∑ r ∈ Ico A (A + L), base M R₀ r * ∏ j, trunc (l j) (S j) (fun p => bad F p r) -
      ∑ j, ∑ r ∈ Ico A (A + L), base M R₀ r * (esym (l j + 1) (S j) (fun p => bad F p r) *
        ∏ i ∈ univ.erase j, trunc (l i) (S i) (fun p => bad F p r)) := by
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sub, mul_sum]
  rw [hsplit] at hlow
  have hU' := (abs_le.mp hU).1
  have hEsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin nb))) => (abs_le.mp (hE j)).2
  rw [sum_sub_distrib] at hEsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hEsum
  have hmodel : K * (∏ j, trunc (l j) (S j) (density F) -
      ∑ j, esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i) (density F)) =
      K * ∏ j, trunc (l j) (S j) (density F) -
      ∑ j, K * (esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i)
          (density F)) := by
    rw [mul_sub, mul_sum]
  rw [hmodel] at h
  linarith

end Survivors

end TauDepthOne.Sieve
