/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Sieve.Band

/-!
# Numerical bounds for the band sieve

The model main term, Chebyshev's bound on a band, the truncation levels and the size of the error
terms.
-/

open Finset

namespace TauDepthOne.Sieve

/-! ## The model main term -/

/-- If each truncation is at least `V j > 0` and each `e j ≤ ε j V j` with `Σ ε ≤ 1/2`, the model
main term is at least `∏ V / 2`. -/
theorem model_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (P V e ε : ι → ℝ)
    (hV : ∀ j, 0 < V j ∧ V j ≤ P j) (he : ∀ j, 0 ≤ e j ∧ e j ≤ ε j * V j)
    (hε : ∑ j, ε j ≤ 1 / 2) :
    (∏ j, V j) / 2 ≤ ∏ j, P j - ∑ j, e j * ∏ i ∈ univ.erase j, P i := by
  have hP0 : ∀ j, 0 ≤ P j := fun j => (hV j).1.le.trans (hV j).2
  have hε0 : ∀ j, 0 ≤ ε j := fun j => by
    have h1 := (he j).2; have h2 := (hV j).1
    by_contra h; push Not at h
    have : ε j * V j < 0 := mul_neg_of_neg_of_pos h h2
    linarith [(he j).1]
  have hterm : ∀ j, e j * ∏ i ∈ univ.erase j, P i ≤ ε j * ∏ i, P i := by
    intro j
    rw [← mul_prod_erase univ P (mem_univ j), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hP0 i)
    calc e j ≤ ε j * V j := (he j).2
      _ ≤ ε j * P j := mul_le_mul_of_nonneg_left (hV j).2 (hε0 j)
  have hsum : ∑ j, e j * ∏ i ∈ univ.erase j, P i ≤ (∑ j, ε j) * ∏ i, P i := by
    rw [sum_mul]; exact sum_le_sum fun j _ => hterm j
  have hVP : ∏ j, V j ≤ ∏ j, P j := prod_le_prod₀ (fun j _ => (hV j).1.le) fun j _ => (hV j).2
  have hP : 0 ≤ ∏ j, P j := prod_nonneg fun j _ => hP0 j
  nlinarith

/-- `exp (-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have h5 : Real.exp (-2 * x) * (1 + 2 * x) ≤ 1 := by nlinarith
  nlinarith

theorem exp_neg_two_sum_le_prod (S : Finset ℕ) (w : ℕ → ℝ) (h0 : ∀ p ∈ S, 0 ≤ w p)
    (h1 : ∀ p ∈ S, w p ≤ 1 / 2) : Real.exp (-2 * ∑ p ∈ S, w p) ≤ ∏ p ∈ S, (1 - w p) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => exp_neg_two_mul_le (h0 p hp)
      (h1 p hp)

/-! ## Chebyshev's bound on a band -/

/-- The primes in `(2^m, 2^(m+1)]`. -/
def dyadic (m : ℕ) : Finset ℕ := (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime

theorem card_dyadic_mul_le (m : ℕ) : (dyadic m).card * m ≤ 4 * 2 ^ m := by
  have hsub : dyadic m ⊆ (range (2 ^ (m + 1) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [dyadic, mem_filter, mem_Ioc] at hp
    simp only [mem_filter, mem_range]
    exact ⟨by omega, hp.2⟩
  have hprod : ∏ p ∈ dyadic m, p ≤ 4 ^ 2 ^ (m + 1) := by
    calc ∏ p ∈ dyadic m, p ≤ ∏ p ∈ (range (2 ^ (m + 1) + 1)).filter Nat.Prime, p :=
          prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
            (Nat.Prime.one_lt (mem_filter.mp hp).2).le
      _ = primorial (2 ^ (m + 1)) := rfl
      _ ≤ 4 ^ 2 ^ (m + 1) := primorial_le_four_pow _
  have hlow : (2 ^ m) ^ (dyadic m).card ≤ ∏ p ∈ dyadic m, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => by
      simp only [dyadic, mem_filter, mem_Ioc] at hp; omega
  have : 2 ^ (m * (dyadic m).card) ≤ 2 ^ (4 * 2 ^ m) := by
    calc 2 ^ (m * (dyadic m).card) = (2 ^ m) ^ (dyadic m).card := by rw [pow_mul]
      _ ≤ 4 ^ 2 ^ (m + 1) := hlow.trans hprod
      _ = 2 ^ (4 * 2 ^ m) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]; ring_nf
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  linarith [Nat.mul_comm m (dyadic m).card]

theorem sum_inv_dyadic_le {m : ℕ} (hm : 1 ≤ m) : ∑ p ∈ dyadic m, (1 : ℝ) / p ≤ 4 / m := by
  have hle : ∀ p ∈ dyadic m, (1 : ℝ) / p ≤ 1 / 2 ^ m := by
    intro p hp
    simp only [dyadic, mem_filter, mem_Ioc] at hp
    have : ((2 : ℕ) ^ m : ℝ) ≤ p := by exact_mod_cast hp.1.1.le
    exact one_div_le_one_div_of_le (by positivity) (by simpa using this)
  calc ∑ p ∈ dyadic m, (1 : ℝ) / p ≤ ∑ p ∈ dyadic m, (1 : ℝ) / 2 ^ m := sum_le_sum hle
    _ = (dyadic m).card / 2 ^ m := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / m := by
      have h := card_dyadic_mul_le m
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) hm']
      have : ((dyadic m).card : ℝ) * m ≤ 4 * 2 ^ m := by exact_mod_cast h
      linarith

theorem dyadic_disjoint {m m' : ℕ} (h : m ≠ m') : Disjoint (dyadic m) (dyadic m') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [dyadic, mem_filter, mem_Ioc] at hp hp'
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : 2 ^ (m + 1) ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2 ^ (m' + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
    omega

/-- The primes in the band `(2^(2^(t-1)), 2^(2^t)]`. -/
def band (t : ℕ) : Finset ℕ := (Ioc (2 ^ 2 ^ (t - 1)) (2 ^ 2 ^ t)).filter Nat.Prime

theorem band_subset (t : ℕ) : band t ⊆ (Ico (2 ^ (t - 1)) (2 ^ t)).biUnion dyadic := by
  intro p hp
  simp only [band, mem_filter, mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  have hb : 1 ≤ 2 ^ 2 ^ (t - 1) := Nat.one_le_two_pow
  simp only [mem_biUnion, mem_Ico, dyadic, mem_filter, mem_Ioc]
  refine ⟨Nat.log 2 (p - 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩, hpr⟩
  · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  · exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  · have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega); omega
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega

/-- **Chebyshev.** `Σ 1/p ≤ 4` over any band `t ≥ 1`. -/
theorem sum_inv_band_le {t : ℕ} (ht : 1 ≤ t) : ∑ p ∈ band t, (1 : ℝ) / p ≤ 4 := by
  have hsub := band_subset t
  calc ∑ p ∈ band t, (1 : ℝ) / p ≤ ∑ p ∈ (Ico (2 ^ (t - 1)) (2 ^ t)).biUnion dyadic, (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = ∑ m ∈ Ico (2 ^ (t - 1)) (2 ^ t), ∑ p ∈ dyadic m, (1 : ℝ) / p :=
        sum_biUnion fun m _ m' _ h => dyadic_disjoint h
    _ ≤ ∑ m ∈ Ico (2 ^ (t - 1)) (2 ^ t), (4 : ℝ) / 2 ^ (t - 1) := by
        refine sum_le_sum fun m hm => ?_
        rw [mem_Ico] at hm
        have hm1 : 1 ≤ m := le_trans (Nat.one_le_two_pow) hm.1
        refine (sum_inv_dyadic_le hm1).trans ?_
        have : ((2 : ℕ) ^ (t - 1) : ℝ) ≤ m := by exact_mod_cast hm.1
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by simpa using this)
    _ = 4 := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h : 2 ^ t - 2 ^ (t - 1) = 2 ^ (t - 1) := by
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          simp [pow_succ]; omega
        rw [h]; push_cast; field_simp

/-! ## The truncation levels -/

/-- For `a > 0` there is an even `L ≥ 2a` with `exp (2a) a^(L+1)/(L+1)! ≤ 1/8`. -/
theorem exists_level (a : ℝ) (ha : 0 < a) :
    ∃ L : ℕ, Even L ∧ 2 * a ≤ L ∧ Real.exp (2 * a) * a ^ (L + 1) / (L + 1).factorial ≤ 1 / 8 := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop a
  have hev : ∀ᶠ n : ℕ in Filter.atTop, a ^ n / n.factorial ≤ 1 / (8 * Real.exp (2 * a)) :=
    ht.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * a)
  refine ⟨2 * (N + K), even_two_mul _, ?_, ?_⟩
  · push_cast; linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  · have h := hN (2 * (N + K) + 1) (by omega)
    have hE : 0 < Real.exp (2 * a) := Real.exp_pos _
    rw [mul_div_assoc]
    calc Real.exp (2 * a) * (a ^ (2 * (N + K) + 1) / (2 * (N + K) + 1).factorial)
        ≤ Real.exp (2 * a) * (1 / (8 * Real.exp (2 * a))) := mul_le_mul_of_nonneg_left h hE.le
      _ = 1 / 8 := by field_simp

/-- Two steps up from a level `L ≥ 2a` at least halve the term. -/
theorem term_step {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 2 * a ≤ n) :
    a ^ (n + 3) / (n + 3).factorial ≤ (1 / 2) * (a ^ (n + 1) / (n + 1).factorial) := by
  have hf : ((n + 3).factorial : ℝ) = (n + 3) * (n + 2) * (n + 1).factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [hf, pow_add a (n + 1) 2]
  have hf0 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq : a ^ 2 ≤ (1 / 2) * ((n + 3) * (n + 2)) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : a ^ (n + 1) * a ^ 2 ≤ a ^ (n + 1) * ((1 / 2) * ((n + 3) * (n + 2))) :=
    mul_le_mul_of_nonneg_left hq (pow_nonneg ha _)
  calc a ^ (n + 1) * a ^ 2 ≤ a ^ (n + 1) * ((1 / 2) * ((n + 3) * (n + 2))) := this
    _ = 1 / 2 * (a ^ (n + 1) / (n + 1).factorial) * ((n + 3) * (n + 2) * (n + 1).factorial) := by
        field_simp

/-- Along the levels `L + 2i` the terms decay geometrically. -/
theorem term_geom {a : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : 2 * a ≤ L) (i : ℕ) :
    a ^ (L + 2 * i + 1) / (L + 2 * i + 1).factorial ≤ (1 / 2) ^ i *
        (a ^ (L + 1) / (L + 1).factorial) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := term_step ha (n := L + 2 * i) (by push_cast; linarith
        [show (0 : ℝ) ≤ i from i.cast_nonneg])
    rw [show L + 2 * (i + 1) + 1 = L + 2 * i + 3 by ring, pow_succ]
    calc a ^ (L + 2 * i + 3) / (L + 2 * i + 3).factorial
        ≤ 1 / 2 * (a ^ (L + 2 * i + 1) / (L + 2 * i + 1).factorial) := h
      _ ≤ 1 / 2 * ((1 / 2) ^ i * (a ^ (L + 1) / (L + 1).factorial)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2) ^ i * (1 / 2) * (a ^ (L + 1) / (L + 1).factorial) := by ring

theorem sum_geom_le (N : ℕ) : ∑ i ∈ range N, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
  rw [this]
  have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

/-! ## Sizes -/

theorem card_powerset_le_le (S : Finset ℕ) (L : ℕ) :
    ((S.powerset).filter fun T => T.card ≤ L).card ≤ (S.card + 1) ^ L := by
  have h1 : ((S.powerset).filter fun T => T.card ≤ L) =
      (range (L + 1)).biUnion fun i => S.powersetCard i := by
    ext T
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨T.card, by omega, h1, rfl⟩
    · rintro ⟨i, hi, h1, rfl⟩; exact ⟨h1, by omega⟩
  rw [h1]
  calc ((range (L + 1)).biUnion fun i => S.powersetCard i).card
      ≤ ∑ i ∈ range (L + 1), (S.powersetCard i).card := card_biUnion_le
    _ = ∑ i ∈ range (L + 1), S.card.choose i := by simp
    _ ≤ ∑ i ∈ range (L + 1), L.choose i * S.card ^ i := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        calc S.card.choose i ≤ S.card ^ i := Nat.choose_le_pow _ _
          _ ≤ L.choose i * S.card ^ i :=
            Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
    _ = (S.card + 1) ^ L := by
        rw [add_pow]; refine sum_congr rfl fun i _ => by rw
            [one_pow, mul_one, Nat.cast_id, mul_comm]

/-- The error factor of one band: `Σ_{T ⊆ S, |T| ≤ L} ∏_{p ∈ T} |F p| ≤ z^(3L)` when `S ⊆ [1, z]`,
`z ≥ 2` and `|F p| ≤ p`. -/
theorem sum_fam_le (S : Finset ℕ) (F : ℕ → Finset ℕ) {z L : ℕ} (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ z) (hF : ∀ p ∈ S, (F p).card ≤ p) :
    ∑ T ∈ (S.powerset).filter (fun T => T.card ≤ L), ∏ p ∈ T, ((F p).card : ℝ) ≤ (z : ℝ) ^ (3 * L)
        := by
  have hcard : S.card ≤ z := by
    calc S.card ≤ (Icc 1 z).card := card_le_card fun p hp => by
          rw [mem_Icc]; exact hS p hp
      _ = z := by simp
  have hterm : ∀ T ∈ (S.powerset).filter (fun T => T.card ≤ L),
      ∏ p ∈ T, ((F p).card : ℝ) ≤ (z : ℝ) ^ L := by
    intro T hT
    simp only [mem_filter, mem_powerset] at hT
    calc ∏ p ∈ T, ((F p).card : ℝ) ≤ ∏ _p ∈ T, (z : ℝ) :=
          prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => by
            exact_mod_cast (hF p (hT.1 hp)).trans (hS p (hT.1 hp)).2
      _ = (z : ℝ) ^ T.card := prod_const _
      _ ≤ (z : ℝ) ^ L := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) hT.2
  calc ∑ T ∈ (S.powerset).filter (fun T => T.card ≤ L), ∏ p ∈ T, ((F p).card : ℝ)
      ≤ ∑ T ∈ (S.powerset).filter (fun T => T.card ≤ L), (z : ℝ) ^ L := sum_le_sum hterm
    _ = ((S.powerset).filter fun T => T.card ≤ L).card * (z : ℝ) ^ L := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((z : ℝ) + 1) ^ L * (z : ℝ) ^ L := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_powerset_le_le S L
        have h2 : ((S.card + 1) ^ L : ℕ) ≤ (z + 1) ^ L := Nat.pow_le_pow_left (by omega) L
        exact_mod_cast this.trans h2
    _ ≤ ((z : ℝ) ^ 2) ^ L * (z : ℝ) ^ L := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ L) (by positivity)
        have : (2 : ℝ) ≤ z := by exact_mod_cast hz
        nlinarith
    _ = (z : ℝ) ^ (3 * L) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- `Σ_{j < N} 2^(N-1-j) (c + 2j) + c + 2N + 2 = 2^N (c + 2)`. -/
theorem level_sum (c N : ℕ) :
    ∑ j ∈ range N, 2 ^ (N - 1 - j) * (c + 2 * j) + (c + 2 * N + 2) = 2 ^ N * (c + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h : ∑ j ∈ range N, 2 ^ (N + 1 - 1 - j) * (c + 2 * j) =
        2 * ∑ j ∈ range N, 2 ^ (N - 1 - j) * (c + 2 * j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show N + 1 - 1 - j = (N - 1 - j) + 1 by omega, pow_succ]; ring
    rw [h, show N + 1 - 1 - N = 0 by omega, pow_zero, one_mul, pow_succ]
    nlinarith [ih]

end TauDepthOne.Sieve
