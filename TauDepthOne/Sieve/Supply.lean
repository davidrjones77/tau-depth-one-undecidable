/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Sieve.Arith
import TauDepthOne.Squares

/-!
# The supply lemma

Sieve `r ∈ [X, 2X)`, `X = 2^(2^n)`, so that the main translates `r, r + 6x, r + 12x` have no prime
factor up to `X^δ` and every translate `r + 6jx ± c` has none in `(P, X^η]`, with `δ` independent of
the number of translates. Then the main translates have at most `B` divisors and the squares of the
others a bounded number, which gives the supply lemma `TauDepthOne.Sieve.supply`.
-/

open Finset

namespace TauDepthOne.Sieve

/-! ## Growth -/

theorem sq_lt_two_pow {n : ℕ} (hn : 6 ≤ n) : (n + 1) ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 2 * n + 3 ≤ 2 ^ n := by nlinarith
    have e1 : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
    have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [e1, e2]
    omega

/-- `A (N+1) c^N < 2^(2^N)` for all large `N`. -/
theorem eventually_lt_two_pow_two_pow (A c : ℝ) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, A * (N + 1) * c ^ N < 2 ^ 2 ^ N := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (max A c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max 6 K, fun N hN => ?_⟩
  have hN6 : 6 ≤ N := le_of_max_le_left hN
  have hNK : K ≤ N := le_of_max_le_right hN
  have hA' : A < 2 ^ K := lt_of_le_of_lt (le_max_left _ _) hK
  have hc' : c ≤ 2 ^ K := (le_max_right _ _).trans hK.le
  have hN1 : ((N : ℝ) + 1) ≤ 2 ^ N := by
    have := Nat.lt_two_pow_self (n := N); exact_mod_cast this
  have hexp : K + N + K * N < 2 ^ N := by
    have h1 := sq_lt_two_pow hN6
    nlinarith
  calc A * (N + 1) * c ^ N ≤ 2 ^ K * 2 ^ N * (2 ^ K) ^ N := by
        have : c ^ N ≤ (2 ^ K) ^ N := pow_le_pow_left₀ hc hc' N
        have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
        calc A * (N + 1) * c ^ N ≤ 2 ^ K * (N + 1) * c ^ N := by
              gcongr
          _ ≤ 2 ^ K * 2 ^ N * c ^ N := by gcongr
          _ ≤ 2 ^ K * 2 ^ N * (2 ^ K) ^ N := by gcongr
    _ = (2 : ℝ) ^ (K + N + K * N) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < 2 ^ 2 ^ N := pow_lt_pow_right₀ (by norm_num) hexp

/-! ## Truncation levels and their sums -/

/-- The truncation level of the band of depth `j`: `L₃ + 2j` for the first `J` depths, then
`L + 2(j - J)`. -/
def lev (L₃ L J j : ℕ) : ℕ := if j < J then L₃ + 2 * j else L + 2 * (j - J)

theorem lev_even {L₃ L J : ℕ} (h₃ : Even L₃) (h : Even L) (j : ℕ) : Even (lev L₃ L J j) := by
  unfold lev; split_ifs
  · exact h₃.add (even_two_mul _)
  · exact h.add (even_two_mul _)

/-- The level sum `Σ_{j < J + N} 2^(J+N-j) (lev j + 1)`. -/
theorem level_total (L₃ L J N : ℕ) :
    ∑ j ∈ range (J + N), 2 ^ (J + N - j) * (lev L₃ L J j + 1) ≤
      2 ^ (N + J + 1) * (L₃ + 3) + 2 ^ (N + 1) * (L + 3) := by
  rw [sum_range_add]
  have h1 : ∑ j ∈ range J, 2 ^ (J + N - j) * (lev L₃ L J j + 1) =
      2 ^ (N + 1) * ∑ j ∈ range J, 2 ^ (J - 1 - j) * ((L₃ + 1) + 2 * j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [lev, ite_eq_left hj]
    rw [show J + N - j = (N + 1) + (J - 1 - j) by omega, pow_add]; ring
  have h2 : ∑ i ∈ range N, 2 ^ (J + N - (J + i)) * (lev L₃ L J (J + i) + 1) =
      2 * ∑ i ∈ range N, 2 ^ (N - 1 - i) * ((L + 1) + 2 * i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [lev, show ¬ J + i < J by omega, ite_false, show J + i - J = i by omega]
    rw [show J + N - (J + i) = (N - 1 - i) + 1 by omega, pow_succ]; ring
  rw [h1, h2]
  have e1 := level_sum (L₃ + 1) J
  have e2 := level_sum (L + 1) N
  have : 2 ^ (N + J + 1) = 2 ^ (N + 1) * 2 ^ J := by rw [← pow_add]; congr 1; omega
  rw [this, pow_succ 2 N]
  have s1 : ∑ j ∈ range J, 2 ^ (J - 1 - j) * (L₃ + 1 + 2 * j) ≤ 2 ^ J * (L₃ + 3) := by linarith
  have s2 : ∑ i ∈ range N, 2 ^ (N - 1 - i) * (L + 1 + 2 * i) ≤ 2 ^ N * (L + 3) := by linarith
  have t1 := Nat.mul_le_mul_left (2 ^ N * 2) s1
  have t2 := Nat.mul_le_mul_left 2 s2
  nlinarith

/-! ## The model main term and the error term of the bands -/

section Model

variable {nb : ℕ}

theorem model_ge (S : Fin nb → Finset ℕ) (F : ℕ → Finset ℕ) (l m : Fin nb → ℕ) (k : ℕ)
    (ε : Fin nb → ℝ)
    (hl : ∀ j, Even (l j)) (hpos : ∀ j, ∀ p ∈ S j, 0 < p) (hm : ∀ j, ∀ p ∈ S j, (F p).card ≤ m j)
    (h2m : ∀ j, ∀ p ∈ S j, 2 * m j ≤ p) (hsum : ∀ j, ∑ p ∈ S j, (1 : ℝ) / p ≤ 4)
    (hε : ∀ j, Real.exp (2 * (4 * m j)) * (4 * m j : ℝ) ^ (l j + 1) / (l j + 1).factorial ≤ ε j)
    (hεs : ∑ j, ε j ≤ 1 / 2) (hmk : ∀ j, m j ≤ k) :
    Real.exp (-(8 * k)) ^ nb / 2 ≤ ∏ j, trunc (l j) (S j) (density F) -
      ∑ j, esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i) (density F) :=
          by
  have hu0 : ∀ j, ∀ p ∈ S j, 0 ≤ density F p := fun j p hp => by unfold density; positivity
  have hum : ∀ j, ∀ p ∈ S j, density F p ≤ m j * (1 / p) := by
    intro j p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpos j p hp
    unfold density
    rw [mul_one_div, div_le_div_iff_of_pos_right hp0]
    exact_mod_cast hm j p hp
  have hu12 : ∀ j, ∀ p ∈ S j, density F p ≤ 1 / 2 := by
    intro j p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpos j p hp
    have h := hum j p hp
    have : (m j : ℝ) * (1 / p) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hp0]
      have : (2 * m j : ℝ) ≤ p := by exact_mod_cast h2m j p hp
      linarith
    linarith
  have hs : ∀ j, ∑ p ∈ S j, density F p ≤ 4 * m j := by
    intro j
    calc ∑ p ∈ S j, density F p ≤ ∑ p ∈ S j, (m j : ℝ) * (1 / p) :=
          sum_le_sum fun p hp => hum j p hp
      _ = m j * ∑ p ∈ S j, (1 : ℝ) / p := by rw [mul_sum]
      _ ≤ m j * 4 := mul_le_mul_of_nonneg_left (hsum j) (Nat.cast_nonneg _)
      _ = 4 * m j := by ring
  set V : Fin nb → ℝ := fun j => ∏ p ∈ S j, (1 - density F p)
  have hVlow : ∀ j, Real.exp (-(8 * m j)) ≤ V j := by
    intro j
    calc Real.exp (-(8 * m j)) ≤ Real.exp (-2 * ∑ p ∈ S j, density F p) := by
          rw [Real.exp_le_exp]; linarith [hs j]
      _ ≤ V j := exp_neg_two_sum_le_prod _ _ (hu0 j) (hu12 j)
  have hV : ∀ j, 0 < V j ∧ V j ≤ trunc (l j) (S j) (density F) := fun j =>
    ⟨(Real.exp_pos _).trans_le (hVlow j),
      (trunc_bonferroni (S j) (density F) (hu0 j) (fun p hp => (hu12 j p hp).trans (by norm_num))
          (l j)).1 (hl j)⟩
  have he : ∀ j, 0 ≤ esym (l j + 1) (S j) (density F) ∧ esym (l j + 1) (S j) (density F) ≤ ε j * V
      j := by
    intro j
    refine ⟨esym_nonneg (hu0 j) _, ?_⟩
    have hsj : 0 ≤ ∑ p ∈ S j, density F p := sum_nonneg (hu0 j)
    calc esym (l j + 1) (S j) (density F) ≤ (∑ p ∈ S j, density F p) ^ (l j + 1) /
        (l j + 1).factorial :=
          esym_le (hu0 j) _
      _ ≤ (4 * m j : ℝ) ^ (l j + 1) / (l j + 1).factorial := by
          gcongr; exact hs j
      _ = (Real.exp (2 * (4 * m j)) * (4 * m j : ℝ) ^ (l j + 1) / (l j + 1).factorial) *
            Real.exp (-(8 * m j)) := by
          rw [show -(8 * (m j : ℝ)) = -(2 * (4 * m j)) by ring, Real.exp_neg]
          field_simp
      _ ≤ ε j * V j := by
          refine mul_le_mul (hε j) (hVlow j) (Real.exp_pos _).le ?_
          exact (le_trans (by positivity) (hε j))
  have hmain := model_lower (fun j => trunc (l j) (S j) (density F)) V
      (fun j => esym (l j + 1) (S j) (density F)) ε
    hV he hεs
  refine le_trans ?_ hmain
  have : Real.exp (-(8 * k)) ^ nb ≤ ∏ j, V j := by
    calc Real.exp (-(8 * k)) ^ nb = ∏ _j : Fin nb, Real.exp (-(8 * k)) := by simp
      _ ≤ ∏ j, V j := prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => by
          refine le_trans ?_ (hVlow j)
          rw [Real.exp_le_exp]
          have : (m j : ℝ) ≤ k := by exact_mod_cast hmk j
          linarith
  linarith

theorem err_le (S : Fin nb → Finset ℕ) (F : ℕ → Finset ℕ) (l z : Fin nb → ℕ) (hz : ∀ j, 2 ≤ z j)
    (hS : ∀ j, ∀ p ∈ S j, 1 ≤ p ∧ p ≤ z j) (hF : ∀ j, ∀ p ∈ S j, (F p).card ≤ p) :
    ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ) ≤ ∏ j, (z j : ℝ) ^ (3 * (l j + 1)) :=
  prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
    fun j _ => sum_fam_le (S j) F (hz j) (hS j) (hF j)

end Model

/-! ## Divisor bounds for the translates -/

/-- A number below `2^(2^u)` all of whose prime factors exceed `2^(2^s)` has fewer than
`2^(2^(u-s))` divisors. -/
theorem card_divisors_lt_of_rough {m s u : ℕ} (hm0 : m ≠ 0) (hm : m < 2 ^ 2 ^ u) (hsu : s ≤ u)
    (hrough : ∀ q, q.Prime → q ∣ m → 2 ^ 2 ^ s < q) : m.divisors.card < 2 ^ 2 ^ (u - s) := by
  have hpow : (2 ^ 2 ^ s) ^ bigOmega m ≤ m := pow_bigOmega_le hm0 fun q hq =>
    (hrough q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).le
  have hΩ : bigOmega m < 2 ^ (u - s) := exp_lt_of_pow_lt hsu (hpow.trans_lt hm)
  calc m.divisors.card ≤ 2 ^ bigOmega m := card_divisors_le hm0
    _ < 2 ^ 2 ^ (u - s) := Nat.pow_lt_pow_right (by norm_num) hΩ

/-- A number below `2^(2^u)` divisible by no `q^L` with `q ≤ P` prime, and whose prime factors above
`P` exceed `2^(2^s)`, has a square with at most `3^(P (L-1) + 2^(u-s))` divisors. -/
theorem card_divisors_sq_le_of_rough {t s u P L : ℕ} (ht0 : t ≠ 0) (ht : t < 2 ^ 2 ^ u)
    (hsu : s ≤ u)
    (hsmall : ∀ q, q.Prime → q ≤ P → ¬ q ^ L ∣ t)
    (hlarge : ∀ q, q.Prime → q ∣ t → P < q → 2 ^ 2 ^ s < q) :
    (t ^ 2).divisors.card ≤ 3 ^ (P * (L - 1) + 2 ^ (u - s)) := by
  have hΩ : bigOmega t ≤ P * (L - 1) + 2 ^ (u - s) := by
    refine bigOmega_le_split (fun q hq hqP => factorization_lt_of_not_dvd
      (hsmall q (Nat.prime_of_mem_primeFactors hq) hqP)) ?_
    have hpow := pow_sum_factorization_le ht0 (filter_subset (fun q => ¬ q ≤ P) t.primeFactors)
        (Y := 2 ^ 2 ^ s) fun q hq => by
      rw [mem_filter] at hq
      exact (hlarge q (Nat.prime_of_mem_primeFactors hq.1) (Nat.dvd_of_mem_primeFactors hq.1)
        (by omega)).le
    exact (exp_lt_of_pow_lt hsu (hpow.trans_lt ht)).le
  calc (t ^ 2).divisors.card ≤ 3 ^ bigOmega t := card_divisors_sq_le ht0
    _ ≤ 3 ^ (P * (L - 1) + 2 ^ (u - s)) := Nat.pow_le_pow_right (by norm_num) hΩ

/-- Divisibility of `r + h` is decided by `r` modulo the divisor. -/
theorem dvd_add_iff_mod {d r : ℕ} (h : ℤ) :
    (d : ℤ) ∣ (r : ℤ) + h ↔ (d : ℤ) ∣ ((r % d : ℕ) : ℤ) + h := by
  have e : (r : ℤ) + h = (((r % d : ℕ) : ℤ) + h) + d * (r / d : ℕ) := by
    have := Nat.mod_add_div r d
    have : (r : ℤ) = ((r % d : ℕ) : ℤ) + d * (r / d : ℕ) := by exact_mod_cast this.symm
    linarith
  rw [e, dvd_add_left (dvd_mul_right _ _)]

/-! ## The sieve at one scale -/

/-- **The sieve at scale `X = 2^(2^(a+J+N))`.** Given the base set `R₀` modulo `M` (whose prime
factors are at most `P`), the shifts `Hm ⊆ H`, the truncation levels and the size condition, some
`r ∈ [X, 2X)` lies in `R₀` modulo `M`, has `r + h` prime to every `p ∈ (P, 2^(2^(J+N))]` for the
main shifts `h ∈ Hm`, and to every `p ∈ (P, 2^(2^N)]` for all shifts `h ∈ H`. -/
theorem exists_sifted {M : ℕ} (hM : 0 < M) {R₀ : Finset ℕ} (hR₀ : R₀ ⊆ range M)
    (hR₀pos : 0 < R₀.card)
    {P k : ℕ} (hMP : ∀ p, p.Prime → p ∣ M → p ≤ P) (hPk : 2 * k ≤ P) (h6 : 2 < P)
    {Hm H : Finset ℤ} (hHm : Hm ⊆ H) (hHm3 : Hm.card ≤ 3) (hHk : H.card ≤ k) (h3k : 3 ≤ k)
    {a J N L₃ L : ℕ} (hL₃e : Even L₃) (hL₃2 : 2 * (12 : ℝ) ≤ L₃)
    (hL₃ : Real.exp (2 * 12) * 12 ^ (L₃ + 1) / (L₃ + 1).factorial ≤ 1 / 8)
    (hLe : Even L) (hL2 : 2 * (4 * k : ℝ) ≤ L)
    (hL : Real.exp (2 * (4 * k)) * (4 * k : ℝ) ^ (L + 1) / (L + 1).factorial ≤ 1 / 8)
    (ha : 32 * (L₃ + 3) ≤ 2 ^ a) (hJ : 32 * (L + 3) ≤ 2 ^ J) (ha1 : 1 ≤ a)
    (hnum : 2 * M * ((J + N : ℕ) + 1 : ℝ) * Real.exp (8 * k) ^ (J + N) < 2 ^ 2 ^ (a + J + N - 1)) :
    ∃ r, 2 ^ 2 ^ (a + J + N) ≤ r ∧ r < 2 ^ 2 ^ (a + J + N) + 2 ^ 2 ^ (a + J + N) ∧ r % M ∈ R₀ ∧
      (∀ p, p.Prime → P < p → p ≤ 2 ^ 2 ^ (J + N) → ∀ h ∈ Hm, ¬ (p : ℤ) ∣ (r : ℤ) + h) ∧
      (∀ p, p.Prime → P < p → p ≤ 2 ^ 2 ^ N → ∀ h ∈ H, ¬ (p : ℤ) ∣ (r : ℤ) + h) := by
  classical
  set nb := J + N with hnb
  set n := a + J + N with hn
  set X := 2 ^ 2 ^ n with hX
  let S : Fin nb → Finset ℕ := fun j => (band (nb - j)).filter fun p => P < p
  let F : ℕ → Finset ℕ := fun p => if p ≤ 2 ^ 2 ^ N then forb p H else forb p Hm
  let l : Fin nb → ℕ := fun j => lev L₃ L J j
  let m : Fin nb → ℕ := fun j => if (j : ℕ) < J then 3 else k
  have hSband : ∀ j : Fin nb, ∀ p ∈ S j, p ∈ band (nb - j) ∧ P < p := fun j p hp => mem_filter.mp hp
  have hSprime : ∀ j : Fin nb, ∀ p ∈ S j, p.Prime := fun j p hp =>
    (mem_filter.mp (hSband j p hp).1).2
  have hSpos : ∀ j : Fin nb, ∀ p ∈ S j, 0 < p := fun j p hp => (hSprime j p hp).pos
  have hFsub : ∀ p, 0 < p → F p ⊆ range p := fun p hp => by
    simp only [F]; split_ifs
    · exact forb_subset hp H
    · exact forb_subset hp Hm
  have hFm : ∀ p, forb p Hm ⊆ F p := fun p => by
    simp only [F]; split_ifs
    · exact image_subset_image hHm
    · exact subset_refl _
  -- disjointness and admissibility
  have hS : ∀ i j : Fin nb, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    have : nb - (i : ℕ) ≠ nb - j := by
      intro h; apply hij; ext; have := i.isLt; have := j.isLt; omega
    exact (band_disjoint this).mono (filter_subset _ _) (filter_subset _ _)
  have hadm : Admissible M F (univ.biUnion S) := by
    intro p hp
    simp only [mem_biUnion, mem_univ, true_and] at hp
    obtain ⟨j, hj⟩ := hp
    refine ⟨hSprime j p hj, fun hd => ?_, hFsub p (hSpos j p hj)⟩
    have := hMP p (hSprime j p hj) hd
    have := (hSband j p hj).2
    omega
  have hl : ∀ j, Even (l j) := fun j => lev_even hL₃e hLe j
  -- the model main term
  have hmk : ∀ j, m j ≤ k := fun j => by simp only [m]; split_ifs <;> omega
  have hcardF : ∀ j : Fin nb, ∀ p ∈ S j, (F p).card ≤ m j := by
    intro j p hp
    simp only [m]
    split_ifs with hjJ
    · have hpb := (hSband j p hp).1
      simp only [band, mem_filter, mem_Ioc] at hpb
      have : 2 ^ 2 ^ N ≤ 2 ^ 2 ^ (nb - j - 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hpN : ¬ p ≤ 2 ^ 2 ^ N := by omega
      simp only [F, hpN, ite_false]
      exact (card_forb_le p Hm).trans hHm3
    · simp only [F]; split_ifs
      · exact (card_forb_le p H).trans hHk
      · exact (card_forb_le p Hm).trans (hHm3.trans h3k)
  have h2m : ∀ j : Fin nb, ∀ p ∈ S j, 2 * m j ≤ p := fun j p hp => by
    have := hmk j; have := (hSband j p hp).2; omega
  have hsum : ∀ j : Fin nb, ∑ p ∈ S j, (1 : ℝ) / p ≤ 4 := by
    intro j
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity)
        ?_
    exact sum_inv_band_le (by have := j.isLt; omega)
  let ε' : ℕ → ℝ := fun j => if j < J then Real.exp (2 * (4 * 3)) * (4 * 3 : ℝ) ^
      (lev L₃ L J j + 1) /
      (lev L₃ L J j + 1).factorial else
      Real.exp (2 * (4 * k)) * (4 * k : ℝ) ^ (lev L₃ L J j + 1) / (lev L₃ L J j + 1).factorial
  have hε : ∀ j : Fin nb, Real.exp (2 * (4 * m j)) * (4 * m j : ℝ) ^ (l j + 1) /
      (l j + 1).factorial ≤
      ε' j := by
    intro j; simp only [m, l, ε']; split_ifs <;> push_cast <;> exact le_rfl
  have hεs : ∑ j : Fin nb, ε' j ≤ 1 / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ε' j) nb, hnb, sum_range_add]
    have p1 : ∑ j ∈ range J, ε' j ≤ 1 / 4 := by
      calc ∑ j ∈ range J, ε' j ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * (1 / 8) := by
            refine sum_le_sum fun j hj => ?_
            rw [mem_range] at hj
            simp only [ε', ite_eq_left hj, lev]
            norm_num
            have hg := term_geom (a := 12) (by norm_num) (L := L₃) (by linarith) j
            have hE : (0 : ℝ) < Real.exp 24 := Real.exp_pos _
            calc Real.exp 24 * 12 ^ (L₃ + 2 * j + 1) / ↑(L₃ + 2 * j + 1).factorial
                = Real.exp 24 * (12 ^ (L₃ + 2 * j + 1) / ↑(L₃ + 2 * j + 1).factorial) := by ring
              _ ≤ Real.exp 24 * ((1 / 2) ^ j * (12 ^ (L₃ + 1) / ↑(L₃ + 1).factorial)) :=
                  mul_le_mul_of_nonneg_left hg hE.le
              _ = (1 / 2) ^ j * (Real.exp 24 * 12 ^ (L₃ + 1) / ↑(L₃ + 1).factorial) := by ring
              _ ≤ (1 / 2) ^ j * (1 / 8) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  norm_num at hL₃; exact hL₃
        _ = (∑ j ∈ range J, (1 / 2 : ℝ) ^ j) * (1 / 8) := by rw [sum_mul]
        _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_right (sum_geom_le J) (by norm_num)
        _ = 1 / 4 := by norm_num
    have p2 : ∑ i ∈ range N, ε' (J + i) ≤ 1 / 4 := by
      calc ∑ i ∈ range N, ε' (J + i) ≤ ∑ i ∈ range N, (1 / 2 : ℝ) ^ i * (1 / 8) := by
            refine sum_le_sum fun i _ => ?_
            have hnot : ¬ J + i < J := by omega
            simp only [ε', hnot, ite_false, lev, show J + i - J = i by omega]
            have hg := term_geom (a := 4 * k) (by positivity) (L := L) hL2 i
            have hE : (0 : ℝ) < Real.exp (2 * (4 * k)) := Real.exp_pos _
            calc Real.exp (2 * (4 * k)) * (4 * k : ℝ) ^ (L + 2 * i + 1) / ↑(L + 2 * i + 1).factorial
                = Real.exp (2 * (4 * k)) * ((4 * k : ℝ) ^ (L + 2 * i + 1) /
                    ↑(L + 2 * i + 1).factorial) := by
                  ring
              _ ≤ Real.exp (2 * (4 * k)) * ((1 / 2) ^ i *
                  ((4 * k : ℝ) ^ (L + 1) / ↑(L + 1).factorial)) :=
                  mul_le_mul_of_nonneg_left hg hE.le
              _ = (1 / 2) ^ i * (Real.exp (2 * (4 * k)) * (4 * k : ℝ) ^ (L + 1) /
                  ↑(L + 1).factorial) := by
                  ring
              _ ≤ (1 / 2) ^ i * (1 / 8) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (∑ i ∈ range N, (1 / 2 : ℝ) ^ i) * (1 / 8) := by rw [sum_mul]
        _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_right (sum_geom_le N) (by norm_num)
        _ = 1 / 4 := by norm_num
    linarith
  have hmodel := model_ge S F l m k (fun j => ε' j) hl hSpos hcardF h2m hsum hε hεs hmk
  -- the error term
  let z : Fin nb → ℕ := fun j => 2 ^ 2 ^ (nb - j)
  have hz : ∀ j, 2 ≤ z j := fun j => by
    simp only [z]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (nb - j) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hzS : ∀ j : Fin nb, ∀ p ∈ S j, 1 ≤ p ∧ p ≤ z j := fun j p hp => le_of_mem_band
      (hSband j p hp).1
  have hFp : ∀ j : Fin nb, ∀ p ∈ S j, (F p).card ≤ p := fun j p hp => by
    have := card_le_card (hFsub p (hSpos j p hp)); rwa [card_range] at this
  have herr := err_le S F l z hz hzS hFp
  set W := ∑ j ∈ range nb, 2 ^ (nb - j) * (lev L₃ L J j + 1) with hW
  have hWle := level_total L₃ L J N
  rw [← hnb] at hWle
  have hzprod : ∏ j, (z j : ℝ) ^ (3 * (l j + 1)) = (2 : ℝ) ^ (3 * W) := by
    have : ∀ j : Fin nb, (z j : ℝ) ^ (3 * (l j + 1)) = (2 : ℝ) ^
        (3 * (2 ^ (nb - j) * (lev L₃ L J j + 1))) := by
      intro j; simp only [z, l]; push_cast; rw [← pow_mul]; ring_nf
    simp_rw [this]
    rw [prod_pow_eq_pow_sum, ← mul_sum, Fin.sum_univ_eq_sum_range
      (fun j => 2 ^ (nb - j) * (lev L₃ L J j + 1)) nb]
  have h6W : 6 * W ≤ 2 ^ n := by
    have hpn : 2 ^ n = 2 ^ a * 2 ^ J * 2 ^ N := by rw [hn, pow_add, pow_add]
    have e1 : 2 ^ (N + J + 1) = 2 * 2 ^ J * 2 ^ N := by rw [pow_succ, pow_add]; ring
    have e2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
    rw [e1, e2] at hWle
    have hJ1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have hN1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have q1 : 32 * (2 * 2 ^ J * 2 ^ N * (L₃ + 3)) ≤ 2 * 2 ^ J * 2 ^ N * 2 ^ a := by
      have := Nat.mul_le_mul_left (2 * 2 ^ J * 2 ^ N) ha; linarith
    have q2 : 32 * (2 * 2 ^ N * (L + 3)) ≤ 2 * 2 ^ N * 2 ^ J := by
      have := Nat.mul_le_mul_left (2 * 2 ^ N) hJ; linarith
    have q3 : 2 ^ N * 2 ^ J ≤ 2 ^ N * 2 ^ J * 2 ^ a := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
    rw [hpn]
    nlinarith
  have hErr : ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ) ≤ (2 : ℝ) ^ 2 ^ (n - 1) := by
    refine herr.trans (hzprod ▸ pow_le_pow_right₀ (by norm_num) ?_)
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  -- the size condition
  have hcond : (nb + 1) * (R₀.card * ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ)) <
      X * (R₀.card / M) * (∏ j, trunc (l j) (S j) (density F) -
        ∑ j, esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i) (density F))
            := by
    set Q : ℝ := 2 ^ 2 ^ (n - 1)
    set E : ℝ := Real.exp (8 * k) ^ nb
    have hQ : 0 < Q := by positivity
    have hE : 0 < E := by positivity
    have hR : (0 : ℝ) < R₀.card := by exact_mod_cast hR₀pos
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hXQ : (X : ℝ) = Q * Q := by
      simp only [hX, Q]; push_cast
      rw [← pow_add]; congr 1
      rw [← two_mul, ← pow_succ']; congr 1; omega
    have hEinv : Real.exp (-(8 * k)) ^ nb = 1 / E := by
      simp only [E]; rw [Real.exp_neg, inv_pow, one_div]
    rw [hEinv] at hmodel
    have hnum' : 2 * M * (nb + 1) * E < Q := by
      have := hnum; simp only [E, Q]; linarith
    calc (nb + 1) * (R₀.card * ∏ j, ∑ T ∈ fam S l j, ∏ p ∈ T, ((F p).card : ℝ))
        ≤ (nb + 1) * (R₀.card * Q) := by gcongr
      _ < Q * Q * (R₀.card / M) * (1 / E / 2) := by
          rw [show Q * Q * (R₀.card / M) * (1 / E / 2) = (R₀.card * Q) * (Q / (2 * M * E)) by
            field_simp]
          rw [show ((nb : ℝ) + 1) * (R₀.card * Q) = (R₀.card * Q) * (nb + 1) by ring]
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [lt_div_iff₀ (by positivity)]
          linarith
      _ ≤ X * (R₀.card / M) * (∏ j, trunc (l j) (S j) (density F) -
            ∑ j, esym (l j + 1) (S j) (density F) * ∏ i ∈ univ.erase j, trunc (l i) (S i)
                (density F)) := by
          rw [hXQ]
          exact mul_le_mul_of_nonneg_left hmodel (by positivity)
  obtain ⟨r, hr, hrR, hrF⟩ := exists_survivor hM hR₀ hS hadm l hl X X (by exact_mod_cast hcond)
  rw [mem_Ico] at hr
  -- translate the survivor condition
  have hband : ∀ p, p.Prime → P < p → p ≤ 2 ^ 2 ^ nb → r % p ∉ F p := by
    intro p hp hPp hpZ
    obtain ⟨t, ht1, htnb, hpt⟩ := exists_band hp (by omega) hpZ
    have hj : nb - t < nb := by omega
    exact hrF ⟨nb - t, hj⟩ p (mem_filter.mpr ⟨by
      rw [show nb - (nb - t) = t by omega]; exact hpt, hPp⟩)
  refine ⟨r, hr.1, hr.2, hrR, ?_, ?_⟩
  · intro p hp hPp hpZ h hh hd
    exact hband p hp hPp hpZ (hFm p ((mem_forb_iff hp.pos r Hm).mpr ⟨h, hh, hd⟩))
  · intro p hp hPp hpZ h hh hd
    have hpZ' : p ≤ 2 ^ 2 ^ nb :=
      hpZ.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    apply hband p hp hPp hpZ'
    simp only [F, ite_eq_left hpZ]
    exact (mem_forb_iff hp.pos r H).mpr ⟨h, hh, hd⟩

/-! ## The base set: residues modulo powers of the small primes -/

theorem exists_base (P L₀ : ℕ) (hL₀ : 1 ≤ L₀) (Hm H : Finset ℤ) (hH : H.card < 2 ^ (L₀ - 1))
    (hρ : ∀ p : ℕ, p.Prime → ∃ ρ₀ : ℕ, ρ₀ < p ∧ ∀ h ∈ Hm, ¬ (p : ℤ) ∣ (ρ₀ : ℤ) + h) :
    ∃ M : ℕ, ∃ R₀ : Finset ℕ, 0 < M ∧ R₀ ⊆ range M ∧ 0 < R₀.card ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ P) ∧
      ∀ r : ℕ, r % M ∈ R₀ → ∀ p : ℕ, p.Prime → p ≤ P →
        (∀ h ∈ Hm, ¬ (p : ℤ) ∣ (r : ℤ) + h) ∧ ∀ h ∈ H, ¬ ((p ^ L₀ : ℕ) : ℤ) ∣ (r : ℤ) + h := by
  classical
  set SP := (range (P + 1)).filter Nat.Prime
  let G : ℕ → Finset ℕ := fun p => (range (p ^ L₀)).filter fun ρ =>
    (∀ h ∈ Hm, ¬ (p : ℤ) ∣ (ρ : ℤ) + h) ∧ ∀ h ∈ H, ¬ ((p ^ L₀ : ℕ) : ℤ) ∣ (ρ : ℤ) + h
  set M := ∏ p ∈ SP, p ^ L₀
  have hSP : ∀ p ∈ SP, p.Prime ∧ p ≤ P := fun p hp => by
    rw [mem_filter, mem_range] at hp; exact ⟨hp.2, by omega⟩
  have hM : 0 < M := prod_pos fun p hp => pow_pos (hSP p hp).1.pos _
  refine ⟨M, (range M).filter fun ρ => ∀ p ∈ SP, ρ % p ^ L₀ ∈ G p, hM, filter_subset _ _, ?_, ?_,
      ?_⟩
  · have hcard := card_filter_mod_prod SP (fun p => p ^ L₀) G
      (fun p hp => pow_ne_zero _ (hSP p hp).1.ne_zero) (fun p _ => filter_subset _ _)
      (fun p hp p' hp' hne => Nat.Coprime.pow _ _
          ((Nat.coprime_primes (hSP p hp).1 (hSP p' hp').1).mpr hne))
    rw [hcard]
    refine prod_pos fun p hp => card_pos.mpr ?_
    obtain ⟨ρ₀, hρ₀, h0⟩ := hρ p (hSP p hp).1
    have hH' : H.card < p ^ (L₀ - 1) :=
      hH.trans_le (Nat.pow_le_pow_left (hSP p hp).1.two_le _)
    obtain ⟨ρ, hρlt, h1, h2⟩ := exists_lift (hSP p hp).1 hL₀ hρ₀ h0 hH'
    exact ⟨ρ, mem_filter.mpr ⟨mem_range.mpr hρlt, h1, h2⟩⟩
  · intro p hp hd
    obtain ⟨p', hp', hdp⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hp (hSP p' hp').1).mp (hp.dvd_of_dvd_pow hdp)
    exact this ▸ (hSP p' hp').2
  · intro r hr p hp hpP
    have hpSP : p ∈ SP := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hmem := (mem_filter.mp hr).2 p hpSP
    rw [Nat.mod_mod_of_dvd r (dvd_prod_of_mem (fun p => p ^ L₀) hpSP)] at hmem
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hmem
    refine ⟨fun h hh hd => h1 h hh ?_, fun h hh hd => h2 h hh ?_⟩
    · have e1 := (dvd_add_iff_mod (d := p) (r := r) h).mp hd
      rw [dvd_add_iff_mod (d := p) (r := r % p ^ L₀) h]
      have : r % p ^ L₀ % p = r % p :=
        Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))
      rwa [this]
    · exact (dvd_add_iff_mod (d := p ^ L₀) (r := r) h).mp hd

/-! ## The shifts -/

/-- The main shifts `0, 6x, 12x`. -/
def mainS (x : ℕ) : Finset ℤ := (range 3).image fun j : ℕ => 6 * (j : ℤ) * x

/-- The main shifts together with each of them plus and minus each `c ∈ C`. -/
def allS (x : ℕ) (C : Finset ℕ) : Finset ℤ :=
  mainS x ∪ ((mainS x ×ˢ C).image fun q => q.1 + q.2) ∪ ((mainS x ×ˢ C).image fun q => q.1 - q.2)

theorem card_mainS_le (x : ℕ) : (mainS x).card ≤ 3 := card_image_le.trans (by simp)

theorem mainS_subset (x : ℕ) (C : Finset ℕ) : mainS x ⊆ allS x C :=
  subset_union_left.trans subset_union_left

theorem card_allS_le (x : ℕ) (C : Finset ℕ) : (allS x C).card ≤ 3 + 6 * C.card := by
  unfold allS
  have h1 := card_mainS_le x
  have h2 : ((mainS x ×ˢ C).image fun q => q.1 + (q.2 : ℤ)).card ≤ 3 * C.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ h1)
  have h3 : ((mainS x ×ˢ C).image fun q => q.1 - (q.2 : ℤ)).card ≤ 3 * C.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ h1)
  calc _ ≤ _ := card_union_le _ _
    _ ≤ (mainS x).card + ((mainS x ×ˢ C).image fun q => q.1 + (q.2 : ℤ)).card +
        ((mainS x ×ˢ C).image fun q => q.1 - (q.2 : ℤ)).card := by
        gcongr; exact card_union_le _ _
    _ ≤ 3 + 6 * C.card := by omega

theorem shift_mem_mainS (x : ℕ) {j : ℕ} (hj : j < 3) : 6 * (j : ℤ) * x ∈ mainS x :=
  mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩

theorem shift_add_mem (x : ℕ) (C : Finset ℕ) {j c : ℕ} (hj : j < 3) (hc : c ∈ C) :
    6 * (j : ℤ) * x + c ∈ allS x C :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(6 * (j : ℤ) * x, c),
    mem_product.mpr ⟨shift_mem_mainS x hj, hc⟩, rfl⟩))

theorem shift_sub_mem (x : ℕ) (C : Finset ℕ) {j c : ℕ} (hj : j < 3) (hc : c ∈ C) :
    6 * (j : ℤ) * x - c ∈ allS x C :=
  mem_union_right _ (mem_image.mpr ⟨(6 * (j : ℤ) * x, c), mem_product.mpr
      ⟨shift_mem_mainS x hj, hc⟩, rfl⟩)

/-! ## Good numbers -/

theorem natCast_dvd_shift {q t : ℕ} {r : ℕ} {h : ℤ} (ht : (t : ℤ) = (r : ℤ) + h) :
    q ∣ t ↔ (q : ℤ) ∣ (r : ℤ) + h := by
  rw [← ht, Int.natCast_dvd_natCast]

/-- A sifted `r` gives good translates `r + 6jx`. -/
theorem good_of_sifted {C : Finset ℕ} {x r n nb N P L₀ : ℕ} (hX : 2 ^ 2 ^ n ≤ r)
    (hX2 : r < 2 ^ 2 ^ n + 2 ^ 2 ^ n) (hbig : 12 * x + ∑ c ∈ C, c + 4 ≤ 2 ^ 2 ^ n)
    (hnb : nb ≤ n + 1) (hN : N ≤ n + 1)
    (hbase : ∀ p : ℕ, p.Prime → p ≤ P →
      (∀ h ∈ mainS x, ¬ (p : ℤ) ∣ (r : ℤ) + h) ∧ ∀ h ∈ allS x C, ¬ ((p ^ L₀ : ℕ) : ℤ) ∣ (r : ℤ) + h)
    (hmid : ∀ p : ℕ, p.Prime → P < p → p ≤ 2 ^ 2 ^ nb → ∀ h ∈ mainS x, ¬ (p : ℤ) ∣ (r : ℤ) + h)
    (hlow : ∀ p : ℕ, p.Prime → P < p → p ≤ 2 ^ 2 ^ N → ∀ h ∈ allS x C, ¬ (p : ℤ) ∣ (r : ℤ) + h)
    {B : ℕ} (hB : 2 ^ 2 ^ (n + 1 - nb) ≤ B) (hC : C.card = B + 1) {j : ℕ} (hj : j < 3) :
    Good C (3 ^ (P * (L₀ - 1) + 2 ^ (n + 1 - N))) (r + 6 * j * x) := by
  set X := 2 ^ 2 ^ n
  set m := r + 6 * j * x
  have hX4 : 4 ≤ X := le_trans (by omega) hbig
  have hsumC : ∀ c ∈ C, c ≤ ∑ c ∈ C, c := fun c hc =>
    single_le_sum (f := fun c => c) (fun _ _ => Nat.zero_le _) hc
  have hsq : 2 ^ 2 ^ (n + 1) = X * X := by rw [pow_succ, pow_mul, sq]
  have h4X : 4 * X ≤ X * X := Nat.mul_le_mul_right X hX4
  have h6 : 6 * j * x ≤ 12 * x := by nlinarith
  have hmdef : m = r + 6 * j * x := rfl
  have hm : m < 2 ^ 2 ^ (n + 1) := by
    rw [hsq]; generalize X * X = Y at h4X ⊢; omega
  have hcm : ∀ c ∈ C, c < m := fun c hc => by have := hsumC c hc; omega
  have hcast : (m : ℤ) = (r : ℤ) + 6 * (j : ℤ) * x := by simp only [m]; push_cast; ring
  refine ⟨by omega, ?_, fun c hc => ⟨hcm c hc, ?_, ?_⟩⟩
  · -- the main translate has few divisors
    refine lt_of_lt_of_le (card_divisors_lt_of_rough (by omega) hm hnb fun q hq hqd => ?_)
        (by omega)
    by_contra hle; push Not at hle
    have hd := (natCast_dvd_shift hcast).mp hqd
    by_cases hqP : q ≤ P
    · exact (hbase q hq hqP).1 _ (shift_mem_mainS x hj) hd
    · exact hmid q hq (by omega) hle _ (shift_mem_mainS x hj) hd
  · -- `(m + c)^2`
    have hcast' : ((m + c : ℕ) : ℤ) = (r : ℤ) + (6 * (j : ℤ) * x + c) := by push_cast [hcast]; ring
    have hmc : m + c < 2 ^ 2 ^ (n + 1) := by
      have := hsumC c hc
      rw [hsq]; generalize X * X = Y at h4X ⊢; omega
    refine le_trans (card_divisors_sq_le_of_rough (P := P) (L := L₀) (by omega) hmc hN ?_ ?_)
        (by omega)
    · intro q hq hqP hd
      exact (hbase q hq hqP).2 _ (shift_add_mem x C hj hc) ((natCast_dvd_shift hcast').mp hd)
    · intro q hq hqd hqP
      by_contra hle; push Not at hle
      exact hlow q hq hqP hle _ (shift_add_mem x C hj hc) ((natCast_dvd_shift hcast').mp hqd)
  · -- `(m - c)^2`
    have hcm' := hcm c hc
    have hcast' : ((m - c : ℕ) : ℤ) = (r : ℤ) + (6 * (j : ℤ) * x - c) := by
      rw [Nat.cast_sub hcm'.le, hcast]; ring
    have hmc : m - c < 2 ^ 2 ^ (n + 1) := lt_of_le_of_lt (Nat.sub_le _ _) hm
    refine le_trans (card_divisors_sq_le_of_rough (P := P) (L := L₀) (by omega) hmc hN ?_ ?_)
        (by omega)
    · intro q hq hqP hd
      exact (hbase q hq hqP).2 _ (shift_sub_mem x C hj hc) ((natCast_dvd_shift hcast').mp hd)
    · intro q hq hqd hqP
      by_contra hle; push Not at hle
      exact hlow q hq hqP hle _ (shift_sub_mem x C hj hc) ((natCast_dvd_shift hcast').mp hqd)

/-! ## The supply lemma -/

/-- **The supply lemma.** There are a finite set `C` of `B + 1` primes and a bound `D` such that for
every `x` some `r` makes `r`, `r + 6x` and `r + 12x` good. -/
theorem supply : ∃ (C : Finset ℕ) (B D : ℕ), C.card = B + 1 ∧ (∀ c ∈ C, c.Prime) ∧ SieveInput C D
    := by
  obtain ⟨L₃, hL₃e, hL₃2, hL₃⟩ := exists_level 12 (by norm_num)
  obtain ⟨a, ha_def⟩ : ∃ a, a = 32 * (L₃ + 3) := ⟨_, rfl⟩
  have ha : 32 * (L₃ + 3) ≤ 2 ^ a := ha_def ▸ Nat.lt_two_pow_self.le
  have ha1 : 1 ≤ a := by omega
  obtain ⟨B, hB_def⟩ : ∃ B, B = 2 ^ 2 ^ (a + 1) := ⟨_, rfl⟩
  obtain ⟨C, hCsub, hCcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (B + 1)
  have hCp : ∀ c ∈ C, c.Prime := fun c hc => hCsub hc
  obtain ⟨k, hk_def⟩ : ∃ k, k = 3 + 6 * C.card := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) < 4 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  obtain ⟨L, hLe, hL2, hL⟩ := exists_level (4 * (k : ℝ)) hk0
  obtain ⟨J, hJ_def⟩ : ∃ J, J = 32 * (L + 3) := ⟨_, rfl⟩
  have hJ : 32 * (L + 3) ≤ 2 ^ J := hJ_def ▸ Nat.lt_two_pow_self.le
  obtain ⟨P, hP_def⟩ : ∃ P, P = 2 * k := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀_def⟩ : ∃ L₀, L₀ = k + 1 := ⟨_, rfl⟩
  refine ⟨C, B, 3 ^ (P * (L₀ - 1) + 2 ^ (a + J + 1)), hCcard, hCp, fun x => ?_⟩
  -- the base set modulo powers of the small primes
  have hH : (allS x C).card < 2 ^ (L₀ - 1) := by
    have := card_allS_le x C
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [hL₀_def, Nat.add_sub_cancel]
    omega
  obtain ⟨M, R₀, hM, hR₀, hR₀pos, hMP, hbaseR⟩ := exists_base P L₀ (by omega) (mainS x) (allS x C)
      hH
    (fun p hp => by
      obtain ⟨ρ₀, h1, h2⟩ := exists_base_residue x hp
      refine ⟨ρ₀, h1, fun h hh => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hh
      exact h2 j hj)
  -- the scale
  obtain ⟨N₀, hN₀⟩ := eventually_lt_two_pow_two_pow (2 * M * (J + 1) * Real.exp (8 * k) ^ J)
    (Real.exp (8 * k)) (Real.exp_pos _).le
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = 12 * x + ∑ c ∈ C, c + 4 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N, N = max N₀ V₀ := ⟨_, rfl⟩
  have hnum : 2 * M * ((J + N : ℕ) + 1 : ℝ) * Real.exp (8 * k) ^ (J + N) < 2 ^ 2 ^ (a + J + N - 1)
      := by
    have h1 := hN₀ N (hN_def ▸ le_max_left _ _)
    have hE : 0 < Real.exp (8 * k) := Real.exp_pos _
    have hJN : ((J + N : ℕ) + 1 : ℝ) ≤ (J + 1) * (N + 1) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ J from J.cast_nonneg, show (0 : ℝ) ≤ N from
          N.cast_nonneg]
    have h2 : (2 : ℝ) ^ 2 ^ N ≤ 2 ^ 2 ^ (a + J + N - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2 * M * ((J + N : ℕ) + 1 : ℝ) * Real.exp (8 * k) ^ (J + N)
        ≤ 2 * M * ((J + 1) * (N + 1)) * Real.exp (8 * k) ^ (J + N) := by gcongr
      _ = 2 * M * (J + 1) * Real.exp (8 * k) ^ J * (N + 1) * Real.exp (8 * k) ^ N := by
          rw [pow_add]; ring
      _ < 2 ^ 2 ^ N := h1
      _ ≤ 2 ^ 2 ^ (a + J + N - 1) := h2
  obtain ⟨r, hr1, hr2, hrR, hmid, hlow⟩ := exists_sifted hM hR₀ hR₀pos hMP (le_of_eq hP_def.symm)
    (by omega) (mainS_subset x C) (card_mainS_le x)
        ((card_allS_le x C).trans (le_of_eq hk_def.symm))
    (by omega) hL₃e hL₃2 hL₃ hLe hL2 hL ha hJ ha1 hnum
  have hbig : 12 * x + ∑ c ∈ C, c + 4 ≤ 2 ^ 2 ^ (a + J + N) := by
    have h1 : V₀ ≤ N := hN_def ▸ le_max_right _ _
    have h2 : a + J + N < 2 ^ (a + J + N) := Nat.lt_two_pow_self
    have h3 : 2 ^ (a + J + N) < 2 ^ 2 ^ (a + J + N) := Nat.lt_two_pow_self
    omega
  have e1 : a + J + N + 1 - (J + N) = a + 1 := by omega
  have e2 : a + J + N + 1 - N = a + J + 1 := by omega
  have hgood : ∀ j < 3, Good C (3 ^ (P * (L₀ - 1) + 2 ^ (a + J + 1))) (r + 6 * j * x) := by
    intro j hj
    have := good_of_sifted (n := a + J + N) (nb := J + N) (N := N) (P := P) (L₀ := L₀) (B := B)
      hr1 hr2 hbig (by omega) (by omega) (fun p hp hpP => hbaseR r hrR p hp hpP) hmid hlow
      (by rw [e1, hB_def]) hCcard hj
    rwa [e2] at this
  refine ⟨r, ?_, ?_, ?_⟩
  · simpa using hgood 0 (by norm_num)
  · simpa using hgood 1 (by norm_num)
  · have := hgood 2 (by norm_num)
    rwa [show 6 * 2 * x = 12 * x by ring] at this

end TauDepthOne.Sieve
