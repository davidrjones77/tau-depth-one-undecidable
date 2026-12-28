/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Tie

/-!
# Squares with few divisors

`τ(n)` is odd exactly when `n` is a square (`TauDepthOne.odd_card_divisors_iff`), so
`τ(n) + 2z = 2D + 1` says that `n` is a positive square with at most `2D + 1` divisors
(`TauDepthOne.test_iff`). Given a set `C` of more primes than `r` has divisors, these tests define
`Y = r²` (`TauDepthOne.graph_sound`), and a second difference defines squaring
(`TauDepthOne.square_iff`) once enough good numbers exist (`TauDepthOne.SieveInput`).
-/

namespace TauDepthOne

lemma odd_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

lemma isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; exact hn (by simp)
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    let g : ℕ →₀ ℕ := Finsupp.mapRange (fun k => k / 2) (by simp) n.factorization
    have hg : ∀ p ∈ g.support, p.Prime := by
      intro p hp
      rw [Finsupp.mem_support_iff] at hp
      have h0 : n.factorization p ≠ 0 := by
        intro h0; apply hp; simp [g, h0]
      have hmem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
      exact Nat.prime_of_mem_primeFactors hmem
    have hr : g.prod (· ^ ·) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hg p hp).ne_zero
    refine ⟨g.prod (· ^ ·), ?_⟩
    apply Nat.eq_of_factorization_eq hn (mul_ne_zero hr hr)
    intro p
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply, Nat.prod_pow_factorization_eq_self hg]
    simp only [g, Finsupp.mapRange_apply]
    obtain ⟨k, hk⟩ := h p
    omega

/-- `τ(n)` is odd exactly when `n` is a square. -/
theorem odd_card_divisors_iff {n : ℕ} (hn0 : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn0, odd_prod_iff, isSquare_iff_even_factorization hn0]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · obtain ⟨k, hk⟩ := h p hp
      exact ⟨k, by omega⟩
    · have h0 : n.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
        exact hp
      rw [h0]; exact ⟨0, rfl⟩
  · intro h p _
    obtain ⟨k, hk⟩ := h p
    exact ⟨k, by omega⟩

/-- `n` is a positive square with at most `2D + 1` divisors, as a level of `τ` with slack `z`. -/
def Test (D n : ℕ) : Prop := ∃ z : ℕ, n.divisors.card + 2 * z = 2 * D + 1

theorem test_iff (D n : ℕ) :
    Test D n ↔ 0 < n ∧ IsSquare n ∧ n.divisors.card ≤ 2 * D + 1 := by
  constructor
  · rintro ⟨z, h⟩
    have hn : n ≠ 0 := by rintro rfl; simp at h; omega
    exact ⟨Nat.pos_of_ne_zero hn, (odd_card_divisors_iff hn).mp ⟨D - z, by omega⟩, by omega⟩
  · rintro ⟨hn, hs, h⟩
    obtain ⟨k, hk⟩ := (odd_card_divisors_iff hn.ne').mpr hs
    exact ⟨D - k, by omega⟩

/-- `Y + c² ± 2cr` are both squares with at most `2D + 1` divisors. -/
def Window (D r Y c : ℕ) : Prop :=
  Test D (Y + c ^ 2 + 2 * c * r) ∧ ∃ V, V + 2 * c * r = Y + c ^ 2 ∧ Test D V

theorem split_window {D r Y c : ℕ} (hp : c.Prime) (hw : Window D r Y c) :
    ∃ d e : ℕ, d * e = r ∧ (c * d) ^ 2 + e ^ 2 = Y + c ^ 2 := by
  obtain ⟨hu, V, hV, hv⟩ := hw
  obtain ⟨u, hu'⟩ := ((test_iff _ _).mp hu).2.1
  obtain ⟨v, hv'⟩ := ((test_iff _ _).mp hv).2.1
  obtain ⟨a, b, hab, hs⟩ := pair_of_squares (u := u) (w := v) (c := c) (N := r)
    (T := Y + c ^ 2) (by rw [pow_two, ← hu']) (by rw [pow_two, ← hv']; exact hV)
  rcases hp.dvd_mul.mp (show c ∣ a * b from ⟨r, hab⟩) with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact ⟨d, b, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc]; exact hab), hs⟩
  · exact ⟨d, a, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc, mul_comm _ a]; exact hab),
      (add_comm _ _).trans hs⟩

/-- The windows of all `c ∈ C`, for an `r > 0` with fewer divisors than `C` has elements. -/
def Graph (C : Finset ℕ) (D r Y : ℕ) : Prop :=
  0 < r ∧ r.divisors.card < C.card ∧ ∀ c ∈ C, Window D r Y c

/-- **Soundness.** For a set `C` of primes, `Graph C D r Y` forces `Y = r²`: two primes of `C`
select the same divisor `d` of `r`, and then `d = 1`. -/
theorem graph_sound {C : Finset ℕ} {D r Y : ℕ} (hp : ∀ c ∈ C, Nat.Prime c)
    (h : Graph C D r Y) : Y = r ^ 2 := by
  classical
  obtain ⟨hr, hcard, hw⟩ := h
  have aux : ∀ c : ℕ, ∃ d e : ℕ, c ∈ C → d * e = r ∧ (c * d) ^ 2 + e ^ 2 = Y + c ^ 2 := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨d, e, hde⟩ := split_window (hp c hc) (hw c hc)
      exact ⟨d, e, fun _ => hde⟩
    · exact ⟨0, 0, fun hh => (hc hh).elim⟩
  choose d e he using aux
  have hm : Set.MapsTo d C r.divisors := fun c hc =>
    Nat.mem_divisors.mpr ⟨⟨e c, (he c hc).1.symm⟩, hr.ne'⟩
  obtain ⟨i, hi, j, hj, hij, hde⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hm
  obtain ⟨ha, ha'⟩ := he i hi
  obtain ⟨hb, hb'⟩ := he j hj
  rw [← hde] at hb hb'
  have hd : 0 < d i := Nat.pos_of_dvd_of_pos ⟨e i, ha.symm⟩ hr
  have heq := Nat.eq_of_mul_eq_mul_left hd (ha.trans hb.symm)
  rw [← heq] at hb'
  have hz : ((i : ℤ) ^ 2 - (j : ℤ) ^ 2) * ((d i : ℤ) ^ 2 - 1) = 0 := by
    zify at ha' hb'
    linear_combination ha' - hb'
  rcases mul_eq_zero.mp hz with h0 | h0
  · exfalso
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : (i : ℤ) ^ 2 < (j : ℤ) ^ 2 := by
        exact_mod_cast Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    · have : (j : ℤ) ^ 2 < (i : ℤ) ^ 2 := by
        exact_mod_cast Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
  · have h1 : d i = 1 := by
      have : (d i : ℤ) = 1 := by nlinarith [show (1 : ℤ) ≤ d i by omega]
      omega
    rw [h1, one_mul] at ha
    rw [h1, mul_one, ha] at ha'
    omega

/-- `r` exceeds every `c ∈ C`, has fewer divisors than `C` has elements, and each `(r ± c)²` has
at most `2D + 1` divisors. -/
def Good (C : Finset ℕ) (D r : ℕ) : Prop :=
  0 < r ∧ r.divisors.card < C.card ∧ ∀ c ∈ C,
    c < r ∧ ((r + c) ^ 2 : ℕ).divisors.card ≤ 2 * D + 1 ∧ ((r - c) ^ 2 : ℕ).divisors.card ≤ 2 * D +
        1

theorem graph_complete {C : Finset ℕ} {D r : ℕ} (h : Good C D r) : Graph C D r (r ^ 2) := by
  refine ⟨h.1, h.2.1, fun c hc => ?_⟩
  obtain ⟨hlt, hp, hm⟩ := h.2.2 c hc
  have hr := h.1
  have he : (r - c) ^ 2 + 2 * c * r = r ^ 2 + c ^ 2 := by
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [he, Nat.add_sub_cancel_left]; ring
  refine ⟨?_, (r - c) ^ 2, he, ?_⟩
  · rw [show r ^ 2 + c ^ 2 + 2 * c * r = (r + c) ^ 2 by ring]
    exact (test_iff _ _).mpr ⟨by positivity, ⟨r + c, by ring⟩, hp⟩
  · have hpos : 0 < r - c := by omega
    exact (test_iff _ _).mpr ⟨by positivity, ⟨r - c, by ring⟩, hm⟩

/-- For every `x` some `r` makes `r`, `r + 6x` and `r + 12x` good. -/
def SieveInput (C : Finset ℕ) (D : ℕ) : Prop :=
  ∀ x : ℕ, ∃ r : ℕ, Good C D r ∧ Good C D (r + 6 * x) ∧ Good C D (r + 12 * x)

/-- The squaring formula: the second difference of `r²`, `(r + 6x)²`, `(r + 12x)²` is `72x²`. -/
def Square (C : Finset ℕ) (D x s : ℕ) : Prop :=
  ∃ r A B E : ℕ, Graph C D r A ∧ Graph C D (r + 6 * x) B ∧ Graph C D (r + 12 * x) E ∧
    A + E = 2 * B + 72 * s

theorem square_iff {C : Finset ℕ} {D : ℕ} (hp : ∀ c ∈ C, Nat.Prime c)
    (hs : SieveInput C D) (x s : ℕ) : Square C D x s ↔ s = x ^ 2 := by
  constructor
  · rintro ⟨r, A, B, E, ha, hb, he, h⟩
    rw [graph_sound hp ha, graph_sound hp hb, graph_sound hp he] at h
    nlinarith
  · rintro rfl
    obtain ⟨r, ha, hb, he⟩ := hs x
    exact ⟨r, _, _, _, graph_complete ha, graph_complete hb, graph_complete he, by ring⟩

end TauDepthOne
