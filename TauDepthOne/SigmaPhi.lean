/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.GreenTao

/-!
# One equation of depth one in `+` and `σ + φ`

Let `ψ(n) = σ(n) + φ(n)`. For `n ≥ 1`, `ψ(n) = 2n + ∑ (d − φ(d))`, the sum over the proper
divisors `d` of `n` (`TauDepthOne.psi_eq`), so `ψ(n) ≥ 2n` and

* `ψ(n) = 2n + 1` exactly when `n` is the square of a prime (`TauDepthOne.psi_eq_one_iff`);
* `ψ(n) = 2n + 2` exactly when `n` is a product of two distinct primes
  (`TauDepthOne.semi_of_psi`, `TauDepthOne.psi_mul_primes`).

For `n ≥ 1`, `2ψ(2n) + 1 ≤ ψ(4n)`, with equality exactly when `n` is a power of two
(`TauDepthOne.psi_test_le`, `TauDepthOne.psi_test_iff`). With the tie lemma and the prime pattern
derived from `GreenTaoCor`, these tests define multiplication. Main theorems, assuming only
`GreenTaoCor`:

* `TauDepthOne.single_sigma_totient_undecidable_of_greenTao`;
* `TauDepthOne.single_sigma_totient_re_of_greenTao`;
* `TauDepthOne.single_sigma_totient_param_undecidable_of_greenTao`.
-/

open ArithmeticFunction

namespace TauDepthOne

/-! ## The levels `ψ(n) = 2n + 1` and `ψ(n) = 2n + 2` -/

/-- `ψ(n) = σ(n) + φ(n)`. -/
def psi (n : ℕ) : ℕ := sigma 1 n + n.totient

/-- `σ(n) + φ(n) = 2n + ∑ (d − φ(d))` over the proper divisors `d` of `n`. -/
theorem psi_eq (n : ℕ) (hn : 0 < n) :
    psi n = n + n + ∑ d ∈ n.properDivisors, (d - d.totient) := by
  have h1 : sigma 1 n = ∑ d ∈ n.properDivisors, d + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h2 : ∑ d ∈ n.properDivisors, d.totient + n.totient = n := by
    have h := Nat.sum_totient n
    rw [← Nat.insert_self_properDivisors hn.ne',
      Finset.sum_insert Nat.self_notMem_properDivisors] at h
    omega
  have h3 : ∑ d ∈ n.properDivisors, d
      = ∑ d ∈ n.properDivisors, (d - d.totient) + ∑ d ∈ n.properDivisors, d.totient := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (Nat.sub_add_cancel (Nat.totient_le d)).symm
  unfold psi
  omega

theorem psi_ge (n : ℕ) : n + n ≤ psi n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · rw [psi_eq n hn]
    exact Nat.le_add_right _ _

theorem defect_prime {p : ℕ} (hp : p.Prime) : p - p.totient = 1 := by
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem defect_pos {d : ℕ} (hd : 1 < d) : 1 ≤ d - d.totient := by
  have := Nat.totient_lt d hd
  omega

theorem prime_of_defect {d : ℕ} (hd : 1 < d) (h : d - d.totient = 1) : d.Prime := by
  have := Nat.totient_lt d hd
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

/-- A composite number has a prime factor and its cofactor among its proper divisors. -/
theorem exists_prime_cofactor {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p * m ∧ p ∈ n.properDivisors ∧ m ∈ n.properDivisors := by
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  obtain ⟨m, rfl⟩ := hpn
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · exfalso
      have h01 : m = 0 ∨ m = 1 := by omega
      rcases h01 with rfl | rfl
      · simp at hn
      · exact hnp (by rw [mul_one]; exact hp)
  have h2 := hp.two_le
  have e1 : p * 2 ≤ p * m := Nat.mul_le_mul_left p hm1
  have e2 : 2 * m ≤ p * m := Nat.mul_le_mul_right m h2
  exact ⟨p, m, hp, hm1, rfl, Nat.mem_properDivisors.mpr ⟨dvd_mul_right p m, by omega⟩,
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left m p, by omega⟩⟩

theorem pair_le_sum {s : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : f a + f b ≤ ∑ d ∈ s, f d := by
  have hsub : ({a, b} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset (f := f) hsub
  rwa [Finset.sum_pair hab] at h

/-- `ψ(p²) = 2p² + 1`. -/
theorem psi_prime_sq {p : ℕ} (hp : p.Prime) : psi (p ^ 2) = p ^ 2 + p ^ 2 + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h1 : sigma 1 ((a + 1) ^ 2) = 1 + (a + 1) + (a + 1) ^ 2 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
  have h2 : ((a + 1) ^ 2).totient = (a + 1) * a := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    simp
  unfold psi
  rw [h1, h2]
  ring

/-- `ψ(pq) = 2pq + 2` for distinct primes `p`, `q`. -/
theorem psi_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    psi (p * q) = p * q + p * q + 2 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hs : ∀ r : ℕ, r.Prime → sigma 1 r = r + 1 := fun r hr => by
    rw [sigma_one_apply, hr.sum_divisors]
  have e1 : sigma 1 (p * q) = (p + 1) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs _ hp, hs _ hq]
  have e2 : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  unfold psi
  rw [e1, e2]
  simp only [Nat.add_sub_cancel]
  ring

theorem psi_pos_of_eq {n k : ℕ} (h : psi n = n + n + (k + 1)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psi] at h
  · exact hn

/-- The proper divisors of `n` carry total defect at least `1`, so `n` is composite. -/
theorem composite_of_defect {n : ℕ} (hn : 0 < n)
    (hsum : 0 < ∑ d ∈ n.properDivisors, (d - d.totient)) : 1 < n ∧ ¬ n.Prime := by
  constructor
  · by_contra hle
    have h1 : n = 1 := by omega
    subst h1
    simp at hsum
  · intro hpr
    rw [hpr.properDivisors] at hsum
    simp at hsum

/-- **Prime squares.** `σ(n) + φ(n) = 2n + 1` exactly when `n` is the square of a prime. -/
theorem psi_eq_one_iff (n : ℕ) : psi n = n + n + 1 ↔ PSq n := by
  constructor
  · intro h
    have hn : 0 < n := psi_pos_of_eq (k := 0) h
    rw [psi_eq n hn] at h
    have hsum : ∑ d ∈ n.properDivisors, (d - d.totient) = 1 := by omega
    obtain ⟨hn1, hnp⟩ := composite_of_defect hn (by omega)
    obtain ⟨p, m, hp, hm1, rfl, hpm, hmm⟩ := exists_prime_cofactor hn1 hnp
    by_cases hpe : p = m
    · subst hpe
      exact ⟨p, hp, (sq p).symm⟩
    · have h3 := pair_le_sum (f := fun d => d - d.totient) hpm hmm hpe
      have h1 := defect_prime hp
      have h2 := defect_pos hm1
      omega
  · rintro ⟨p, hp, rfl⟩
    exact psi_prime_sq hp

/-- **Products of two distinct primes.** If `σ(n) + φ(n) = 2n + 2` then `n = pq` with `p ≠ q`
primes. -/
theorem semi_of_psi {n : ℕ} (h : psi n = n + n + 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  have hn : 0 < n := psi_pos_of_eq (k := 1) h
  have h' := h
  rw [psi_eq n hn] at h'
  have hsum : ∑ d ∈ n.properDivisors, (d - d.totient) = 2 := by omega
  obtain ⟨hn1, hnp⟩ := composite_of_defect hn (by omega)
  obtain ⟨p, m, hp, hm1, rfl, hpm, hmm⟩ := exists_prime_cofactor hn1 hnp
  have hpe : p ≠ m := by
    rintro rfl
    have h4 := psi_prime_sq hp
    rw [sq] at h4
    omega
  have h3 := pair_le_sum (f := fun d => d - d.totient) hpm hmm hpe
  have h1 := defect_prime hp
  have h2 := defect_pos hm1
  exact ⟨p, m, hp, prime_of_defect hm1 (by omega), hpe, rfl⟩

/-! ## The test for powers of two -/

theorem sum_range_two_pow (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigma_two_pow (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  exact sum_range_two_pow (k + 1)

/-- `σ(2N) = 2σ(N) + σ(m)` for `N = 2ᵏm` with `m` odd. -/
theorem sigma_two_mul_of_odd_part (k m : ℕ) (hm : Odd m) :
    sigma 1 (2 ^ k * m + 2 ^ k * m) = sigma 1 (2 ^ k * m) + sigma 1 (2 ^ k * m) + sigma 1 m := by
  have hcop : ∀ j, Nat.Coprime (2 ^ j) m := fun j =>
    Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
  have h1 : sigma 1 (2 ^ k * m) = sigma 1 (2 ^ k) * sigma 1 m :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop k)
  have h2 : sigma 1 (2 ^ k * m + 2 ^ k * m) = sigma 1 (2 ^ (k + 1)) * sigma 1 m := by
    have : 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m := by ring
    rw [this]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop (k + 1))
  have e1 := sigma_two_pow k
  have e2 := sigma_two_pow (k + 1)
  have e3 : sigma 1 (2 ^ (k + 1)) = sigma 1 (2 ^ k) + sigma 1 (2 ^ k) + 1 := by
    have : (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega
  rw [h1, h2, e3]
  ring

/-- `2σ(n) + 1 ≤ σ(2n)` for `n ≥ 1`. -/
theorem sigma_test_le {n : ℕ} (hn : 1 ≤ n) : sigma 1 n + sigma 1 n + 1 ≤ sigma 1 (n + n) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hpos : 0 < sigma 1 m := sigma_pos 1 m (by rintro rfl; simp at hm)
  rw [sigma_two_mul_of_odd_part k m hm]
  omega

/-- `σ(2n) = 2σ(n) + 1` exactly when `n` is a power of two. -/
theorem sigma_test_iff {n : ℕ} (hn : 1 ≤ n) :
    sigma 1 (n + n) = sigma 1 n + sigma 1 n + 1 ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [sigma_two_mul_of_odd_part k m hm]
  constructor
  · intro h
    have h1 : sigma 1 m = 1 := by omega
    rw [sigma_eq_one_iff] at h1
    exact ⟨k, by rw [h1, mul_one]⟩
  · rintro ⟨j, hj⟩
    have hdvd : m ∣ 2 ^ j := ⟨2 ^ k, by rw [← hj]; ring⟩
    have hc : Nat.Coprime m (2 ^ j) :=
      Nat.Coprime.pow_right j (Nat.coprime_two_left.mpr hm).symm
    have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
    have h1 : sigma 1 m = 1 := (sigma_eq_one_iff 1 m).mpr hm1
    omega

theorem totient_double_even (n : ℕ) :
    (n + n + (n + n)).totient = (n + n).totient + (n + n).totient := by
  have h : n + n + (n + n) = 2 * (n + n) := by ring
  rw [h, Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨n, by ring⟩]
  ring

/-- `2ψ(2n) + 1 ≤ ψ(4n)` for `n ≥ 1`. -/
theorem psi_test_le {n : ℕ} (hn : 1 ≤ n) :
    psi (n + n) + psi (n + n) + 1 ≤ psi (n + n + (n + n)) := by
  have h := sigma_test_le (n := n + n) (by omega)
  unfold psi
  rw [totient_double_even]
  omega

/-- `ψ(4n) = 2ψ(2n) + 1` exactly when `n` is a power of two. -/
theorem psi_test_iff {n : ℕ} (hn : 1 ≤ n) :
    psi (n + n + (n + n)) = psi (n + n) + psi (n + n) + 1 ↔ ∃ k, n = 2 ^ k := by
  have h := sigma_test_iff (n := n + n) (by omega)
  have e : psi (n + n + (n + n)) = psi (n + n) + psi (n + n) + 1 ↔
      sigma 1 (n + n + (n + n)) = sigma 1 (n + n) + sigma 1 (n + n) + 1 := by
    unfold psi
    rw [totient_double_even]
    omega
  rw [e, h]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      rw [pow_zero] at hk
      omega
    | succ k =>
      rw [pow_succ] at hk
      exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ]; ring⟩

/-! ## The kit of `σ + φ` -/

/-- The kit of `ψ = σ + φ`: `ψ(4n) = 2ψ(2n) + 1` tests powers of two; the levels are
`ψ(n) = 2n + 1` and `ψ(n) = 2n + 2`. -/
def psiKit : Kit where
  f := psi
  tL := fun t => Tm.app (Tm.add (Tm.add t t) (Tm.add t t))
  tR := fun t => Tm.add (Tm.add (Tm.app (Tm.add t t)) (Tm.app (Tm.add t t))) (Tm.num 1)
  PL := fun n => psi (n + n + (n + n))
  PR := fun n => psi (n + n) + psi (n + n) + 1
  tL_eval := fun _ _ => rfl
  tR_eval := fun _ _ => rfl
  P_le := fun _ hn => psi_test_le hn
  P_iff := fun _ hn => psi_test_iff hn
  lvR := fun j t => Tm.add (Tm.add t t) (Tm.num (j + 1))
  VR := fun j n => n + n + (j + 1)
  lvR_eval := fun _ _ _ => rfl
  V_le := fun r n => by
    have h1 := psi_ge n
    have h2 := r.isLt
    show n + n + ((r : ℕ) + 1) ≤ psi n + 4
    omega
  tL_depth := fun t ht => by simp [Tm.depth, ht]
  tR_depth := fun t ht => by simp [Tm.depth, ht]
  lvR_depth := fun _ t ht => by simp [Tm.depth, ht]
  tL_prim := Tm.primrec_app.comp
    (Tm.primrec_add.comp (Tm.primrec_add.comp Primrec.id Primrec.id)
      (Tm.primrec_add.comp Primrec.id Primrec.id))
  tR_prim := Tm.primrec_add.comp
    (Tm.primrec_add.comp (Tm.primrec_app.comp (Tm.primrec_add.comp Primrec.id Primrec.id))
      (Tm.primrec_app.comp (Tm.primrec_add.comp Primrec.id Primrec.id)))
    (Primrec.const (Tm.num 1))
  lvR_prim := (Tm.primrec_add.comp (Tm.primrec_add.comp Primrec.snd Primrec.snd)
    (Tm.primrec_num.comp (Primrec.succ.comp Primrec.fst))).to₂

/-- The two level tests of `ψ = σ + φ`: `ψ(x) = 2x + 1` and `ψ(x) = 2x + 2`. -/
def RPsi : Rels 2 := fun r x _ =>
  (r = 0 ∧ psi x = x + x + 1) ∨ (r = 1 ∧ psi x = x + x + 2)

theorem psiKit_levels (r : Fin 2) (n y : ℕ) : psiKit.f n = psiKit.VR r n ↔ RPsi r n y := by
  show psi n = n + n + ((r : ℕ) + 1) ↔
    (r = 0 ∧ psi n = n + n + 1) ∨ (r = 1 ∧ psi n = n + n + 2)
  fin_cases r
  · simp
  · simp

theorem ldef_psq_psi : LDef RPsi {v : Fin 1 → ℕ | PSq (v 0)} :=
  LDef.ext (ldef_atom (LAtom.rel 0 0 0)) (fun v => by
    show ((0 : Fin 2) = 0 ∧ psi (v 0) = v 0 + v 0 + 1) ∨
      ((0 : Fin 2) = 1 ∧ psi (v 0) = v 0 + v 0 + 2) ↔ PSq (v 0)
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (psi_eq_one_iff _).mp h
      · exact absurd h (by decide)
    · intro h
      exact Or.inl ⟨rfl, (psi_eq_one_iff _).mpr h⟩)

theorem ldef_semi_psi : LDef RPsi {v : Fin 1 → ℕ | psi (v 0) = v 0 + v 0 + 2} :=
  LDef.ext (ldef_atom (LAtom.rel 1 0 0)) (fun v => by
    show ((1 : Fin 2) = 0 ∧ psi (v 0) = v 0 + v 0 + 1) ∨
      ((1 : Fin 2) = 1 ∧ psi (v 0) = v 0 + v 0 + 2) ↔ psi (v 0) = v 0 + v 0 + 2
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · intro h
      exact Or.inr ⟨rfl, h⟩)

/-- **Linear equations with the tests `σ(x) + φ(x) = 2x + 1` and `σ(x) + φ(x) = 2x + 2` are
undecidable**, given the prime pattern `Pattern`. -/
theorem psi_levels_undecidable {c₁ c₂ c₃ K₁ K₂ : ℕ} (hc0 : 0 < c₁) (hc12 : c₁ < c₂)
    (hc23 : c₂ < c₃) (hK₂ : 0 < K₂) (hP : Pattern c₁ c₂ c₃ K₁ K₂) :
    ¬ ComputablePred (LSolvable RPsi) :=
  undecidable_of_pattern (Semi := fun n => psi n = n + n + 2) c₁ c₂ c₃ K₁ K₂
    ldef_psq_psi ldef_semi_psi
    (fun _ h => Or.inl (semi_of_psi h))
    (fun _ _ hp hq hne => psi_mul_primes hp hq hne) hc0 hc12 hc23 hK₂ hP

/-- **One equation in `+` and `σ + φ` of nesting depth one is undecidable**, given the prime
pattern `Pattern`. No computable predicate agrees with solvability in `ℕ` on the single equations
`s = t` in which `s`, `t` are built from variables, numerals, `+` and `ψ(n) = σ(n) + φ(n)` and `ψ`
is applied only to `ψ`-free terms. (`evalF f w t` evaluates the term `t` with the unary
symbol read as `f`.) -/
theorem single_depth_one_sigma_totient_undecidable {c₁ c₂ c₃ K₁ K₂ : ℕ} (hc0 : 0 < c₁)
    (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂) (hPat : Pattern c₁ c₂ c₃ K₁ K₂)
    (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, evalF (fun n => sigma 1 n + n.totient) w e.lhs
        = evalF (fun n => sigma 1 n + n.totient) w e.rhs)) : ¬ ComputablePred P :=
  single_undecidable_of_kit psiKit psiKit_levels
    (psi_levels_undecidable hc0 hc12 hc23 hK₂ hPat) P hP

/-! ## Multiplication, computably enumerable sets and parameters -/

section Pattern

variable {c₁ c₂ c₃ K₁ K₂ : ℕ}

/-- Multiplication is existentially definable from `+` and the tests `σ + φ = 2x + 1`,
`σ + φ = 2x + 2`, given the prime pattern. -/
theorem psi_mulDef (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hP : Pattern c₁ c₂ c₃ K₁ K₂) : LDef RPsi {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  mulDef_of_pattern (Semi := fun n => psi n = n + n + 2) c₁ c₂ c₃ K₁ K₂
    ldef_psq_psi ldef_semi_psi
    (fun _ h => Or.inl (semi_of_psi h))
    (fun _ _ hp hq hne => psi_mul_primes hp hq hne) hc0 hc12 hc23 hK₂ hP

/-- **Every computably enumerable set is defined by one equation of depth one in `+`, `σ` and
`φ`**, given the prime pattern `Pattern`: `p n` holds exactly when the equation `e`, built
from variables, numerals, `+` and `ψ(n) = σ(n) + φ(n)`, has a solution in `ℕ` in which variable `0`
has the value `n`. One direction of "exactly the computably enumerable sets". -/
theorem single_depth_one_sigma_totient_re (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK₂ : 0 < K₂) (hPat : Pattern c₁ c₂ c₃ K₁ K₂) {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF (fun k => sigma 1 k + k.totient) w e.lhs
          = evalF (fun k => sigma 1 k + k.totient) w e.rhs :=
  single_re_of_kit psiKit psiKit_levels
    (psi_mulDef hc0 hc12 hc23 hK₂ hPat) hp

/-- **One fixed equation of depth one in `+` and `σ + φ` with a parameter**, given the prime
pattern: its solvability with variable `0` set to `n` is not a computable predicate of `n`. -/
theorem single_depth_one_sigma_totient_param_undecidable (hc0 : 0 < c₁) (hc12 : c₁ < c₂)
    (hc23 : c₂ < c₃) (hK₂ : 0 < K₂) (hPat : Pattern c₁ c₂ c₃ K₁ K₂) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF (fun k => sigma 1 k + k.totient) w e.lhs
          = evalF (fun k => sigma 1 k + k.totient) w e.rhs :=
  single_param_undecidable_of_kit psiKit psiKit_levels
    (psi_mulDef hc0 hc12 hc23 hK₂ hPat)

end Pattern

/-! ## The main theorems for `σ + φ` -/

/-- **One equation in `+` and `σ + φ` of nesting depth one is undecidable**, given the Green–Tao
corollary `GreenTaoCor`. No computable predicate agrees with solvability in `ℕ` on the single
equations `s = t` whose sides are built from variables, numerals, `+` and `ψ(n) = σ(n) + φ(n)`,
with `ψ` applied only to `ψ`-free terms. -/
theorem single_sigma_totient_undecidable_of_greenTao (hGT : GreenTaoCor) (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, evalF (fun n => sigma 1 n + n.totient) w e.lhs
        = evalF (fun n => sigma 1 n + n.totient) w e.rhs)) : ¬ ComputablePred P :=
  single_depth_one_sigma_totient_undecidable (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num [primorial23]) (by norm_num) (pattern_P hGT) P hP

/-- **Every computably enumerable set is defined by one equation of depth one in `+` and
`σ + φ`**, given the Green–Tao corollary. -/
theorem single_sigma_totient_re_of_greenTao (hGT : GreenTaoCor) {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF (fun k => sigma 1 k + k.totient) w e.lhs
          = evalF (fun k => sigma 1 k + k.totient) w e.rhs :=
  single_depth_one_sigma_totient_re (by norm_num [primorial23]) (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num) (pattern_P hGT) hp

/-- **One fixed depth-one equation in `+` and `σ + φ` with a parameter**, given the Green–Tao
corollary: its solvability with variable `0` set to `n` is not a computable predicate of `n`. -/
theorem single_sigma_totient_param_undecidable_of_greenTao (hGT : GreenTaoCor) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF (fun k => sigma 1 k + k.totient) w e.lhs
          = evalF (fun k => sigma 1 k + k.totient) w e.rhs :=
  single_depth_one_sigma_totient_param_undecidable (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num [primorial23]) (by norm_num) (pattern_P hGT)

end TauDepthOne
