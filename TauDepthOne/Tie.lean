/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.FlatLanguages

/-!
# Prime squares and semiprimes: the tie lemma and a squaring formula

A number with exactly four divisors is tied to the squares of its two prime factors by three pairs
of squares (`FlatLang.OneEq.tie_lemma`, `FlatLang.OneEq.tie_sound`). Numbers are then represented as
multiples of one unknown prime `β`, and a block of five ties computes `4 (Ĥ/β)²` from `Ĥ` by the
five-square identity `(u − v + h)² + (u + 2v + 2h)² + 4h² = u² + 4v² + (u + v + 3h)²`
(`FlatLang.OneEq.block_sound`). This gives a squaring formula (`FlatLang.OneEq.SqForm`).

* Soundness (`FlatLang.OneEq.sqForm_sound`) is elementary and has no hypothesis.
* Completeness (`FlatLang.OneEq.sqForm_iff`) needs primes in a fixed linear pattern, the explicit
  hypothesis `FlatLang.OneEq.Pattern`.

Squaring defines multiplication, so any flat language with tests for prime squares and for
numbers with four divisors defines multiplication, given the pattern
(`FlatLang.OneEq.mulDef_of_pattern`). For `τ` these are the tests `τ(x) = 3` and `τ(x) = 4`
(`FlatLang.tau34_undecidable`).
-/

namespace FlatLang

namespace OneEq

open Nat

/-- `n` is the square of a prime. -/
def PSq (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2

/-- `n` is a product of two distinct primes or the cube of a prime (the numbers with exactly four
divisors). -/
def SemiT (n : ℕ) : Prop :=
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 3

/-! ### From a pair of squares to a factorization -/

/-- If `T + 2cN` and `T − 2cN` are squares, then `cN = a b` with `a² + b² = T`. -/
theorem pair_of_squares {u w c N T : ℕ} (hU : u ^ 2 = T + 2 * c * N) (hW : w ^ 2 + 2 * c * N = T) :
    ∃ a b : ℕ, a * b = c * N ∧ a ^ 2 + b ^ 2 = T := by
  have huw : u ^ 2 = w ^ 2 + 4 * (c * N) := by rw [hU, ← hW]; ring
  have hle : w ≤ u := by
    by_contra h
    have : u ^ 2 < w ^ 2 := Nat.pow_lt_pow_left (Nat.lt_of_not_le h) (by norm_num)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : d * (d + 2 * w) = 4 * (c * N) := by nlinarith
  have hd : Even d := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2 : Odd (d * (d + 2 * w)) := hodd.mul (hodd.add_even (even_two_mul w))
    rw [h1] at h2
    exact (Nat.not_odd_iff_even.mpr ⟨2 * (c * N), by ring⟩) h2
  obtain ⟨a, rfl⟩ := hd
  have h3 : a * (a + w) = c * N := by nlinarith
  refine ⟨a, a + w, h3, ?_⟩
  rw [← hW]
  nlinarith

/-! ### The tie lemma -/

/-- A prime dividing `a b` has its square below `a² + b²`. -/
theorem sq_le_of_prime_dvd_mul {p a b : ℕ} (hp : p.Prime) (hpos : 0 < a * b) (h : p ∣ a * b) :
    p ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right hpos
  have hb : 0 < b := Nat.pos_of_mul_pos_left hpos
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.pow_le_pow_left (Nat.le_of_dvd ha h) 2
    omega
  · have := Nat.pow_le_pow_left (Nat.le_of_dvd hb h) 2
    omega

/-- The cube of a large prime admits no balanced factorization of `c p³`. -/
theorem no_cube {p c K a b : ℕ} (hp : p.Prime) (hc : 0 < c) (hKp : K < p)
    (hab : a * b = c * p ^ 3) (hT : a ^ 2 + b ^ 2 ≤ K * p ^ 3) : False := by
  have hp0 : 0 < p := hp.pos
  have hpos : 0 < a * b := by rw [hab]; positivity
  have ha : 0 < a := Nat.pos_of_mul_pos_right hpos
  have hb : 0 < b := Nat.pos_of_mul_pos_left hpos
  -- `p²` divides `a` or `b`
  have key : p ^ 2 ∣ a ∨ p ^ 2 ∣ b := by
    have h1 : p ∣ a * b := ⟨c * p ^ 2, by rw [hab]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).mp h1 with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
    · have h2 : a₁ * b = c * p ^ 2 := by
        have : p * (a₁ * b) = p * (c * p ^ 2) := by rw [← mul_assoc, hab]; ring
        exact Nat.eq_of_mul_eq_mul_left hp0 this
      have h3 : p ∣ a₁ * b := ⟨c * p, by rw [h2]; ring⟩
      rcases (Nat.Prime.dvd_mul hp).mp h3 with ⟨a₂, rfl⟩ | ⟨b₁, rfl⟩
      · exact Or.inl ⟨a₂, by ring⟩
      · have h4 : a₁ * b₁ = c * p := by
          have : p * (a₁ * b₁) = p * (c * p) := by
            have : a₁ * (p * b₁) = c * p ^ 2 := h2
            nlinarith
          exact Nat.eq_of_mul_eq_mul_left hp0 this
        have h5 : p ∣ a₁ * b₁ := ⟨c, by rw [h4]; ring⟩
        rcases (Nat.Prime.dvd_mul hp).mp h5 with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
        · exact Or.inl ⟨a₂, by ring⟩
        · exact Or.inr ⟨b₂, by ring⟩
    · have h2 : a * b₁ = c * p ^ 2 := by
        have : p * (a * b₁) = p * (c * p ^ 2) := by
          have : a * (p * b₁) = c * p ^ 3 := hab
          nlinarith
        exact Nat.eq_of_mul_eq_mul_left hp0 this
      have h3 : p ∣ a * b₁ := ⟨c * p, by rw [h2]; ring⟩
      rcases (Nat.Prime.dvd_mul hp).mp h3 with ⟨a₁, rfl⟩ | ⟨b₂, rfl⟩
      · have h4 : a₁ * b₁ = c * p := by
          have : p * (a₁ * b₁) = p * (c * p) := by
            have : p * a₁ * b₁ = c * p ^ 2 := h2
            nlinarith
          exact Nat.eq_of_mul_eq_mul_left hp0 this
        have h5 : p ∣ a₁ * b₁ := ⟨c, by rw [h4]; ring⟩
        rcases (Nat.Prime.dvd_mul hp).mp h5 with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
        · exact Or.inl ⟨a₂, by ring⟩
        · exact Or.inr ⟨b₂, by ring⟩
      · exact Or.inr ⟨b₂, by ring⟩
  have hbig : K * p ^ 3 < p ^ 4 := by
    have : p ^ 4 = p * p ^ 3 := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right hKp (by positivity)
  rcases key with h | h
  · have h1 : p ^ 2 ≤ a := Nat.le_of_dvd ha h
    have h2 : (p ^ 2) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (p ^ 2) ^ 2 = p ^ 4 := by ring
    omega
  · have h1 : p ^ 2 ≤ b := Nat.le_of_dvd hb h
    have h2 : (p ^ 2) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (p ^ 2) ^ 2 = p ^ 4 := by ring
    omega

/-- Splitting a factorization of `c γ δ` between two large primes. -/
theorem split_pair {γ δ c K a b T : ℕ} (hγ : γ.Prime) (hδ : δ.Prime) (hne : γ ≠ δ)
    (hc : 0 < c) (hK : K < γ * δ)
    (hab : a * b = c * (γ * δ)) (hT : a ^ 2 + b ^ 2 = T) (hTK : T ≤ K * (γ * δ)) :
    ∃ e f : ℕ, e * f = c ∧ T = e ^ 2 * γ ^ 2 + f ^ 2 * δ ^ 2 := by
  have hγ0 : 0 < γ := hγ.pos
  have hδ0 : 0 < δ := hδ.pos
  have hpos : 0 < a * b := by rw [hab]; positivity
  have ha : 0 < a := Nat.pos_of_mul_pos_right hpos
  have hb : 0 < b := Nat.pos_of_mul_pos_left hpos
  have hcop : Nat.Coprime γ δ := (Nat.coprime_primes hγ hδ).mpr hne
  -- neither factor is divisible by `γ δ`
  have hnot : ∀ x y : ℕ, x * y = a * b → x ^ 2 + y ^ 2 = T → ¬ γ * δ ∣ x := by
    intro x y hxy hxT hdvd
    have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · simp at hxy; omega
      · exact h
    have h1 : γ * δ ≤ x := Nat.le_of_dvd hx hdvd
    have h2 : (γ * δ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : K * (γ * δ) < (γ * δ) ^ 2 := by
      have : (γ * δ) ^ 2 = (γ * δ) * (γ * δ) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right hK (by positivity)
    omega
  have hγab : γ ∣ a * b := ⟨c * δ, by rw [hab]; ring⟩
  have hδab : δ ∣ a * b := ⟨c * γ, by rw [hab]; ring⟩
  rcases (Nat.Prime.dvd_mul hγ).mp hγab with hγa | hγb
  · rcases (Nat.Prime.dvd_mul hδ).mp hδab with hδa | hδb
    · exact absurd (hcop.mul_dvd_of_dvd_of_dvd hγa hδa) (hnot a b rfl hT)
    · obtain ⟨e, rfl⟩ := hγa
      obtain ⟨f, rfl⟩ := hδb
      refine ⟨e, f, ?_, ?_⟩
      · have : (γ * δ) * (e * f) = (γ * δ) * c := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      · rw [← hT]; ring
  · rcases (Nat.Prime.dvd_mul hδ).mp hδab with hδa | hδb
    · obtain ⟨f, rfl⟩ := hδa
      obtain ⟨e, rfl⟩ := hγb
      refine ⟨e, f, ?_, ?_⟩
      · have : (γ * δ) * (e * f) = (γ * δ) * c := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      · rw [← hT]; ring
    · exact absurd (hcop.mul_dvd_of_dvd_of_dvd hγb hδb)
        (hnot b a (by ring) (by rw [← hT]; ring))

/-- A product of two affine interpolants that agrees with the identity at three points has a
constant factor. -/
theorem interp_key {d₂ d₃ x₁ y₁ X₂ X₃ Y₂ Y₃ : ℤ}
    (hi : x₁ * Y₂ + y₁ * X₂ + X₂ * Y₂ = d₂) (hii : x₁ * Y₃ + y₁ * X₃ + X₃ * Y₃ = d₃)
    (hα : d₃ * X₂ - d₂ * X₃ = 0) (hβ : d₃ * Y₂ - d₂ * Y₃ = 0) :
    d₃ * (d₂ - d₃) * (X₂ * Y₂) = 0 := by
  linear_combination d₂ * d₃ * hi - d₂ ^ 2 * hii - (d₂ * x₁ + d₃ * X₂) * hβ
    - (d₂ * y₁ + d₂ * Y₃) * hα

theorem abs_mul_le_sq {d y M : ℤ} (hd0 : 0 ≤ d) (hd : d ≤ M) (hy : |y| ≤ M) : |d * y| ≤ M * M := by
  rw [abs_mul, abs_of_nonneg hd0]
  exact mul_le_mul hd hy (abs_nonneg y) (le_trans hd0 hd)

/-- The algebraic heart of the tie lemma: three splittings with distinct `c` force one side of the
splitting to be constant, and then equal to 1. -/
theorem tie_algebra {c₁ c₂ c₃ e₁ e₂ e₃ f₁ f₂ f₃ γ δ R Y : ℕ}
    (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hγ : γ.Prime) (hδ : δ.Prime) (hne : γ ≠ δ)
    (hγbig : 2 * c₃ ^ 4 < γ ^ 2) (hδbig : 2 * c₃ ^ 4 < δ ^ 2)
    (h1 : e₁ * f₁ = c₁) (h2 : e₂ * f₂ = c₂) (h3 : e₃ * f₃ = c₃)
    (E1 : R + c₁ ^ 2 * Y = e₁ ^ 2 * γ ^ 2 + f₁ ^ 2 * δ ^ 2)
    (E2 : R + c₂ ^ 2 * Y = e₂ ^ 2 * γ ^ 2 + f₂ ^ 2 * δ ^ 2)
    (E3 : R + c₃ ^ 2 * Y = e₃ ^ 2 * γ ^ 2 + f₃ ^ 2 * δ ^ 2) :
    (R = γ ^ 2 ∧ Y = δ ^ 2) ∨ (R = δ ^ 2 ∧ Y = γ ^ 2) := by
  have le_of_mul : ∀ {e f c : ℕ}, e * f = c → 0 < c → e ≤ c ∧ f ≤ c := by
    intro e f c h hc
    subst h
    have he : 0 < e := Nat.pos_of_mul_pos_right hc
    have hf : 0 < f := Nat.pos_of_mul_pos_left hc
    exact ⟨Nat.le_mul_of_pos_right e hf, Nat.le_mul_of_pos_left f he⟩
  obtain ⟨he1, hf1⟩ := le_of_mul h1 hc0
  obtain ⟨he2, hf2⟩ := le_of_mul h2 (by omega)
  obtain ⟨he3, hf3⟩ := le_of_mul h3 (by omega)
  have hγ0 : 0 < γ := hγ.pos
  have hδ0 : 0 < δ := hδ.pos
  -- both primes exceed `c₃`
  have hc3pos : 0 < c₃ := by omega
  have h24 : c₃ ^ 2 ≤ c₃ ^ 4 := Nat.pow_le_pow_right hc3pos (by norm_num)
  have hc3γ : c₃ < γ := by
    by_contra h
    have : γ ^ 2 ≤ c₃ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
    omega
  have hc3δ : c₃ < δ := by
    by_contra h
    have : δ ^ 2 ≤ c₃ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
    omega
  -- integer versions
  have zE1 : (R : ℤ) + (c₁ : ℤ) ^ 2 * Y = (e₁ : ℤ) ^ 2 * γ ^ 2 + (f₁ : ℤ) ^ 2 * δ ^ 2 := by
    exact_mod_cast E1
  have zE2 : (R : ℤ) + (c₂ : ℤ) ^ 2 * Y = (e₂ : ℤ) ^ 2 * γ ^ 2 + (f₂ : ℤ) ^ 2 * δ ^ 2 := by
    exact_mod_cast E2
  have zE3 : (R : ℤ) + (c₃ : ℤ) ^ 2 * Y = (e₃ : ℤ) ^ 2 * γ ^ 2 + (f₃ : ℤ) ^ 2 * δ ^ 2 := by
    exact_mod_cast E3
  have hx1 : (e₁ : ℤ) ^ 2 * (f₁ : ℤ) ^ 2 = (c₁ : ℤ) ^ 2 := by
    have : (e₁ : ℤ) * f₁ = c₁ := by exact_mod_cast h1
    rw [← this]; ring
  have hx2 : (e₂ : ℤ) ^ 2 * (f₂ : ℤ) ^ 2 = (c₂ : ℤ) ^ 2 := by
    have : (e₂ : ℤ) * f₂ = c₂ := by exact_mod_cast h2
    rw [← this]; ring
  have hx3 : (e₃ : ℤ) ^ 2 * (f₃ : ℤ) ^ 2 = (c₃ : ℤ) ^ 2 := by
    have : (e₃ : ℤ) * f₃ = c₃ := by exact_mod_cast h3
    rw [← this]; ring
  -- casts of the size facts
  have zc0 : (0 : ℤ) < c₁ := by exact_mod_cast hc0
  have zc12 : (c₁ : ℤ) < c₂ := by exact_mod_cast hc12
  have zc23 : (c₂ : ℤ) < c₃ := by exact_mod_cast hc23
  have sqle : ∀ {a b : ℕ}, a ≤ b → (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by
    intro a b h
    have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
    exact_mod_cast this
  have sqlt : ∀ {a b : ℕ}, a < b → (a : ℤ) ^ 2 < (b : ℤ) ^ 2 := by
    intro a b h
    have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    exact_mod_cast this
  have s12 := sqlt hc12
  have s23 := sqlt hc23
  have n1 : (0 : ℤ) ≤ (c₁ : ℤ) ^ 2 := sq_nonneg _
  have d3lo : (0 : ℤ) ≤ (c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linarith
  have d3hi : (c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 ≤ (c₃ : ℤ) ^ 2 := by linarith
  have d2lo : (0 : ℤ) ≤ (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linarith
  have d2hi : (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 ≤ (c₃ : ℤ) ^ 2 := by linarith
  have d2pos : (0 : ℤ) < (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linarith
  have d3pos : (0 : ℤ) < (c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linarith
  have d23 : (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 - ((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) < 0 := by linarith
  have absdiff : ∀ {a b : ℕ}, a ≤ c₃ → b ≤ c₃ → |(a : ℤ) ^ 2 - (b : ℤ) ^ 2| ≤ (c₃ : ℤ) ^ 2 := by
    intro a b ha hb
    have h1 := sqle ha
    have h2 := sqle hb
    have h3 : (0 : ℤ) ≤ (a : ℤ) ^ 2 := sq_nonneg _
    have h4 : (0 : ℤ) ≤ (b : ℤ) ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> linarith
  -- the two interpolation coefficients
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = ((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)
      - ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = ((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)
      - ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2) := ⟨_, rfl⟩
  have hAB : A * (γ : ℤ) ^ 2 + B * (δ : ℤ) ^ 2 = 0 := by
    rw [hA, hB]
    linear_combination (-((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2)) * zE2 + ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * zE3
      + (((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) - ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2)) * zE1
  have hAabs : |A| ≤ 2 * ((c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2) := by
    rw [hA]
    calc |((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)
          - ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)|
        ≤ |((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)|
          + |((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)| := abs_sub _ _
      _ ≤ (c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2 + (c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2 :=
          add_le_add (abs_mul_le_sq d3lo d3hi (absdiff (by omega) (by omega)))
            (abs_mul_le_sq d2lo d2hi (absdiff (by omega) (by omega)))
      _ = 2 * ((c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2) := by ring
  have hBabs : |B| ≤ 2 * ((c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2) := by
    rw [hB]
    calc |((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)
          - ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)|
        ≤ |((c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)|
          + |((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)| := abs_sub _ _
      _ ≤ (c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2 + (c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2 :=
          add_le_add (abs_mul_le_sq d3lo d3hi (absdiff (by omega) (by omega)))
            (abs_mul_le_sq d2lo d2hi (absdiff (by omega) (by omega)))
      _ = 2 * ((c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2) := by ring
  have hγz : 2 * ((c₃ : ℤ) ^ 2 * (c₃ : ℤ) ^ 2) < (γ : ℤ) ^ 2 := by
    have : 2 * (c₃ ^ 2 * c₃ ^ 2) < γ ^ 2 := by
      have : c₃ ^ 2 * c₃ ^ 2 = c₃ ^ 4 := by ring
      omega
    exact_mod_cast this
  have hcop : IsCoprime ((γ : ℤ) ^ 2) ((δ : ℤ) ^ 2) := by
    have : Nat.Coprime γ δ := (Nat.coprime_primes hγ hδ).mpr hne
    exact (Nat.isCoprime_iff_coprime.mpr this).pow
  have hB0 : B = 0 := by
    have hdvd : (γ : ℤ) ^ 2 ∣ B * (δ : ℤ) ^ 2 := ⟨-A, by linear_combination hAB⟩
    exact Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hdvd) (lt_of_le_of_lt hBabs hγz)
  have hA0 : A = 0 := by
    rw [hB0] at hAB
    have hγ2 : (γ : ℤ) ^ 2 ≠ 0 := by positivity
    have : A * (γ : ℤ) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hγ2
  rw [hA] at hA0
  rw [hB] at hB0
  -- `x₂ y₂ - x₁ y₁` and `x₃ y₃ - x₁ y₁`
  have hi : (e₁ : ℤ) ^ 2 * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2) + (f₁ : ℤ) ^ 2 * ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)
      + ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)
      = (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linear_combination hx2 - hx1
  have hii : (e₁ : ℤ) ^ 2 * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2) + (f₁ : ℤ) ^ 2 * ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2)
      + ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2)
      = (c₃ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 := by linear_combination hx3 - hx1
  have key := interp_key hi hii (by linarith) (by linarith)
  have hXY : ((e₂ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (ne_of_gt d3pos)
      · exact absurd h (ne_of_lt d23)
    · exact h
  have natsq : ∀ {a b : ℕ}, (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = 0 → a = b := by
    intro a b h
    have h' : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
    have h'' : a ^ 2 = b ^ 2 := by exact_mod_cast h'
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h''
  rcases mul_eq_zero.mp hXY with hX | hYz
  · -- the `γ`-side coefficient is constant
    have e21 : e₂ = e₁ := natsq hX
    have e31 : e₃ = e₁ := by
      apply natsq
      rw [hX] at hA0
      have : ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₃ : ℤ) ^ 2 - (e₁ : ℤ) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt d2pos)
      · exact h
    subst e21 e31
    have hz : ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((e₃ : ℤ) ^ 2 * Y - (δ : ℤ) ^ 2) = 0 := by
      linear_combination (e₃ : ℤ) ^ 2 * zE2 - (e₃ : ℤ) ^ 2 * zE1 + (δ : ℤ) ^ 2 * hx2
        - (δ : ℤ) ^ 2 * hx1
    have hY' : e₃ ^ 2 * Y = δ ^ 2 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h (ne_of_gt d2pos)
      · have : (e₃ : ℤ) ^ 2 * Y = (δ : ℤ) ^ 2 := by linarith
        exact_mod_cast this
    have hdvd : e₃ ∣ δ := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨Y, hY'.symm⟩
    rcases (Nat.dvd_prime hδ).mp hdvd with h | h
    · subst h
      left
      have hYδ : Y = δ ^ 2 := by simpa using hY'
      have hf : f₁ = c₁ := by simpa using h1
      subst hYδ hf
      refine ⟨?_, rfl⟩
      have := E1
      simp only [one_pow, one_mul] at this
      omega
    · omega
  · -- the `δ`-side coefficient is constant
    have f21 : f₂ = f₁ := natsq hYz
    have f31 : f₃ = f₁ := by
      apply natsq
      rw [hYz] at hB0
      have : ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 - (f₁ : ℤ) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt d2pos)
      · exact h
    subst f21 f31
    have hz : ((c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2) * ((f₃ : ℤ) ^ 2 * Y - (γ : ℤ) ^ 2) = 0 := by
      linear_combination (f₃ : ℤ) ^ 2 * zE2 - (f₃ : ℤ) ^ 2 * zE1 + (γ : ℤ) ^ 2 * hx2
        - (γ : ℤ) ^ 2 * hx1
    have hY' : f₃ ^ 2 * Y = γ ^ 2 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h (ne_of_gt d2pos)
      · have : (f₃ : ℤ) ^ 2 * Y = (γ : ℤ) ^ 2 := by linarith
        exact_mod_cast this
    have hdvd : f₃ ∣ γ := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨Y, hY'.symm⟩
    rcases (Nat.dvd_prime hγ).mp hdvd with h | h
    · subst h
      right
      have hYγ : Y = γ ^ 2 := by simpa using hY'
      have he : e₁ = c₁ := by simpa using h1
      subst hYγ he
      refine ⟨?_, rfl⟩
      have := E1
      simp only [one_pow, one_mul] at this
      omega
    · omega

/-- **The tie lemma.** If `N` has exactly four divisors, `R` and `Y` are at most constant multiples
of `N`, `N` is large, and for three distinct `c` the numbers `c N` factor as `a b` with
`a² + b² = R + c² Y`, then `N = γ δ` with distinct primes and `R = γ²`, `Y = δ²`. -/
theorem tie_lemma {c₁ c₂ c₃ K₁ K₂ N R Y : ℕ} (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK₂ : 0 < K₂) (hN : SemiT N) (hR : R ≤ K₁ * N) (hY : Y ≤ K₂ * N)
    (hbig : (K₁ + c₃ ^ 2 * K₂) ^ 3 < N) (hbig' : 4 * (K₁ + c₃ ^ 2 * K₂) * c₃ ^ 4 < N)
    (h₁ : ∃ a b : ℕ, a * b = c₁ * N ∧ a ^ 2 + b ^ 2 = R + c₁ ^ 2 * Y)
    (h₂ : ∃ a b : ℕ, a * b = c₂ * N ∧ a ^ 2 + b ^ 2 = R + c₂ ^ 2 * Y)
    (h₃ : ∃ a b : ℕ, a * b = c₃ * N ∧ a ^ 2 + b ^ 2 = R + c₃ ^ 2 * Y) :
    ∃ γ δ : ℕ, γ.Prime ∧ δ.Prime ∧ γ ≠ δ ∧ N = γ * δ ∧ R = γ ^ 2 ∧ Y = δ ^ 2 := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = K₁ + c₃ ^ 2 * K₂ := ⟨_, rfl⟩
  rw [← hKdef] at hbig hbig'
  have hc3 : 1 ≤ c₃ := by omega
  have hc3sq : c₃ ≤ c₃ ^ 2 := Nat.le_self_pow (by norm_num) c₃
  have hKc : c₃ ≤ K := by
    rw [hKdef]
    have : c₃ ^ 2 ≤ c₃ ^ 2 * K₂ := Nat.le_mul_of_pos_right _ hK₂
    omega
  have hK0 : 0 < K := by omega
  have hc34 : 1 ≤ c₃ ^ 4 := Nat.one_le_pow _ _ hc3
  -- every `T` is at most `K N`
  have hTle : ∀ c : ℕ, c ≤ c₃ → R + c ^ 2 * Y ≤ K * N := by
    intro c hc
    have h1 : c ^ 2 ≤ c₃ ^ 2 := Nat.pow_le_pow_left hc 2
    have h2 : c ^ 2 * Y ≤ c₃ ^ 2 * (K₂ * N) := Nat.mul_le_mul h1 hY
    have h3 : K * N = K₁ * N + c₃ ^ 2 * (K₂ * N) := by rw [hKdef]; ring
    omega
  rcases hN with ⟨γ, δ, hγ, hδ, hne, rfl⟩ | ⟨p, hp, rfl⟩
  · have hγ0 : 0 < γ := hγ.pos
    have hδ0 : 0 < δ := hδ.pos
    obtain ⟨a₁, b₁, hab₁, hT₁⟩ := h₁
    obtain ⟨a₂, b₂, hab₂, hT₂⟩ := h₂
    obtain ⟨a₃, b₃, hab₃, hT₃⟩ := h₃
    have hT1 := hTle c₁ (by omega)
    have hpos : 0 < a₁ * b₁ := by rw [hab₁]; positivity
    -- each prime is at most `K` times the other
    have hδ2 : δ ^ 2 ≤ a₁ ^ 2 + b₁ ^ 2 :=
      sq_le_of_prime_dvd_mul hδ hpos ⟨c₁ * γ, by rw [hab₁]; ring⟩
    have hγ2 : γ ^ 2 ≤ a₁ ^ 2 + b₁ ^ 2 :=
      sq_le_of_prime_dvd_mul hγ hpos ⟨c₁ * δ, by rw [hab₁]; ring⟩
    have hδγ : δ ≤ K * γ := by
      have : δ * δ ≤ (K * γ) * δ :=
        calc δ * δ = δ ^ 2 := by ring
          _ ≤ a₁ ^ 2 + b₁ ^ 2 := hδ2
          _ = R + c₁ ^ 2 * Y := hT₁
          _ ≤ K * (γ * δ) := hT1
          _ = (K * γ) * δ := by ring
      exact Nat.le_of_mul_le_mul_right this hδ0
    have hγδ : γ ≤ K * δ := by
      have : γ * γ ≤ (K * δ) * γ :=
        calc γ * γ = γ ^ 2 := by ring
          _ ≤ a₁ ^ 2 + b₁ ^ 2 := hγ2
          _ = R + c₁ ^ 2 * Y := hT₁
          _ ≤ K * (γ * δ) := hT1
          _ = (K * δ) * γ := by ring
      exact Nat.le_of_mul_le_mul_right this hγ0
    have hγbig : 2 * c₃ ^ 4 < γ ^ 2 := by
      have h1 : γ * δ ≤ K * γ ^ 2 :=
        calc γ * δ ≤ γ * (K * γ) := Nat.mul_le_mul_left γ hδγ
          _ = K * γ ^ 2 := by ring
      have h2 : K * (4 * c₃ ^ 4) < K * γ ^ 2 :=
        calc K * (4 * c₃ ^ 4) = 4 * K * c₃ ^ 4 := by ring
          _ < γ * δ := hbig'
          _ ≤ K * γ ^ 2 := h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hδbig : 2 * c₃ ^ 4 < δ ^ 2 := by
      have h1 : γ * δ ≤ K * δ ^ 2 :=
        calc γ * δ ≤ (K * δ) * δ := Nat.mul_le_mul_right δ hγδ
          _ = K * δ ^ 2 := by ring
      have h2 : K * (4 * c₃ ^ 4) < K * δ ^ 2 :=
        calc K * (4 * c₃ ^ 4) = 4 * K * c₃ ^ 4 := by ring
          _ < γ * δ := hbig'
          _ ≤ K * δ ^ 2 := h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hKN : K < γ * δ := by
      have : K ≤ 4 * K * c₃ ^ 4 :=
        calc K = K * 1 := by ring
          _ ≤ K * (4 * c₃ ^ 4) := Nat.mul_le_mul_left K (by omega)
          _ = 4 * K * c₃ ^ 4 := by ring
      omega
    obtain ⟨e₁, f₁, h1, E1⟩ := split_pair hγ hδ hne hc0 hKN hab₁ hT₁ hT1
    obtain ⟨e₂, f₂, h2, E2⟩ :=
      split_pair hγ hδ hne (by omega) hKN hab₂ hT₂ (hTle c₂ (by omega))
    obtain ⟨e₃, f₃, h3, E3⟩ :=
      split_pair hγ hδ hne (by omega) hKN hab₃ hT₃ (hTle c₃ le_rfl)
    rcases tie_algebra hc0 hc12 hc23 hγ hδ hne hγbig hδbig h1 h2 h3 E1 E2 E3 with ⟨hR', hY'⟩ | ⟨hR', hY'⟩
    · exact ⟨γ, δ, hγ, hδ, hne, rfl, hR', hY'⟩
    · exact ⟨δ, γ, hδ, hγ, hne.symm, mul_comm γ δ, hR', hY'⟩
  · exfalso
    obtain ⟨a₁, b₁, hab₁, hT₁⟩ := h₁
    have hT1 := hTle c₁ (by omega)
    have hKp : K < p := by
      by_contra h
      have : p ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 3
      omega
    exact no_cube hp hc0 hKp hab₁ (by rw [hT₁]; exact hT1)

/-! ### The tie, the block and the squaring formula -/

/-- The size cut-off of the tie lemma. -/
def cutoff (c₃ K₁ K₂ : ℕ) : ℕ :=
  max ((K₁ + c₃ ^ 2 * K₂) ^ 3) (4 * (K₁ + c₃ ^ 2 * K₂) * c₃ ^ 4)

/-- The tie between `N`, `R` and `Y`: `N` passes the semiprime test `Semi`, `R` and `Y` are at most
`K₁ N` and `K₂ N`, and `R + c² Y ± 2 c N` are squares of primes for `c = c₁, c₂, c₃`. -/
def Tie (Semi : ℕ → Prop) (c₁ c₂ c₃ K₁ K₂ N R Y : ℕ) : Prop :=
  Semi N ∧ R ≤ K₁ * N ∧ Y ≤ K₂ * N ∧
  PSq (R + c₁ ^ 2 * Y + 2 * c₁ * N) ∧ PSq (R + c₂ ^ 2 * Y + 2 * c₂ * N) ∧
  PSq (R + c₃ ^ 2 * Y + 2 * c₃ * N) ∧
  ∃ W : Fin 3 → ℕ, (PSq (W 0) ∧ W 0 + 2 * c₁ * N = R + c₁ ^ 2 * Y) ∧
    (PSq (W 1) ∧ W 1 + 2 * c₂ * N = R + c₂ ^ 2 * Y) ∧
    (PSq (W 2) ∧ W 2 + 2 * c₃ * N = R + c₃ ^ 2 * Y)

/-- **Soundness of the tie.** -/
theorem tie_sound {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ N R Y : ℕ} (hS : ∀ n, Semi n → SemiT n)
    (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hYbig : K₂ * cutoff c₃ K₁ K₂ < Y) (h : Tie Semi c₁ c₂ c₃ K₁ K₂ N R Y) :
    ∃ r β : ℕ, r.Prime ∧ β.Prime ∧ r ≠ β ∧ N = r * β ∧ R = r ^ 2 ∧ Y = β ^ 2 := by
  obtain ⟨hN, hR, hY, ⟨p₁, -, hp₁⟩, ⟨p₂, -, hp₂⟩, ⟨p₃, -, hp₃⟩, W, ⟨⟨q₁, -, hq₁⟩, hW₁⟩,
    ⟨⟨q₂, -, hq₂⟩, hW₂⟩, ⟨⟨q₃, -, hq₃⟩, hW₃⟩⟩ := h
  have hcut : cutoff c₃ K₁ K₂ < N :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hYbig hY)
  have h3 : (K₁ + c₃ ^ 2 * K₂) ^ 3 < N := lt_of_le_of_lt (le_max_left _ _) hcut
  have h4 : 4 * (K₁ + c₃ ^ 2 * K₂) * c₃ ^ 4 < N := lt_of_le_of_lt (le_max_right _ _) hcut
  exact tie_lemma hc0 hc12 hc23 hK₂ (hS N hN) hR hY h3 h4
    (pair_of_squares hp₁.symm (by rw [← hq₁]; exact hW₁))
    (pair_of_squares hp₂.symm (by rw [← hq₂]; exact hW₂))
    (pair_of_squares hp₃.symm (by rw [← hq₃]; exact hW₃))

/-- The primes needed for one tie between `r` and `β`. -/
def TiePrimes (c₁ c₂ c₃ K₁ K₂ r β : ℕ) : Prop :=
  r.Prime ∧ r ≠ β ∧ r ≤ K₁ * β ∧ β ≤ K₂ * r ∧
  ((c₁ * β + r).Prime ∧ r < c₁ * β ∧ (c₁ * β - r).Prime) ∧
  ((c₂ * β + r).Prime ∧ r < c₂ * β ∧ (c₂ * β - r).Prime) ∧
  ((c₃ * β + r).Prime ∧ r < c₃ * β ∧ (c₃ * β - r).Prime)

theorem pair_complete {c r β : ℕ} (h : (c * β + r).Prime ∧ r < c * β ∧ (c * β - r).Prime) :
    PSq (r ^ 2 + c ^ 2 * β ^ 2 + 2 * c * (r * β)) ∧
    (PSq ((c * β - r) ^ 2) ∧ (c * β - r) ^ 2 + 2 * c * (r * β) = r ^ 2 + c ^ 2 * β ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨c * β + r, h1, by ring⟩, ⟨c * β - r, h3, rfl⟩, ?_⟩
  obtain ⟨e, he⟩ : ∃ e, c * β = r + e := ⟨c * β - r, by omega⟩
  have hs : c * β - r = e := by omega
  have e1 : c ^ 2 * β ^ 2 = (c * β) ^ 2 := by ring
  have e2 : 2 * c * (r * β) = 2 * r * (c * β) := by ring
  rw [hs, e1, e2, he]
  ring

/-- **Completeness of the tie.** -/
theorem tie_complete {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ r β : ℕ}
    (hSemi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Semi (p * q)) (hβ : β.Prime)
    (h : TiePrimes c₁ c₂ c₃ K₁ K₂ r β) : Tie Semi c₁ c₂ c₃ K₁ K₂ (r * β) (r ^ 2) (β ^ 2) := by
  obtain ⟨hr, hne, h1, h2, p1, p2, p3⟩ := h
  obtain ⟨u1, w1, e1⟩ := pair_complete p1
  obtain ⟨u2, w2, e2⟩ := pair_complete p2
  obtain ⟨u3, w3, e3⟩ := pair_complete p3
  refine ⟨hSemi r β hr hβ hne, ?_, ?_, u1, u2, u3,
    ![(c₁ * β - r) ^ 2, (c₂ * β - r) ^ 2, (c₃ * β - r) ^ 2], ⟨w1, e1⟩, ⟨w2, e2⟩, ⟨w3, e3⟩⟩
  · calc r ^ 2 = r * r := by ring
      _ ≤ r * (K₁ * β) := Nat.mul_le_mul_left r h1
      _ = K₁ * (r * β) := by ring
  · calc β ^ 2 = β * β := by ring
      _ ≤ (K₂ * r) * β := Nat.mul_le_mul_right β h2
      _ = K₂ * (r * β) := by ring

/-- A block for the level-one number `Hh`: five ties with the same `Y`, linear relations among the
five semiprimes and `Hh`, and the output `S`. -/
def Block (Semi : ℕ → Prop) (c₁ c₂ c₃ K₁ K₂ Hh Y S : ℕ) : Prop :=
  ∃ x : Fin 10 → ℕ,
    Tie Semi c₁ c₂ c₃ K₁ K₂ (x 0) (x 5) Y ∧ Tie Semi c₁ c₂ c₃ K₁ K₂ (x 1) (x 6) Y ∧
    Tie Semi c₁ c₂ c₃ K₁ K₂ (x 2) (x 7) Y ∧ Tie Semi c₁ c₂ c₃ K₁ K₂ (x 3) (x 8) Y ∧
    Tie Semi c₁ c₂ c₃ K₁ K₂ (x 4) (x 9) Y ∧
    x 2 = x 0 + x 1 + 3 * Hh ∧ x 3 + x 1 = x 0 + Hh ∧ x 4 = x 0 + 2 * x 1 + 2 * Hh ∧
    S + x 8 + x 9 = x 5 + 4 * x 6 + x 7

/-- **Soundness of a block.** `Y = β²` for a prime `β`, `Hh` is a multiple `h β`, and the output is
`4 h²`. -/
theorem block_sound {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ Hh Y S : ℕ} (hS : ∀ n, Semi n → SemiT n)
    (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hYbig : K₂ * cutoff c₃ K₁ K₂ < Y) (h : Block Semi c₁ c₂ c₃ K₁ K₂ Hh Y S) :
    ∃ β hh : ℕ, β.Prime ∧ Y = β ^ 2 ∧ Hh = hh * β ∧ S = 4 * hh ^ 2 := by
  obtain ⟨x, t0, t1, t2, t3, t4, l2, l3, l4, lS⟩ := h
  obtain ⟨r0, β, -, hβ, -, n0, R0, hY⟩ := tie_sound hS hc0 hc12 hc23 hK₂ hYbig t0
  have same : ∀ {N R : ℕ}, Tie Semi c₁ c₂ c₃ K₁ K₂ N R Y → ∃ r, N = r * β ∧ R = r ^ 2 := by
    intro N R t
    obtain ⟨r, β', -, -, -, hN, hR, hY'⟩ := tie_sound hS hc0 hc12 hc23 hK₂ hYbig t
    have hβ' : β' = β :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by rw [← hY', ← hY] : β' ^ 2 = β ^ 2)
    subst hβ'
    exact ⟨r, hN, hR⟩
  obtain ⟨r1, n1, R1⟩ := same t1
  obtain ⟨r2, n2, R2⟩ := same t2
  obtain ⟨r3, n3, R3⟩ := same t3
  obtain ⟨r4, n4, R4⟩ := same t4
  have hβ0 : 0 < β := hβ.pos
  rw [n2, n0, n1] at l2
  rw [n3, n1, n0] at l3
  rw [n4, n0, n1] at l4
  rw [R3, R4, R0, R1, R2] at lS
  have hle : r0 ≤ r3 + r1 := by
    have : r0 * β ≤ (r3 + r1) * β := by rw [add_mul]; omega
    exact Nat.le_of_mul_le_mul_right this hβ0
  obtain ⟨hh, hhdef⟩ := Nat.exists_eq_add_of_le hle
  have hH : Hh = hh * β := by
    have e0 : (r3 + r1) * β = (r0 + hh) * β := by rw [hhdef]
    have e1 : (r3 + r1) * β = r3 * β + r1 * β := by ring
    have e2 : (r0 + hh) * β = r0 * β + hh * β := by ring
    omega
  subst hH
  have hr2 : r2 = r0 + r1 + 3 * hh := by
    have : r2 * β = (r0 + r1 + 3 * hh) * β := by rw [l2]; ring
    exact Nat.eq_of_mul_eq_mul_right hβ0 this
  have hr4 : r4 = r0 + 2 * r1 + 2 * hh := by
    have : r4 * β = (r0 + 2 * r1 + 2 * hh) * β := by rw [l4]; ring
    exact Nat.eq_of_mul_eq_mul_right hβ0 this
  refine ⟨β, hh, hβ, hY, rfl, ?_⟩
  subst hr2 hr4
  have z3 : (r3 : ℤ) = r0 + hh - r1 := by
    have : (r3 : ℤ) + r1 = r0 + hh := by exact_mod_cast hhdef
    linarith
  have zS : (S : ℤ) + (r3 : ℤ) ^ 2 + ((r0 : ℤ) + 2 * r1 + 2 * hh) ^ 2
      = (r0 : ℤ) ^ 2 + 4 * (r1 : ℤ) ^ 2 + ((r0 : ℤ) + r1 + 3 * hh) ^ 2 := by exact_mod_cast lS
  rw [z3] at zS
  have : (S : ℤ) = 4 * (hh : ℤ) ^ 2 := by linear_combination zS
  exact_mod_cast this

/-- The primes needed for one block with number `h`. -/
def BlockPrimes (c₁ c₂ c₃ K₁ K₂ β h : ℕ) : Prop :=
  ∃ u v : ℕ, v ≤ u + h ∧ TiePrimes c₁ c₂ c₃ K₁ K₂ u β ∧ TiePrimes c₁ c₂ c₃ K₁ K₂ v β ∧
    TiePrimes c₁ c₂ c₃ K₁ K₂ (u + v + 3 * h) β ∧ TiePrimes c₁ c₂ c₃ K₁ K₂ (u + h - v) β ∧
    TiePrimes c₁ c₂ c₃ K₁ K₂ (u + 2 * v + 2 * h) β

/-- **Completeness of a block.** -/
theorem block_complete {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ β hh : ℕ}
    (hSemi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Semi (p * q)) (hβ : β.Prime)
    (h : BlockPrimes c₁ c₂ c₃ K₁ K₂ β hh) :
    Block Semi c₁ c₂ c₃ K₁ K₂ (hh * β) (β ^ 2) (4 * hh ^ 2) := by
  obtain ⟨u, v, hle, t0, t1, t2, t3, t4⟩ := h
  refine ⟨![u * β, v * β, (u + v + 3 * hh) * β, (u + hh - v) * β, (u + 2 * v + 2 * hh) * β,
    u ^ 2, v ^ 2, (u + v + 3 * hh) ^ 2, (u + hh - v) ^ 2, (u + 2 * v + 2 * hh) ^ 2],
    tie_complete hSemi hβ t0, tie_complete hSemi hβ t1, tie_complete hSemi hβ t2,
    tie_complete hSemi hβ t3, tie_complete hSemi hβ t4, ?_, ?_, ?_, ?_⟩
  · show (u + v + 3 * hh) * β = u * β + v * β + 3 * (hh * β)
    ring
  · show (u + hh - v) * β + v * β = u * β + hh * β
    have : u + hh - v + v = u + hh := Nat.sub_add_cancel hle
    calc (u + hh - v) * β + v * β = (u + hh - v + v) * β := by ring
      _ = (u + hh) * β := by rw [this]
      _ = u * β + hh * β := by ring
  · show (u + 2 * v + 2 * hh) * β = u * β + 2 * (v * β) + 2 * (hh * β)
    ring
  · show 4 * hh ^ 2 + (u + hh - v) ^ 2 + (u + 2 * v + 2 * hh) ^ 2
      = u ^ 2 + 4 * v ^ 2 + (u + v + 3 * hh) ^ 2
    obtain ⟨e, he⟩ : ∃ e, u + hh = v + e := ⟨u + hh - v, by omega⟩
    have hs : u + hh - v = e := by omega
    rw [hs]
    have hz : (u : ℤ) = v + e - hh := by
      have : (u : ℤ) + hh = v + e := by exact_mod_cast he
      linarith
    zify
    rw [hz]
    ring

/-- The squaring formula: one block for the unit and two for `x`. -/
def SqForm (Semi : ℕ → Prop) (c₁ c₂ c₃ K₁ K₂ x s : ℕ) : Prop :=
  ∃ y : Fin 5 → ℕ, K₂ * cutoff c₃ K₁ K₂ + 1 ≤ y 0 ∧
    Block Semi c₁ c₂ c₃ K₁ K₂ (y 1) (y 0) 4 ∧
    Block Semi c₁ c₂ c₃ K₁ K₂ (6 * y 2 + y 1) (y 0) (y 3) ∧
    Block Semi c₁ c₂ c₃ K₁ K₂ (6 * y 2 + 7 * y 1) (y 0) (y 4) ∧
    288 * x + y 3 + 192 = y 4 ∧ 864 * s + y 4 = 7 * y 3 + 168

/-- **Soundness of the squaring formula**, with no hypothesis on primes. -/
theorem sqForm_sound {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ x s : ℕ} (hS : ∀ n, Semi n → SemiT n)
    (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (h : SqForm Semi c₁ c₂ c₃ K₁ K₂ x s) : s = x ^ 2 := by
  obtain ⟨y, hY0, b1, b2, b3, e1, e2⟩ := h
  have hYbig : K₂ * cutoff c₃ K₁ K₂ < y 0 := by omega
  obtain ⟨β, h1, hβ, hY, hI, hS1⟩ := block_sound hS hc0 hc12 hc23 hK₂ hYbig b1
  have same : ∀ {Hh S : ℕ}, Block Semi c₁ c₂ c₃ K₁ K₂ Hh (y 0) S →
      ∃ hh, Hh = hh * β ∧ S = 4 * hh ^ 2 := by
    intro Hh S b
    obtain ⟨β', hh, -, hY', hH, hS'⟩ := block_sound hS hc0 hc12 hc23 hK₂ hYbig b
    have hβ' : β' = β :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by rw [← hY', ← hY] : β' ^ 2 = β ^ 2)
    subst hβ'
    exact ⟨hh, hH, hS'⟩
  obtain ⟨h2, hH2, hS2⟩ := same b2
  obtain ⟨h3, hH3, hS3⟩ := same b3
  have hβ0 : 0 < β := hβ.pos
  have hh1 : h1 = 1 := by
    have : h1 ^ 2 = 1 := by omega
    exact (Nat.pow_eq_one.mp this).resolve_right (by norm_num)
  subst hh1
  have h32 : h3 = h2 + 6 := by
    have : h3 * β = (h2 + 6) * β := by rw [add_mul]; omega
    exact Nat.eq_of_mul_eq_mul_right hβ0 this
  subst h32
  rw [hS2, hS3] at e1 e2
  have q1 : 4 * (h2 + 6) ^ 2 = 4 * h2 ^ 2 + 48 * h2 + 144 := by ring
  have hh2 : h2 = 6 * x + 1 := by omega
  subst hh2
  have q2 : 4 * (6 * x + 1 + 6) ^ 2 = 144 * x ^ 2 + 336 * x + 196 := by ring
  have q3 : 7 * (4 * (6 * x + 1) ^ 2) + 168 = 1008 * x ^ 2 + 336 * x + 196 := by ring
  omega

/-- The primes needed for the squaring formula at `x`: one prime `β` and three blocks. This is the
statement that the Green–Tao–Ziegler theorem supplies (`docs/research-2026-12-22/one-equation-tau.md`
§7); it is used only as an explicit hypothesis. -/
def Pattern (c₁ c₂ c₃ K₁ K₂ : ℕ) : Prop :=
  ∀ x : ℕ, ∃ β : ℕ, β.Prime ∧ K₂ * cutoff c₃ K₁ K₂ < β ^ 2 ∧
    BlockPrimes c₁ c₂ c₃ K₁ K₂ β 1 ∧ BlockPrimes c₁ c₂ c₃ K₁ K₂ β (6 * x + 1) ∧
    BlockPrimes c₁ c₂ c₃ K₁ K₂ β (6 * x + 7)

/-- **Completeness of the squaring formula**, given the prime pattern. -/
theorem sqForm_complete {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ : ℕ}
    (hSemi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Semi (p * q))
    (hP : Pattern c₁ c₂ c₃ K₁ K₂) (x : ℕ) : SqForm Semi c₁ c₂ c₃ K₁ K₂ x (x ^ 2) := by
  obtain ⟨β, hβ, hbig, p1, p2, p3⟩ := hP x
  have b1 := block_complete (Semi := Semi) hSemi hβ p1
  have b2 := block_complete (Semi := Semi) hSemi hβ p2
  have b3 := block_complete (Semi := Semi) hSemi hβ p3
  refine ⟨![β ^ 2, β, x * β, 4 * (6 * x + 1) ^ 2, 4 * (6 * x + 7) ^ 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show K₂ * cutoff c₃ K₁ K₂ + 1 ≤ β ^ 2
    omega
  · show Block Semi c₁ c₂ c₃ K₁ K₂ β (β ^ 2) 4
    have e1 : 1 * β = β := one_mul β
    have e2 : 4 * 1 ^ 2 = 4 := by norm_num
    rw [e1, e2] at b1
    exact b1
  · show Block Semi c₁ c₂ c₃ K₁ K₂ (6 * (x * β) + β) (β ^ 2) (4 * (6 * x + 1) ^ 2)
    have e : 6 * (x * β) + β = (6 * x + 1) * β := by ring
    rw [e]
    exact b2
  · show Block Semi c₁ c₂ c₃ K₁ K₂ (6 * (x * β) + 7 * β) (β ^ 2) (4 * (6 * x + 7) ^ 2)
    have e : 6 * (x * β) + 7 * β = (6 * x + 7) * β := by ring
    rw [e]
    exact b3
  · show 288 * x + 4 * (6 * x + 1) ^ 2 + 192 = 4 * (6 * x + 7) ^ 2
    ring
  · show 864 * x ^ 2 + 4 * (6 * x + 7) ^ 2 = 7 * (4 * (6 * x + 1) ^ 2) + 168
    ring

/-- The squaring formula defines squaring, given the prime pattern. -/
theorem sqForm_iff {Semi : ℕ → Prop} {c₁ c₂ c₃ K₁ K₂ : ℕ} (hS : ∀ n, Semi n → SemiT n)
    (hSemi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Semi (p * q))
    (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hP : Pattern c₁ c₂ c₃ K₁ K₂) (x s : ℕ) : SqForm Semi c₁ c₂ c₃ K₁ K₂ x s ↔ s = x ^ 2 :=
  ⟨sqForm_sound hS hc0 hc12 hc23 hK₂, fun h => h ▸ sqForm_complete hSemi hP x⟩

end OneEq

/-! ## Definability in a flat language with tests for prime squares and semiprimes -/

/-- Squaring applied to definable functions, from a definition of the graph of squaring. -/
theorem ldef_sq_of_def {m : ℕ} {R : Rels m} (hSq : LDef R {v : Fin 2 → ℕ | v 1 = v 0 ^ 2})
    {γ : Type} {Fh FH : (γ → ℕ) → ℕ} (hh : LFn R Fh) (hH : LFn R FH) :
    LDef R {w | FH w = Fh w ^ 2} := by
  have D := ldef_and (lfn_at (k := 2) hh 0) (ldef_and (lfn_at (k := 2) hH 1)
    (ldef_rename hSq (fun i : Fin 2 => (Sum.inr i : γ ⊕ Fin 2))))
  refine LDef.ext (ldef_exists (k := 2) (P := fun x w => x 0 = Fh w ∧ x 1 = FH w ∧
    x 1 = x 0 ^ 2) (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    show FH w = Fh w ^ 2
    rw [← h1, ← h2]; exact h3
  · intro h; exact ⟨![Fh w, FH w], rfl, rfl, h⟩

/-- Multiplication from squaring, in any flat language. -/
theorem mulDef_of_sqDef {m : ℕ} {R : Rels m} (hSq : LDef R {v : Fin 2 → ℕ | v 1 = v 0 ^ 2}) :
    LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1} := by
  have v : ∀ i : Fin 3, LFn R fun u : Fin 3 ⊕ Fin 3 → ℕ => u (Sum.inl i) := fun i => lfn_proj _
  have a : ∀ i : Fin 3, LFn R fun u : Fin 3 ⊕ Fin 3 → ℕ => u (Sum.inr i) := fun i => lfn_proj _
  have body := ldef_and (ldef_sq_of_def hSq (lfn_add (v 0) (v 1)) (a 0))
    (ldef_and (ldef_sq_of_def hSq (v 0) (a 1))
    (ldef_and (ldef_sq_of_def hSq (v 1) (a 2))
    (ldef_eq_of_lfn (a 0) (lfn_add (lfn_add (a 1) (a 2)) (lfn_smul 2 (v 2))))))
  have ex := ldef_exists (k := 3) (P := fun x w => x 0 = (w 0 + w 1) ^ 2 ∧ x 1 = w 0 ^ 2 ∧
      x 2 = w 1 ^ 2 ∧ x 0 = x 1 + x 2 + 2 * w 2) (LDef.ext body (fun _ => Iff.rfl))
  refine LDef.ext ex (fun w => ?_)
  constructor
  · rintro ⟨x, h0, h1, h2, h3⟩
    show w 2 = w 0 * w 1
    rw [h0, h1, h2] at h3
    nlinarith [h3]
  · intro h
    have h' : w 2 = w 0 * w 1 := h
    refine ⟨![(w 0 + w 1) ^ 2, w 0 ^ 2, w 1 ^ 2], rfl, rfl, rfl, ?_⟩
    show (w 0 + w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2 + 2 * w 2
    rw [h']; ring

namespace OneEq

section Def

variable {m : ℕ} {R : Rels m} {Semi : ℕ → Prop} (c₁ c₂ c₃ K₁ K₂ : ℕ)
variable (hSqD : LDef R {v : Fin 1 → ℕ | PSq (v 0)})
variable (hSemiD : LDef R {v : Fin 1 → ℕ | Semi (v 0)})
include hSqD hSemiD

/-- The tie is definable. -/
theorem ldef_tie {γ : Type} {FN FR FY : (γ → ℕ) → ℕ} (hN : LFn R FN) (hR : LFn R FR)
    (hY : LFn R FY) : LDef R {w | Tie Semi c₁ c₂ c₃ K₁ K₂ (FN w) (FR w) (FY w)} := by
  have N' := lfn_comp hN (Sum.inl : γ → γ ⊕ Fin 3)
  have R' := lfn_comp hR (Sum.inl : γ → γ ⊕ Fin 3)
  have Y' := lfn_comp hY (Sum.inl : γ → γ ⊕ Fin 3)
  have W : ∀ i : Fin 3, LFn R fun v : γ ⊕ Fin 3 → ℕ => v (Sum.inr i) := fun i => lfn_proj _
  have pair : ∀ (c : ℕ) (i : Fin 3), LDef R {v : γ ⊕ Fin 3 → ℕ | PSq (v (Sum.inr i)) ∧
      v (Sum.inr i) + 2 * c * FN (v ∘ Sum.inl) = FR (v ∘ Sum.inl) + c ^ 2 * FY (v ∘ Sum.inl)} :=
    fun c i => ldef_and (ldef_pred hSqD (W i))
      (ldef_eq_of_lfn (lfn_add (W i) (lfn_smul (2 * c) N')) (lfn_add R' (lfn_smul (c ^ 2) Y')))
  have body := ldef_and (pair c₁ 0) (ldef_and (pair c₂ 1) (pair c₃ 2))
  have ex := ldef_exists (k := 3) (P := fun W w =>
      (PSq (W 0) ∧ W 0 + 2 * c₁ * FN w = FR w + c₁ ^ 2 * FY w) ∧
      (PSq (W 1) ∧ W 1 + 2 * c₂ * FN w = FR w + c₂ ^ 2 * FY w) ∧
      (PSq (W 2) ∧ W 2 + 2 * c₃ * FN w = FR w + c₃ ^ 2 * FY w)) (LDef.ext body (fun _ => Iff.rfl))
  have U : ∀ c : ℕ, LDef R {w | PSq (FR w + c ^ 2 * FY w + 2 * c * FN w)} := fun c =>
    ldef_pred hSqD (lfn_add (lfn_add hR (lfn_smul (c ^ 2) hY)) (lfn_smul (2 * c) hN))
  exact LDef.ext (ldef_and (ldef_pred hSemiD hN) (ldef_and (ldef_le hR (lfn_smul K₁ hN))
    (ldef_and (ldef_le hY (lfn_smul K₂ hN)) (ldef_and (U c₁) (ldef_and (U c₂)
    (ldef_and (U c₃) ex)))))) (fun _ => Iff.rfl)

/-- The block is definable. -/
theorem ldef_block {γ : Type} {FH FY FS : (γ → ℕ) → ℕ} (hH : LFn R FH) (hY : LFn R FY)
    (hS : LFn R FS) : LDef R {w | Block Semi c₁ c₂ c₃ K₁ K₂ (FH w) (FY w) (FS w)} := by
  have H' := lfn_comp hH (Sum.inl : γ → γ ⊕ Fin 10)
  have Y' := lfn_comp hY (Sum.inl : γ → γ ⊕ Fin 10)
  have S' := lfn_comp hS (Sum.inl : γ → γ ⊕ Fin 10)
  have x : ∀ i : Fin 10, LFn R fun v : γ ⊕ Fin 10 → ℕ => v (Sum.inr i) := fun i => lfn_proj _
  have T : ∀ i j : Fin 10, LDef R {v : γ ⊕ Fin 10 → ℕ |
      Tie Semi c₁ c₂ c₃ K₁ K₂ (v (Sum.inr i)) (v (Sum.inr j)) (FY (v ∘ Sum.inl))} :=
    fun i j => ldef_tie c₁ c₂ c₃ K₁ K₂ hSqD hSemiD (x i) (x j) Y'
  have body := ldef_and (T 0 5) (ldef_and (T 1 6) (ldef_and (T 2 7) (ldef_and (T 3 8)
    (ldef_and (T 4 9)
    (ldef_and (ldef_eq_of_lfn (x 2) (lfn_add (lfn_add (x 0) (x 1)) (lfn_smul 3 H')))
    (ldef_and (ldef_eq_of_lfn (lfn_add (x 3) (x 1)) (lfn_add (x 0) H'))
    (ldef_and (ldef_eq_of_lfn (x 4)
        (lfn_add (lfn_add (x 0) (lfn_smul 2 (x 1))) (lfn_smul 2 H')))
      (ldef_eq_of_lfn (lfn_add (lfn_add S' (x 8)) (x 9))
        (lfn_add (lfn_add (x 5) (lfn_smul 4 (x 6))) (x 7))))))))))
  exact LDef.ext (ldef_exists (k := 10) (P := fun x w =>
      Tie Semi c₁ c₂ c₃ K₁ K₂ (x 0) (x 5) (FY w) ∧ Tie Semi c₁ c₂ c₃ K₁ K₂ (x 1) (x 6) (FY w) ∧
      Tie Semi c₁ c₂ c₃ K₁ K₂ (x 2) (x 7) (FY w) ∧ Tie Semi c₁ c₂ c₃ K₁ K₂ (x 3) (x 8) (FY w) ∧
      Tie Semi c₁ c₂ c₃ K₁ K₂ (x 4) (x 9) (FY w) ∧
      x 2 = x 0 + x 1 + 3 * FH w ∧ x 3 + x 1 = x 0 + FH w ∧
      x 4 = x 0 + 2 * x 1 + 2 * FH w ∧
      FS w + x 8 + x 9 = x 5 + 4 * x 6 + x 7) (LDef.ext body (fun _ => Iff.rfl)))
    (fun _ => Iff.rfl)

/-- The squaring formula is definable. -/
theorem ldef_sqForm : LDef R {v : Fin 2 → ℕ | SqForm Semi c₁ c₂ c₃ K₁ K₂ (v 0) (v 1)} := by
  have v : ∀ i : Fin 2, LFn R fun u : Fin 2 ⊕ Fin 5 → ℕ => u (Sum.inl i) := fun i => lfn_proj _
  have y : ∀ i : Fin 5, LFn R fun u : Fin 2 ⊕ Fin 5 → ℕ => u (Sum.inr i) := fun i => lfn_proj _
  have body := ldef_and (ldef_le (lfn_const (R := R) (K₂ * cutoff c₃ K₁ K₂ + 1)) (y 0))
    (ldef_and (ldef_block c₁ c₂ c₃ K₁ K₂ hSqD hSemiD (y 1) (y 0) (lfn_const 4))
    (ldef_and (ldef_block c₁ c₂ c₃ K₁ K₂ hSqD hSemiD (lfn_add (lfn_smul 6 (y 2)) (y 1)) (y 0) (y 3))
    (ldef_and (ldef_block c₁ c₂ c₃ K₁ K₂ hSqD hSemiD
        (lfn_add (lfn_smul 6 (y 2)) (lfn_smul 7 (y 1))) (y 0) (y 4))
    (ldef_and (ldef_eq_of_lfn (lfn_add (lfn_add (lfn_smul 288 (v 0)) (y 3)) (lfn_const 192)) (y 4))
      (ldef_eq_of_lfn (lfn_add (lfn_smul 864 (v 1)) (y 4))
        (lfn_add (lfn_smul 7 (y 3)) (lfn_const 168)))))))
  exact LDef.ext (ldef_exists (k := 5) (P := fun y w =>
      K₂ * cutoff c₃ K₁ K₂ + 1 ≤ y 0 ∧ Block Semi c₁ c₂ c₃ K₁ K₂ (y 1) (y 0) 4 ∧
      Block Semi c₁ c₂ c₃ K₁ K₂ (6 * y 2 + y 1) (y 0) (y 3) ∧
      Block Semi c₁ c₂ c₃ K₁ K₂ (6 * y 2 + 7 * y 1) (y 0) (y 4) ∧
      288 * w 0 + y 3 + 192 = y 4 ∧ 864 * w 1 + y 4 = 7 * y 3 + 168)
    (LDef.ext body (fun _ => Iff.rfl))) (fun _ => Iff.rfl)

variable (hS : ∀ n, Semi n → SemiT n)
variable (hSemi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Semi (p * q))
variable (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
variable (hP : Pattern c₁ c₂ c₃ K₁ K₂)
include hS hSemi hc0 hc12 hc23 hK₂ hP

/-- **Squaring is existentially definable** from tests for prime squares and semiprimes, given the
prime pattern. -/
theorem sqDef_of_pattern : LDef R {v : Fin 2 → ℕ | v 1 = v 0 ^ 2} :=
  LDef.ext (ldef_sqForm c₁ c₂ c₃ K₁ K₂ hSqD hSemiD)
    (fun v => sqForm_iff hS hSemi hc0 hc12 hc23 hK₂ hP (v 0) (v 1))

/-- **Multiplication is existentially definable** from tests for prime squares and semiprimes,
given the prime pattern. -/
theorem mulDef_of_pattern : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  mulDef_of_sqDef (sqDef_of_pattern c₁ c₂ c₃ K₁ K₂ hSqD hSemiD hS hSemi hc0 hc12 hc23 hK₂ hP)

/-- **Undecidability** of finite systems of linear equations with tests for prime squares and
semiprimes, given the prime pattern. -/
theorem undecidable_of_pattern : ¬ ComputablePred (LSolvable R) :=
  undecidable_of_mulDef
    (mulDef_of_pattern c₁ c₂ c₃ K₁ K₂ hSqD hSemiD hS hSemi hc0 hc12 hc23 hK₂ hP)

end Def

/-! ### The divisor function: the levels `τ = 3` and `τ = 4` -/

/-- `τ(n) = 2` exactly when `n` is prime. -/
theorem card_divisors_eq_two_iff (n : ℕ) : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [hn0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hn1)
    have heq : ({1, n} : Finset ℕ) = n.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h, hcard])
    refine Nat.prime_def.2 ⟨by omega, fun d hd => ?_⟩
    have : d ∈ n.divisors := Nat.mem_divisors.2 ⟨hd, hn0⟩
    rw [← heq] at this
    simpa using this
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair (Ne.symm hp.one_lt.ne')

theorem card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- Splitting off a prime power: `τ(pᵏ m) = (k + 1) τ(m)`. -/
theorem card_divisors_split {n : ℕ} (hn : 2 ≤ n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ ¬ p ∣ m ∧ n = p ^ k * m ∧
      n.divisors.card = (k + 1) * m.divisors.card := by
  obtain ⟨p, hp, hpn⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  obtain ⟨k, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso
      apply hpm
      rw [pow_zero, one_mul] at hnm
      rw [← hnm]; exact hpn
    · exact h
  have hcop : Nat.Coprime (p ^ k) m := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).pow_left k
  refine ⟨p, k, m, hp, hk, hpm, hnm, ?_⟩
  rw [hnm, hcop.card_divisors_mul, card_divisors_prime_pow hp]

theorem two_le_of_card_divisors {n t : ℕ} (h : n.divisors.card = t) (ht : 2 ≤ t) : 2 ≤ n := by
  by_contra hn
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · simp at h; omega
  · simp at h; omega

/-- `τ(n) = 3` exactly when `n` is the square of a prime. -/
theorem card_divisors_eq_three_iff (n : ℕ) : n.divisors.card = 3 ↔ PSq n := by
  constructor
  · intro h
    obtain ⟨p, k, m, hp, hk, -, hnm, hcard⟩ := card_divisors_split (two_le_of_card_divisors h (by norm_num))
    rw [h] at hcard
    have ht : m.divisors.card = 1 := by
      rcases Nat.lt_or_ge m.divisors.card 2 with h2 | h2
      · have : m.divisors.card = 0 ∨ m.divisors.card = 1 := by omega
        rcases this with h0 | h1
        · rw [h0] at hcard; omega
        · exact h1
      · have : 2 * 2 ≤ (k + 1) * m.divisors.card := Nat.mul_le_mul (by omega) h2
        omega
    rw [ht] at hcard
    have hm : m = 1 := (Nat.divisors_card_eq_one_iff m).mp ht
    have hk2 : k = 2 := by omega
    subst hm hk2
    exact ⟨p, hp, by rw [hnm]; ring⟩
  · rintro ⟨p, hp, rfl⟩
    exact card_divisors_prime_pow hp 2

/-- `τ(n) = 4` only for products of two distinct primes and cubes of primes. -/
theorem semiT_of_card_four {n : ℕ} (h : n.divisors.card = 4) : SemiT n := by
  obtain ⟨p, k, m, hp, hk, hpm, hnm, hcard⟩ :=
    card_divisors_split (two_le_of_card_divisors h (by norm_num))
  rw [h] at hcard
  rcases Nat.lt_or_ge m.divisors.card 4 with h4 | h4
  · have : m.divisors.card = 0 ∨ m.divisors.card = 1 ∨ m.divisors.card = 2
        ∨ m.divisors.card = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · rw [h0] at hcard; omega
    · rw [h1] at hcard
      have hm : m = 1 := (Nat.divisors_card_eq_one_iff m).mp h1
      have hk3 : k = 3 := by omega
      subst hm hk3
      exact Or.inr ⟨p, hp, by rw [hnm]; ring⟩
    · rw [h2] at hcard
      have hm : m.Prime := (card_divisors_eq_two_iff m).mp h2
      have hk1 : k = 1 := by omega
      subst hk1
      refine Or.inl ⟨p, m, hp, hm, ?_, by rw [hnm]; ring⟩
      rintro rfl
      exact hpm dvd_rfl
    · rw [h3] at hcard; omega
  · have : 2 * 4 ≤ (k + 1) * m.divisors.card := Nat.mul_le_mul (by omega) h4
    omega

theorem card_divisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).divisors.card = 4 := by
  rw [((Nat.coprime_primes hp hq).mpr hne).card_divisors_mul,
    (card_divisors_eq_two_iff p).mpr hp, (card_divisors_eq_two_iff q).mpr hq]

end OneEq

/-- `τ(x) = 3` (symbol `0`) and `τ(x) = 4` (symbol `1`); the second argument is not used. -/
def RTau34 : Rels 2 := fun r x _ => (r = 0 ∧ x.divisors.card = 3) ∨ (r = 1 ∧ x.divisors.card = 4)

theorem ldef_psq_tau34 : LDef RTau34 {v : Fin 1 → ℕ | OneEq.PSq (v 0)} :=
  LDef.ext (ldef_atom (LAtom.rel 0 0 0)) (fun v => by
    show ((0 : Fin 2) = 0 ∧ (v 0).divisors.card = 3) ∨ ((0 : Fin 2) = 1 ∧ (v 0).divisors.card = 4)
      ↔ OneEq.PSq (v 0)
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (OneEq.card_divisors_eq_three_iff _).mp h
      · exact absurd h (by decide)
    · intro h
      exact Or.inl ⟨rfl, (OneEq.card_divisors_eq_three_iff _).mpr h⟩)

theorem ldef_four_tau34 : LDef RTau34 {v : Fin 1 → ℕ | (v 0).divisors.card = 4} :=
  LDef.ext (ldef_atom (LAtom.rel 1 0 0)) (fun v => by
    show ((1 : Fin 2) = 0 ∧ (v 0).divisors.card = 3) ∨ ((1 : Fin 2) = 1 ∧ (v 0).divisors.card = 4)
      ↔ (v 0).divisors.card = 4
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · intro h
      exact Or.inr ⟨rfl, h⟩)

/-- **Linear equations with the tests `τ(x) = 3` and `τ(x) = 4` are undecidable**, given the prime
pattern `OneEq.Pattern` (a consequence of the Green–Tao–Ziegler theorem for suitable constants; not
formalized). No algorithm decides whether a finite system of formulas `x + y = z`, `x = c`,
`τ(x) = 3`, `τ(x) = 4` has a solution in `ℕ`. -/
theorem tau34_undecidable {c₁ c₂ c₃ K₁ K₂ : ℕ} (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK₂ : 0 < K₂) (hP : OneEq.Pattern c₁ c₂ c₃ K₁ K₂) : ¬ ComputablePred (LSolvable RTau34) :=
  OneEq.undecidable_of_pattern c₁ c₂ c₃ K₁ K₂ ldef_psq_tau34 ldef_four_tau34
    (fun _ h => OneEq.semiT_of_card_four h)
    (fun _ _ hp hq hne => OneEq.card_divisors_mul_primes hp hq hne) hc0 hc12 hc23 hK₂ hP

end FlatLang
