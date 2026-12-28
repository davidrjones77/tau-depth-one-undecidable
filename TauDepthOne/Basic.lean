/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.DPRM.HilbertTenth

/-!
# Terms, equations and their coding

Terms are built from variables, numerals, `+` and one unary function symbol. Read as `τ`, the number
of divisors (with `τ(0) = 0`), they are the `(+, τ)`-terms; read as `σ + φ`, the `(+, σ + φ)`-terms.
An equation is a pair of terms. The *depth* of a term counts nested applications of the unary
symbol; the main theorems concern equations whose two sides have depth at most one.

Equations over `ℕ`-indexed variables are coded by an explicit bijection with `ℕ`
(`TauDepthOne.Tm.encodeNat`), which makes them data for `ComputablePred` and `REPred`.
-/

namespace TauDepthOne

/-- Terms built from variables, numerals, `+` and one unary function symbol `app`. `Tm.evalTau`
reads `app` as `τ`; `TauDepthOne.evalF f` reads it as an arbitrary function `f`. -/
inductive Tm (ι : Type) where
  | var : ι → Tm ι
  | num : ℕ → Tm ι
  | add : Tm ι → Tm ι → Tm ι
  | app : Tm ι → Tm ι

/-- An equation between two terms. -/
structure Eqn (ι : Type) where
  lhs : Tm ι
  rhs : Tm ι

namespace Tm

/-- Value of a term, with `τ(n) = n.divisors.card`. -/
def evalTau (w : ℕ → ℕ) : Tm ℕ → ℕ
  | var i => w i
  | num n => n
  | add a b => a.evalTau w + b.evalTau w
  | app a => (a.evalTau w).divisors.card

/-- Nesting depth of the unary symbol in a term. -/
def depth {κ : Type} : Tm κ → ℕ
  | var _ => 0
  | num _ => 0
  | add a b => max a.depth b.depth
  | app a => a.depth + 1

/-! ## Terms and equations as data -/

/-- An explicit coding of terms by natural numbers:
`var x ↦ 4x`, `num n ↦ 4n + 1`, `a + b ↦ 4·⟨a, b⟩ + 2`, `app a ↦ 4a + 3`. -/
def encodeNat : Tm ℕ → ℕ
  | var x => 4 * x
  | num n => 4 * n + 1
  | add a b => 4 * Nat.pair (encodeNat a) (encodeNat b) + 2
  | app a => 4 * encodeNat a + 3

/-- The inverse of `encodeNat`. -/
def decodeNat (n : ℕ) : Tm ℕ :=
  if _ : n % 4 = 0 then var (n / 4)
  else if _ : n % 4 = 1 then num (n / 4)
  else if _ : n % 4 = 2 then
    have h : n / 4 < n := by omega
    have : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    add (decodeNat (n / 4).unpair.1) (decodeNat (n / 4).unpair.2)
  else
    have : n / 4 < n := by omega
    app (decodeNat (n / 4))

theorem decodeNat_encodeNat : ∀ t : Tm ℕ, decodeNat (encodeNat t) = t
  | var x => by
      rw [encodeNat, decodeNat, dite_eq_left (by omega)]
      congr 1; omega
  | num n => by
      rw [encodeNat, decodeNat, dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; omega
  | add a b => by
      have h : (4 * Nat.pair (encodeNat a) (encodeNat b) + 2) / 4
          = Nat.pair (encodeNat a) (encodeNat b) := by omega
      rw [encodeNat, decodeNat, dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      simp only [h, Nat.unpair_pair, decodeNat_encodeNat a, decodeNat_encodeNat b]
  | app a => by
      have h : (4 * encodeNat a + 3) / 4 = encodeNat a := by omega
      rw [encodeNat, decodeNat, dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      simp only [h, decodeNat_encodeNat a]

theorem encodeNat_decodeNat (n : ℕ) : encodeNat (decodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decodeNat]
    split_ifs with h0 h1 h2
    · simp only [encodeNat]; omega
    · simp only [encodeNat]; omega
    · have hlt : n / 4 < n := by omega
      simp only [encodeNat]
      rw [ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) hlt),
        ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) hlt), Nat.pair_unpair]
      omega
    · have hlt : n / 4 < n := by omega
      simp only [encodeNat]
      rw [ih _ hlt]
      omega

/-- Terms over `ℕ`-indexed variables are in bijection with `ℕ`; `Primcodable` follows. -/
instance : Denumerable (Tm ℕ) :=
  Denumerable.mk' ⟨encodeNat, decodeNat, decodeNat_encodeNat, encodeNat_decodeNat⟩

theorem primrec_var : Primrec (var : ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).of_eq fun _ => rfl)

theorem primrec_num : Primrec (num : ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)).of_eq fun _ => rfl)

theorem primrec_add : Primrec₂ (add : Tm ℕ → Tm ℕ → Tm ℕ) :=
  Primrec₂.encode_iff.1
    ((Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
            (Primrec.encode.comp Primrec.snd)))
        (Primrec.const 2)).of_eq fun _ => rfl)

theorem primrec_app : Primrec (app : Tm ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 3)).of_eq fun _ => rfl)

end Tm

/-- An equation is a pair of terms. -/
def Eqn.equivProd : Eqn ℕ ≃ Tm ℕ × Tm ℕ where
  toFun e := (e.lhs, e.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (Eqn ℕ) := Primcodable.ofEquiv _ Eqn.equivProd

theorem Eqn.primrec_mk {α : Type} [Primcodable α] {f g : α → Tm ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (⟨f a, g a⟩ : Eqn ℕ) :=
  (Primrec.of_equiv_iff Eqn.equivProd).1 ((hf.pair hg).of_eq fun _ => rfl)

/-- Non-computability transfers along a computable map. -/
theorem not_computablePred_of_reduce {α : Type} [Primcodable α] {P : α → Prop} {Q : ℕ → Prop}
    (f : ℕ → α) (hf : Computable f) (hPQ : ∀ n, P (f n) ↔ Q n) (hQ : ¬ ComputablePred Q) :
    ¬ ComputablePred P := by
  intro hc
  apply hQ
  obtain ⟨g, hg, hge⟩ := ComputablePred.computable_iff.mp hc
  refine ComputablePred.computable_iff.mpr ⟨fun n => g (f n), hg.comp hf, ?_⟩
  funext n
  have := congrFun hge (f n)
  simp only at this ⊢
  rw [← this]
  exact propext (hPQ n).symm

end TauDepthOne
