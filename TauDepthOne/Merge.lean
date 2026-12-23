/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Tie

/-!
# From tests at fixed levels to one equation of nesting depth one

A condition `l = r` between terms is *bounded below* when `r ≤ l + 4` under every assignment.
Finitely many bounded-below conditions are equivalent to one equation: with weights
`W = 20 T + 1` (where `T` is the total weight of the conditions after it), a weighted sum of the
differences vanishes only if every difference vanishes (`FlatLang.OneEq.wmerge_eq_iff`). Modulo 5
the first difference is divisible by 5, so it is not in `{-4, …, -1}`; if it is positive, the sum
is positive.

A `Kit` packages what a unary function `f` must provide: a one-sided test for powers of two (for an
equality gadget) and two level tests. `FlatLang.OneEq.mergeEq_iff` turns every finite system of
linear equations and level tests into one equation in `+` and `f` of nesting depth at most one
(`FlatLang.OneEq.depth_mergeEq`), by a primitive recursive map (`FlatLang.OneEq.primrec_mergeEq`).

For `τ` (`FlatLang.OneEq.tauKit`: `τ(2n) = τ(n) + 1` exactly at the powers of two, levels `τ = 3`
and `τ = 4`) this gives the main theorems in terms of the prime pattern `FlatLang.OneEq.Pattern`:
`FlatLang.single_depth_one_tau_undecidable`, `FlatLang.single_depth_one_tau_re` and
`FlatLang.single_depth_one_tau_param_undecidable`.
-/

open PSH10

namespace FlatLang

namespace OneEq

/-! ### Powers of two -/

/-- Two powers of two add up to a power of two only when they are equal. -/
theorem two_pow_add_two_pow {i j k : ℕ} (h : 2 ^ i + 2 ^ j = 2 ^ k) : i = j := by
  have key : ∀ a b : ℕ, a < b → 2 ^ a + 2 ^ b ≠ 2 ^ k := by
    intro a b hab h'
    have ha : 0 < 2 ^ a := Nat.two_pow_pos a
    have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
    have h2 : 2 ^ b < 2 ^ k := by omega
    have h3 : 2 ^ k < 2 ^ (b + 1) := by rw [pow_succ]; omega
    have h4 : b < k := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    have h5 : k < b + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    omega
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd (by rw [add_comm]; exact h) (key j i hij)

/-- The auxiliary value of the equality gadget: `a + wit a + 1 = 2 ^ (a + 1)`. -/
def wit (a : ℕ) : ℕ := 2 ^ (a + 1) - a - 1

theorem wit_spec (a : ℕ) : a + wit a + 1 = 2 ^ (a + 1) := by
  have h := Nat.lt_two_pow_self (n := a + 1)
  unfold wit
  omega

/-! ### Weighted merging -/

/-- Evaluation of a term with a unary function `f` in place of `τ`. -/
def evalF (f : ℕ → ℕ) (w : ℕ → ℕ) : Tm ℕ → ℕ
  | Tm.var i => w i
  | Tm.num n => n
  | Tm.add a b => evalF f w a + evalF f w b
  | Tm.tau a => f (evalF f w a)

/-- `n` copies of `t` added up. -/
def smul : ℕ → Tm ℕ → Tm ℕ
  | 0, _ => Tm.num 0
  | n + 1, t => Tm.add (smul n t) t

theorem evalF_smul (f : ℕ → ℕ) (w : ℕ → ℕ) (n : ℕ) (t : Tm ℕ) :
    evalF f w (smul n t) = n * evalF f w t := by
  induction n with
  | zero => simp [smul, evalF]
  | succ n ih => simp only [smul, evalF, ih]; ring

/-- One step of the weighted merge. -/
def wstep (c : Tm ℕ × Tm ℕ) (m : ℕ × Tm ℕ × Tm ℕ) : ℕ × Tm ℕ × Tm ℕ :=
  (25 * m.1 + 1, Tm.add (smul (20 * m.1 + 1) c.1) (smul 5 m.2.1),
    Tm.add (smul (20 * m.1 + 1) c.2) (smul 5 m.2.2))

/-- The weighted merge of a list of conditions: total weight and the two sides. -/
def wmerge (cs : List (Tm ℕ × Tm ℕ)) : ℕ × Tm ℕ × Tm ℕ :=
  cs.foldr wstep (0, Tm.num 0, Tm.num 0)

theorem wstep_le {T W l r L R : ℕ} (hW : W = 20 * T + 1) (hc : r ≤ l + 4) (ih : R ≤ L + 4 * T) :
    W * r + 5 * R ≤ W * l + 5 * L + 4 * (25 * T + 1) := by
  have h1 : W * r ≤ W * (l + 4) := Nat.mul_le_mul_left _ hc
  have h2 : W * (l + 4) = W * l + 4 * W := by ring
  omega

theorem wstep_eq {T W l r L R : ℕ} (hW : W = 20 * T + 1) (hc : r ≤ l + 4) (ih : R ≤ L + 4 * T)
    (h : W * l + 5 * L = W * r + 5 * R) : l = r ∧ L = R := by
  rcases Nat.lt_trichotomy l r with hlt | heq | hgt
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, r = l + j := ⟨r - l, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hj4 : j ≤ 4 := by omega
    have e : W * (l + j) = W * l + W * j := Nat.mul_add _ _ _
    interval_cases j <;> omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · exfalso
    have h1 : W * (r + 1) ≤ W * l := Nat.mul_le_mul_left _ hgt
    have h2 : W * (r + 1) = W * r + W := by ring
    omega

theorem wmerge_le (f : ℕ → ℕ) (w : ℕ → ℕ) (cs : List (Tm ℕ × Tm ℕ))
    (h : ∀ c ∈ cs, evalF f w c.2 ≤ evalF f w c.1 + 4) :
    evalF f w (wmerge cs).2.2 ≤ evalF f w (wmerge cs).2.1 + 4 * (wmerge cs).1 := by
  induction cs with
  | nil => simp [wmerge, evalF]
  | cons c cs ih =>
    have ih' := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c (List.mem_cons_self ..)
    simp only [wmerge, List.foldr_cons, wstep, evalF, evalF_smul] at ih' ⊢
    exact wstep_le rfl hc ih'

/-- **Weighted merging.** If every condition is bounded below, the merged equation holds exactly
when every condition holds. -/
theorem wmerge_eq_iff (f : ℕ → ℕ) (w : ℕ → ℕ) (cs : List (Tm ℕ × Tm ℕ))
    (h : ∀ c ∈ cs, evalF f w c.2 ≤ evalF f w c.1 + 4) :
    evalF f w (wmerge cs).2.1 = evalF f w (wmerge cs).2.2 ↔
      ∀ c ∈ cs, evalF f w c.1 = evalF f w c.2 := by
  induction cs with
  | nil => simp [wmerge, evalF]
  | cons c cs ih =>
    have h' : ∀ c' ∈ cs, evalF f w c'.2 ≤ evalF f w c'.1 + 4 :=
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have ih' := ih h'
    have ile := wmerge_le f w cs h'
    have hc := h c (List.mem_cons_self ..)
    simp only [wmerge, List.foldr_cons, wstep, evalF, evalF_smul, List.mem_cons,
      forall_eq_or_imp] at ih' ile ⊢
    constructor
    · intro H
      obtain ⟨e1, e2⟩ := wstep_eq rfl hc ile H
      exact ⟨e1, ih'.mp e2⟩
    · rintro ⟨e1, e2⟩
      rw [e1, ih'.mpr e2]

/-! ### The divisor function at `2n` -/

theorem card_divisors_two_pow_mul (k m : ℕ) (hm : Odd m) :
    (2 ^ k * m).divisors.card = (k + 1) * m.divisors.card := by
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  rw [hcop.card_divisors_mul, card_divisors_prime_pow Nat.prime_two]

/-- `τ(n) + 1 ≤ τ(2n)` for `n ≥ 1`. -/
theorem tau_two_mul_ge {n : ℕ} (hn : 1 ≤ n) : n.divisors.card + 1 ≤ (n + n).divisors.card := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [show 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m by ring, card_divisors_two_pow_mul k m hm,
    card_divisors_two_pow_mul (k + 1) m hm]
  have hpos : 1 ≤ m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by rintro rfl; simp at hm)⟩
  have e : (k + 1 + 1) * m.divisors.card = (k + 1) * m.divisors.card + m.divisors.card := by ring
  omega

/-- `τ(2n) = τ(n) + 1` exactly when `n` is a power of `2` (for `n ≥ 1`). -/
theorem tau_two_mul_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    (n + n).divisors.card = n.divisors.card + 1 ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [show 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m by ring, card_divisors_two_pow_mul k m hm,
    card_divisors_two_pow_mul (k + 1) m hm]
  have e : (k + 1 + 1) * m.divisors.card = (k + 1) * m.divisors.card + m.divisors.card := by ring
  constructor
  · intro h
    have h1 : m.divisors.card = 1 := by omega
    have hm1 : m = 1 := (Nat.divisors_card_eq_one_iff m).mp h1
    exact ⟨k, by rw [hm1, mul_one]⟩
  · rintro ⟨j, hj⟩
    have hdvd : m ∣ 2 ^ j := ⟨2 ^ k, by rw [← hj]; ring⟩
    have hc : Nat.Coprime m (2 ^ j) :=
      Nat.Coprime.pow_right j (Nat.coprime_two_left.mpr hm).symm
    have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
    subst hm1
    simp

/-! ### The kit of a unary function, and the single equation of a system -/

/-- What a unary function `f` must provide, as terms: a one-sided test for powers of two, and the
right sides of two level tests `f(t) = lvR j t` (`j = 0, 1`) that are bounded below. -/
structure Kit where
  /-- the function -/
  f : ℕ → ℕ
  /-- left side of the power-of-two test -/
  tL : Tm ℕ → Tm ℕ
  /-- right side of the power-of-two test -/
  tR : Tm ℕ → Tm ℕ
  /-- value of the left side -/
  PL : ℕ → ℕ
  /-- value of the right side -/
  PR : ℕ → ℕ
  tL_eval : ∀ (w : ℕ → ℕ) (t : Tm ℕ), evalF f w (tL t) = PL (evalF f w t)
  tR_eval : ∀ (w : ℕ → ℕ) (t : Tm ℕ), evalF f w (tR t) = PR (evalF f w t)
  P_le : ∀ n : ℕ, 1 ≤ n → PR n ≤ PL n
  P_iff : ∀ n : ℕ, 1 ≤ n → (PL n = PR n ↔ ∃ k, n = 2 ^ k)
  /-- right side of the level test number `j` -/
  lvR : ℕ → Tm ℕ → Tm ℕ
  /-- value of the right side -/
  VR : ℕ → ℕ → ℕ
  lvR_eval : ∀ (w : ℕ → ℕ) (j : ℕ) (t : Tm ℕ), evalF f w (lvR j t) = VR j (evalF f w t)
  V_le : ∀ (r : Fin 2) (n : ℕ), VR r n ≤ f n + 4
  tL_depth : ∀ t : Tm ℕ, t.depth = 0 → (tL t).depth ≤ 1
  tR_depth : ∀ t : Tm ℕ, t.depth = 0 → (tR t).depth ≤ 1
  lvR_depth : ∀ (j : ℕ) (t : Tm ℕ), t.depth = 0 → (lvR j t).depth ≤ 1
  tL_prim : Primrec tL
  tR_prim : Primrec tR
  lvR_prim : Primrec₂ lvR

section Merge

variable (K : Kit)

/-- The argument `A + C + 1` of the equality gadget. -/
def gadN (A C : Tm ℕ) : Tm ℕ := Tm.add (Tm.add A C) (Tm.num 1)

/-- The three power-of-two conditions of the equality gadget for `A = B`. -/
def gadConds (A B C : Tm ℕ) : List (Tm ℕ × Tm ℕ) :=
  [(K.tL (gadN A C), K.tR (gadN A C)), (K.tL (gadN B C), K.tR (gadN B C)),
    (K.tL (Tm.add (gadN A C) (gadN B C)), K.tR (Tm.add (gadN A C) (gadN B C)))]

/-- Left side of a linear atom (`num 0` for a level test). Variable `x` becomes `var (2 x)`. -/
def atomA : LAtom 2 ℕ → Tm ℕ :=
  LAtom.lift (fun p => Tm.add (Tm.var (2 * p.1)) (Tm.var (2 * p.2.1)))
    (fun p => Tm.var (2 * p.1)) (fun _ => Tm.num 0)

/-- Right side of a linear atom (`num 0` for a level test). -/
def atomB : LAtom 2 ℕ → Tm ℕ :=
  LAtom.lift (fun p => Tm.var (2 * p.2.2)) (fun p => Tm.num p.2) (fun _ => Tm.num 0)

/-- The new variable of an atom: the odd index `2 * (code of the atom) + 1`. -/
def atomC (a : LAtom 2 ℕ) : Tm ℕ := Tm.var (2 * Encodable.encode a + 1)

/-- The level condition of an atom (`0 = 0` for a linear atom). -/
def atomLv : LAtom 2 ℕ → Tm ℕ × Tm ℕ :=
  LAtom.lift (fun _ => (Tm.num 0, Tm.num 0)) (fun _ => (Tm.num 0, Tm.num 0))
    (fun p => (Tm.tau (Tm.var (2 * p.2.1)), K.lvR p.1 (Tm.var (2 * p.2.1))))

/-- The four conditions of an atom. -/
def conds (a : LAtom 2 ℕ) : List (Tm ℕ × Tm ℕ) :=
  atomLv K a :: gadConds K (atomA a) (atomB a) (atomC a)

/-- **The single equation of a system.** -/
def mergeEq (S : List (LAtom 2 ℕ)) : Eqn ℕ :=
  ⟨(wmerge (S.flatMap (conds K))).2.1, (wmerge (S.flatMap (conds K))).2.2⟩

theorem evalF_gadN (w : ℕ → ℕ) (A C : Tm ℕ) :
    evalF K.f w (gadN A C) = evalF K.f w A + evalF K.f w C + 1 := rfl

/-- Every condition is bounded below. -/
theorem conds_le (w : ℕ → ℕ) (a : LAtom 2 ℕ) :
    ∀ c ∈ conds K a, evalF K.f w c.2 ≤ evalF K.f w c.1 + 4 := by
  intro c hc
  simp only [conds, gadConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · cases a with
    | add x y z => exact Nat.zero_le _
    | const x c => exact Nat.zero_le _
    | rel r x y =>
      show evalF K.f w (K.lvR r _) ≤ K.f (evalF K.f w _) + 4
      rw [K.lvR_eval]
      exact K.V_le _ _
  · show evalF K.f w (K.tR _) ≤ evalF K.f w (K.tL _) + 4
    rw [K.tL_eval, K.tR_eval, evalF_gadN]
    have := K.P_le (evalF K.f w (atomA a) + evalF K.f w (atomC a) + 1) (by omega)
    omega
  · show evalF K.f w (K.tR _) ≤ evalF K.f w (K.tL _) + 4
    rw [K.tL_eval, K.tR_eval, evalF_gadN]
    have := K.P_le (evalF K.f w (atomB a) + evalF K.f w (atomC a) + 1) (by omega)
    omega
  · show evalF K.f w (K.tR _) ≤ evalF K.f w (K.tL _) + 4
    rw [K.tL_eval, K.tR_eval]
    have := K.P_le (evalF K.f w (Tm.add (gadN (atomA a) (atomC a)) (gadN (atomB a) (atomC a))))
      (by simp only [evalF, gadN]; omega)
    omega

/-- The three gadget conditions force the two sides to be equal. -/
theorem eq_of_gadConds {w : ℕ → ℕ} {A B C : Tm ℕ}
    (h : ∀ c ∈ gadConds K A B C, evalF K.f w c.1 = evalF K.f w c.2) :
    evalF K.f w A = evalF K.f w B := by
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [K.tL_eval, K.tR_eval] at h1 h2 h3
  obtain ⟨i, hi⟩ := (K.P_iff _ (by rw [evalF_gadN]; omega)).mp h1
  obtain ⟨j, hj⟩ := (K.P_iff _ (by rw [evalF_gadN]; omega)).mp h2
  obtain ⟨k, hk⟩ := (K.P_iff _ (by simp only [evalF, gadN]; omega)).mp h3
  have hk' : evalF K.f w (gadN A C) + evalF K.f w (gadN B C) = 2 ^ k := hk
  have hij : i = j := two_pow_add_two_pow (k := k) (by rw [← hi, ← hj]; exact hk')
  subst hij
  rw [evalF_gadN] at hi hj
  omega

/-- With the witness `wit`, the three gadget conditions hold when the two sides are equal. -/
theorem gadConds_of_eq {w : ℕ → ℕ} {A B C : Tm ℕ} (hAB : evalF K.f w A = evalF K.f w B)
    (hC : evalF K.f w C = wit (evalF K.f w A)) :
    ∀ c ∈ gadConds K A B C, evalF K.f w c.1 = evalF K.f w c.2 := by
  have hA : evalF K.f w (gadN A C) = 2 ^ (evalF K.f w A + 1) := by
    rw [evalF_gadN, hC]; exact wit_spec _
  have hB : evalF K.f w (gadN B C) = 2 ^ (evalF K.f w A + 1) := by
    rw [evalF_gadN, ← hAB, hC]; exact wit_spec _
  have hp : 1 ≤ 2 ^ (evalF K.f w A + 1) := Nat.one_le_two_pow
  intro c hc
  simp only [gadConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · show evalF K.f w (K.tL _) = evalF K.f w (K.tR _)
    rw [K.tL_eval, K.tR_eval, hA]
    exact (K.P_iff _ hp).mpr ⟨_, rfl⟩
  · show evalF K.f w (K.tL _) = evalF K.f w (K.tR _)
    rw [K.tL_eval, K.tR_eval, hB]
    exact (K.P_iff _ hp).mpr ⟨_, rfl⟩
  · show evalF K.f w (K.tL _) = evalF K.f w (K.tR _)
    rw [K.tL_eval, K.tR_eval]
    have e : evalF K.f w (Tm.add (gadN A C) (gadN B C))
        = 2 ^ (evalF K.f w A + 1) + 2 ^ (evalF K.f w A + 1) := by
      show evalF K.f w (gadN A C) + evalF K.f w (gadN B C) = _
      rw [hA, hB]
    rw [e]
    exact (K.P_iff _ (by omega)).mpr ⟨evalF K.f w A + 2, by ring⟩

/-- `atomA` only reads the original variables. -/
theorem atomA_congr {w w' : ℕ → ℕ} (h : ∀ x, w (2 * x) = w' (2 * x)) (a : LAtom 2 ℕ) :
    evalF K.f w (atomA a) = evalF K.f w' (atomA a) := by
  cases a with
  | add x y z =>
    show w (2 * x) + w (2 * y) = w' (2 * x) + w' (2 * y)
    rw [h, h]
  | const x c => exact h x
  | rel r x y => rfl

/-- The assignment that agrees with `w₀` on the even indices and gives the new variable of each
atom `a` the value `wit (val a)`. -/
def extW (val : LAtom 2 ℕ → ℕ) (w₀ : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j % 2 = 0 then w₀ (j / 2)
  else (Encodable.decode (α := LAtom 2 ℕ) (j / 2)).elim 1 (fun a => wit (val a))

theorem extW_even (val : LAtom 2 ℕ → ℕ) (w₀ : ℕ → ℕ) (x : ℕ) : extW val w₀ (2 * x) = w₀ x := by
  unfold extW
  split_ifs with h0
  · congr 1
    omega
  · omega

theorem extW_odd (val : LAtom 2 ℕ → ℕ) (w₀ : ℕ → ℕ) (a : LAtom 2 ℕ) :
    extW val w₀ (2 * Encodable.encode a + 1) = wit (val a) := by
  have h : (2 * Encodable.encode a + 1) / 2 = Encodable.encode a := by omega
  unfold extW
  split_ifs with h0
  · omega
  · rw [h, Encodable.encodek]
    rfl

variable {K} {R : Rels 2} (hV : ∀ (r : Fin 2) (n y : ℕ), K.f n = K.VR r n ↔ R r n y)
include hV

/-- If the four conditions of an atom hold, the atom holds. -/
theorem holds_of_conds {w : ℕ → ℕ} {a : LAtom 2 ℕ}
    (h : ∀ c ∈ conds K a, evalF K.f w c.1 = evalF K.f w c.2) :
    a.Holds R (fun x => w (2 * x)) := by
  have hg : evalF K.f w (atomA a) = evalF K.f w (atomB a) :=
    eq_of_gadConds K (fun c hc => h c (List.mem_cons_of_mem _ hc))
  have hl := h _ (List.mem_cons_self ..)
  cases a with
  | add x y z => exact hg
  | const x c => exact hg
  | rel r x y =>
    have hl' : K.f (w (2 * x)) = evalF K.f w (K.lvR r (Tm.var (2 * x))) := hl
    rw [K.lvR_eval] at hl'
    exact (hV r _ _).mp hl'

/-- If an atom holds and its new variable has the witness value, its four conditions hold. -/
theorem conds_of_holds {w : ℕ → ℕ} {a : LAtom 2 ℕ} (ha : a.Holds R (fun x => w (2 * x)))
    (hC : evalF K.f w (atomC a) = wit (evalF K.f w (atomA a))) :
    ∀ c ∈ conds K a, evalF K.f w c.1 = evalF K.f w c.2 := by
  have hAB : evalF K.f w (atomA a) = evalF K.f w (atomB a) := by
    cases a with
    | add x y z => exact ha
    | const x c => exact ha
    | rel r x y => rfl
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · cases a with
    | add x y z => rfl
    | const x c => rfl
    | rel r x y =>
      show K.f (w (2 * x)) = evalF K.f w (K.lvR r (Tm.var (2 * x)))
      rw [K.lvR_eval]
      exact (hV r _ _).mpr ha
  · exact gadConds_of_eq K hAB hC c hc

/-- **A system is solvable exactly when its single equation is.** -/
theorem mergeEq_iff (S : List (LAtom 2 ℕ)) :
    LSolvable R S ↔
      ∃ w : ℕ → ℕ, evalF K.f w (mergeEq K S).lhs = evalF K.f w (mergeEq K S).rhs := by
  have hle : ∀ w : ℕ → ℕ, ∀ c ∈ S.flatMap (conds K),
      evalF K.f w c.2 ≤ evalF K.f w c.1 + 4 := by
    intro w c hc
    obtain ⟨a, -, hca⟩ := List.mem_flatMap.mp hc
    exact conds_le K w a c hca
  constructor
  · rintro ⟨w₀, h⟩
    obtain ⟨val, hval⟩ : ∃ val : LAtom 2 ℕ → ℕ,
        val = fun a => evalF K.f (fun j => w₀ (j / 2)) (atomA a) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = extW val w₀ := ⟨_, rfl⟩
    have hw0 : ∀ x, w (2 * x) = w₀ x := fun x => by rw [hw]; exact extW_even val w₀ x
    refine ⟨w, (wmerge_eq_iff K.f w _ (hle w)).mpr (fun c hc => ?_)⟩
    obtain ⟨a, haS, hca⟩ := List.mem_flatMap.mp hc
    have hA : evalF K.f w (atomA a) = val a := by
      rw [hval]
      exact atomA_congr K (fun x => by
        rw [hw0]
        show w₀ x = w₀ (2 * x / 2)
        congr 1
        omega) a
    refine conds_of_holds hV ?_ ?_ c hca
    · have e : (fun x => w (2 * x)) = w₀ := funext hw0
      rw [e]
      exact h a haS
    · rw [hA, hw]
      exact extW_odd val w₀ a
  · rintro ⟨w, hw⟩
    refine ⟨fun x => w (2 * x), fun a ha => holds_of_conds hV (fun c hc => ?_)⟩
    exact (wmerge_eq_iff K.f w _ (hle w)).mp hw c (List.mem_flatMap.mpr ⟨a, ha, hc⟩)

end Merge

/-! ### Depth and computability of the single equation -/

theorem depth_smul (n : ℕ) {t : Tm ℕ} (ht : t.depth ≤ 1) : (smul n t).depth ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact max_le ih ht

theorem depth_wmerge (cs : List (Tm ℕ × Tm ℕ)) (h : ∀ c ∈ cs, c.1.depth ≤ 1 ∧ c.2.depth ≤ 1) :
    (wmerge cs).2.1.depth ≤ 1 ∧ (wmerge cs).2.2.depth ≤ 1 := by
  induction cs with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨i1, i2⟩ := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    obtain ⟨c1, c2⟩ := h c (List.mem_cons_self ..)
    exact ⟨max_le (depth_smul _ c1) (depth_smul _ i1), max_le (depth_smul _ c2) (depth_smul _ i2)⟩

theorem depth_atomA (a : LAtom 2 ℕ) : (atomA a).depth = 0 := by cases a <;> rfl

theorem depth_atomB (a : LAtom 2 ℕ) : (atomB a).depth = 0 := by cases a <;> rfl

theorem depth_gadN {A C : Tm ℕ} (hA : A.depth = 0) (hC : C.depth = 0) : (gadN A C).depth = 0 := by
  simp [gadN, Tm.depth, hA, hC]

theorem depth_conds (K : Kit) (a : LAtom 2 ℕ) :
    ∀ c ∈ conds K a, c.1.depth ≤ 1 ∧ c.2.depth ≤ 1 := by
  have hA := depth_atomA a
  have hB := depth_atomB a
  have hC : (atomC a).depth = 0 := rfl
  intro c hc
  simp only [conds, gadConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · cases a with
    | add x y z => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | const x c => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | rel r x y => exact ⟨le_refl 1, K.lvR_depth _ _ rfl⟩
  · exact ⟨K.tL_depth _ (depth_gadN hA hC), K.tR_depth _ (depth_gadN hA hC)⟩
  · exact ⟨K.tL_depth _ (depth_gadN hB hC), K.tR_depth _ (depth_gadN hB hC)⟩
  · have h0 : (Tm.add (gadN (atomA a) (atomC a)) (gadN (atomB a) (atomC a))).depth = 0 := by
      simp [Tm.depth, depth_gadN hA hC, depth_gadN hB hC]
    exact ⟨K.tL_depth _ h0, K.tR_depth _ h0⟩

/-- The single equation has nesting depth at most one. -/
theorem depth_mergeEq (K : Kit) (S : List (LAtom 2 ℕ)) :
    (mergeEq K S).lhs.depth ≤ 1 ∧ (mergeEq K S).rhs.depth ≤ 1 :=
  depth_wmerge _ (fun c hc => by
    obtain ⟨a, -, hca⟩ := List.mem_flatMap.mp hc
    exact depth_conds K a c hca)

theorem smul_eq_rec (n : ℕ) (t : Tm ℕ) :
    smul n t = n.rec (motive := fun _ => Tm ℕ) (Tm.num 0) fun _ IH => Tm.add IH t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [smul, ih]

theorem primrec_smul : Primrec₂ smul := by
  have h : Primrec₂ fun (t : Tm ℕ) (n : ℕ) =>
      n.rec (motive := fun _ => Tm ℕ) (Tm.num 0) fun _ IH => Tm.add IH t :=
    Primrec.nat_rec (Primrec.const (Tm.num 0))
      (Tm.primrec_add.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact (h.comp Primrec.snd Primrec.fst).of_eq fun p => (smul_eq_rec p.1 p.2).symm

theorem primrec_wstep : Primrec₂ wstep := by
  have hW : Primrec fun p : (Tm ℕ × Tm ℕ) × (ℕ × Tm ℕ × Tm ℕ) => 20 * p.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 20) (Primrec.fst.comp Primrec.snd))
  have hT : Primrec fun p : (Tm ℕ × Tm ℕ) × (ℕ × Tm ℕ × Tm ℕ) => 25 * p.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 25) (Primrec.fst.comp Primrec.snd))
  have hL : Primrec fun p : (Tm ℕ × Tm ℕ) × (ℕ × Tm ℕ × Tm ℕ) =>
      Tm.add (smul (20 * p.2.1 + 1) p.1.1) (smul 5 p.2.2.1) :=
    Tm.primrec_add.comp (primrec_smul.comp hW (Primrec.fst.comp Primrec.fst))
      (primrec_smul.comp (Primrec.const 5) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hR : Primrec fun p : (Tm ℕ × Tm ℕ) × (ℕ × Tm ℕ × Tm ℕ) =>
      Tm.add (smul (20 * p.2.1 + 1) p.1.2) (smul 5 p.2.2.2) :=
    Tm.primrec_add.comp (primrec_smul.comp hW (Primrec.snd.comp Primrec.fst))
      (primrec_smul.comp (Primrec.const 5) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact hT.pair (hL.pair hR)

theorem primrec_wmerge : Primrec wmerge :=
  (Primrec.list_foldr Primrec.id (Primrec.const (0, Tm.num 0, Tm.num 0))
    (primrec_wstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_var2 {α : Type} [Primcodable α] {g : α → ℕ} (hg : Primrec g) :
    Primrec fun a => Tm.var (2 * g a) :=
  Tm.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 2) hg)

theorem primrec_atomA : Primrec atomA :=
  LAtom.primrec_lift
    (Tm.primrec_add.comp (primrec_var2 Primrec.fst) (primrec_var2 (Primrec.fst.comp Primrec.snd)))
    (primrec_var2 Primrec.fst) (Primrec.const (Tm.num 0))

theorem primrec_atomB : Primrec atomB :=
  LAtom.primrec_lift (primrec_var2 (Primrec.snd.comp Primrec.snd))
    (Tm.primrec_num.comp Primrec.snd) (Primrec.const (Tm.num 0))

theorem primrec_atomC : Primrec atomC :=
  Tm.primrec_var.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode))

theorem primrec_atomLv (K : Kit) : Primrec (atomLv K) :=
  LAtom.primrec_lift (Primrec.const (Tm.num 0, Tm.num 0)) (Primrec.const (Tm.num 0, Tm.num 0))
    ((Tm.primrec_tau.comp (primrec_var2 (Primrec.fst.comp Primrec.snd))).pair
      (K.lvR_prim.comp (Primrec.fin_val.comp Primrec.fst)
        (primrec_var2 (Primrec.fst.comp Primrec.snd))))

theorem primrec_gadN {α : Type} [Primcodable α] {A C : α → Tm ℕ} (hA : Primrec A)
    (hC : Primrec C) : Primrec fun a => gadN (A a) (C a) :=
  Tm.primrec_add.comp (Tm.primrec_add.comp hA hC) (Primrec.const (Tm.num 1))

theorem primrec_conds (K : Kit) : Primrec (conds K) := by
  have n1 : Primrec fun a : LAtom 2 ℕ => gadN (atomA a) (atomC a) :=
    primrec_gadN primrec_atomA primrec_atomC
  have n2 : Primrec fun a : LAtom 2 ℕ => gadN (atomB a) (atomC a) :=
    primrec_gadN primrec_atomB primrec_atomC
  have n3 : Primrec fun a : LAtom 2 ℕ =>
      Tm.add (gadN (atomA a) (atomC a)) (gadN (atomB a) (atomC a)) :=
    Tm.primrec_add.comp n1 n2
  have pr : ∀ {N : LAtom 2 ℕ → Tm ℕ}, Primrec N →
      Primrec fun a => (K.tL (N a), K.tR (N a)) :=
    fun hN => (K.tL_prim.comp hN).pair (K.tR_prim.comp hN)
  exact Primrec.list_cons.comp (primrec_atomLv K)
    (Primrec.list_cons.comp (pr n1)
      (Primrec.list_cons.comp (pr n2)
        (Primrec.list_cons.comp (pr n3) (Primrec.const []))))

/-- The map from systems to single equations is primitive recursive. -/
theorem primrec_mergeEq (K : Kit) : Primrec (mergeEq K) := by
  have hc : Primrec fun S : List (LAtom 2 ℕ) => S.flatMap (conds K) :=
    Primrec.list_flatMap Primrec.id ((primrec_conds K).comp Primrec.snd).to₂
  have hm := primrec_wmerge.comp hc
  exact Eqn.primrec_mk (Primrec.fst.comp (Primrec.snd.comp hm))
    (Primrec.snd.comp (Primrec.snd.comp hm))

/-- **From systems to one equation of depth one.** If solvability of finite systems of linear
equations and level tests is undecidable, then no computable predicate agrees with solvability on
the single equations in `+` and `f` of nesting depth at most one. -/
theorem single_undecidable_of_kit {R : Rels 2} (K : Kit)
    (hV : ∀ (r : Fin 2) (n y : ℕ), K.f n = K.VR r n ↔ R r n y)
    (hR : ¬ ComputablePred (LSolvable R)) (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, evalF K.f w e.lhs = evalF K.f w e.rhs)) :
    ¬ ComputablePred P := fun h =>
  hR (ComputablePred.computable_of_manyOneReducible
    (⟨mergeEq K, (primrec_mergeEq K).to_comp, fun S =>
      (mergeEq_iff hV S).trans (hP _ (depth_mergeEq K S).1 (depth_mergeEq K S).2).symm⟩ :
      LSolvable R ≤₀ P) h)

/-! ### The divisor function -/

/-- The kit of the divisor function: `τ(2n) = τ(n) + 1` tests powers of two; the levels are
`τ = 3` and `τ = 4`. -/
def tauKit : Kit where
  f := fun n => n.divisors.card
  tL := fun t => Tm.tau (Tm.add t t)
  tR := fun t => Tm.add (Tm.tau t) (Tm.num 1)
  PL := fun n => (n + n).divisors.card
  PR := fun n => n.divisors.card + 1
  tL_eval := fun _ _ => rfl
  tR_eval := fun _ _ => rfl
  P_le := fun _ hn => tau_two_mul_ge hn
  P_iff := fun _ hn => tau_two_mul_eq_iff hn
  lvR := fun j _ => Tm.num (j + 3)
  VR := fun j _ => j + 3
  lvR_eval := fun _ _ _ => rfl
  V_le := fun r n => by have := r.isLt; omega
  tL_depth := fun t ht => by simp [Tm.depth, ht]
  tR_depth := fun t ht => by simp [Tm.depth, ht]
  lvR_depth := fun _ _ _ => Nat.zero_le _
  tL_prim := Tm.primrec_tau.comp (Tm.primrec_add.comp Primrec.id Primrec.id)
  tR_prim := Tm.primrec_add.comp (Tm.primrec_tau.comp Primrec.id) (Primrec.const (Tm.num 1))
  lvR_prim := (Tm.primrec_num.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))).to₂

theorem evalTau_eq (w : ℕ → ℕ) (t : Tm ℕ) : t.evalTau w = evalF tauKit.f w t := by
  induction t with
  | var i => rfl
  | num n => rfl
  | add a b iha ihb => simp only [Tm.evalTau, evalF, iha, ihb]
  | tau a iha => simp only [Tm.evalTau, evalF, iha]; rfl

theorem tauKit_levels (r : Fin 2) (n y : ℕ) : tauKit.f n = tauKit.VR r n ↔ RTau34 r n y := by
  show n.divisors.card = (r : ℕ) + 3 ↔
    (r = 0 ∧ n.divisors.card = 3) ∨ (r = 1 ∧ n.divisors.card = 4)
  fin_cases r
  · simp
  · simp

/-! ### A parameter -/

/-- `mergeEq_iff` with variable `0` kept as a parameter. -/
theorem mergeEq_iff_param {K : Kit} {R : Rels 2}
    (hV : ∀ (r : Fin 2) (n y : ℕ), K.f n = K.VR r n ↔ R r n y) (S : List (LAtom 2 ℕ)) (n : ℕ) :
    (∃ w₀ : ℕ → ℕ, w₀ 0 = n ∧ LHolds R w₀ S) ↔
      ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF K.f w (mergeEq K S).lhs = evalF K.f w (mergeEq K S).rhs := by
  have hle : ∀ w : ℕ → ℕ, ∀ c ∈ S.flatMap (conds K),
      evalF K.f w c.2 ≤ evalF K.f w c.1 + 4 := by
    intro w c hc
    obtain ⟨a, -, hca⟩ := List.mem_flatMap.mp hc
    exact conds_le K w a c hca
  constructor
  · rintro ⟨w₀, h0, h⟩
    obtain ⟨val, hval⟩ : ∃ val : LAtom 2 ℕ → ℕ,
        val = fun a => evalF K.f (fun j => w₀ (j / 2)) (atomA a) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = extW val w₀ := ⟨_, rfl⟩
    have hw0 : ∀ x, w (2 * x) = w₀ x := fun x => by rw [hw]; exact extW_even val w₀ x
    refine ⟨w, (hw0 0).trans h0, (wmerge_eq_iff K.f w _ (hle w)).mpr (fun c hc => ?_)⟩
    obtain ⟨a, haS, hca⟩ := List.mem_flatMap.mp hc
    have hA : evalF K.f w (atomA a) = val a := by
      rw [hval]
      exact atomA_congr K (fun x => by
        rw [hw0]
        show w₀ x = w₀ (2 * x / 2)
        congr 1
        omega) a
    refine conds_of_holds hV ?_ ?_ c hca
    · have e : (fun x => w (2 * x)) = w₀ := funext hw0
      rw [e]
      exact h a haS
    · rw [hA, hw]
      exact extW_odd val w₀ a
  · rintro ⟨w, h0, hw⟩
    refine ⟨fun x => w (2 * x), h0, fun a ha => holds_of_conds hV (fun c hc => ?_)⟩
    exact (wmerge_eq_iff K.f w _ (hle w)).mp hw c (List.mem_flatMap.mpr ⟨a, ha, hc⟩)

/-- Every computably enumerable set is defined by one equation of depth one in `+` and `f`, when
the language of the kit defines multiplication. -/
theorem single_re_of_kit {R : Rels 2} (K : Kit)
    (hV : ∀ (r : Fin 2) (n y : ℕ), K.f n = K.VR r n ↔ R r n y)
    (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ evalF K.f w e.lhs = evalF K.f w e.rhs := by
  obtain ⟨F, hF⟩ := exists_param_re hMul hp
  exact ⟨mergeEq K F, (depth_mergeEq K F).1, (depth_mergeEq K F).2,
    fun n => (hF n).trans (mergeEq_iff_param hV F n)⟩

/-- One fixed equation of depth one in `+` and `f` with a parameter whose solvability is not
computable, when the language of the kit defines multiplication. -/
theorem single_param_undecidable_of_kit {R : Rels 2} (K : Kit)
    (hV : ∀ (r : Fin 2) (n y : ℕ), K.f n = K.VR r n ↔ R r n y)
    (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ =>
        ∃ w : ℕ → ℕ, w 0 = n ∧ evalF K.f w e.lhs = evalF K.f w e.rhs := by
  obtain ⟨F, hF⟩ := exists_param_undecidable hMul
  exact ⟨mergeEq K F, (depth_mergeEq K F).1, (depth_mergeEq K F).2,
    fun hc => hF (ComputablePred.of_eq hc (fun n => (mergeEq_iff_param hV F n).symm))⟩

end OneEq

/-! ## The main theorems, in terms of the prime pattern -/

section Pattern

variable {c₁ c₂ c₃ K₁ K₂ : ℕ}

/-- **One equation in `+` and `τ` of nesting depth one is undecidable**, given the prime pattern
`OneEq.Pattern` (a consequence of the Green–Tao–Ziegler theorem for suitable constants; not
formalized). No computable predicate agrees with solvability in `ℕ` on the single equations
`s = t` in which `s`, `t` are built from variables, numerals, `+` and `τ` and `τ` is applied only
to `τ`-free terms. -/
theorem single_depth_one_tau_undecidable (hc0 : 0 < c₁) (hc12 : c₁ < c₂)
    (hc23 : c₂ < c₃) (hK₂ : 0 < K₂) (hPat : OneEq.Pattern c₁ c₂ c₃ K₁ K₂) (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, e.lhs.evalTau w = e.rhs.evalTau w)) : ¬ ComputablePred P :=
  OneEq.single_undecidable_of_kit OneEq.tauKit OneEq.tauKit_levels
    (tau34_undecidable hc0 hc12 hc23 hK₂ hPat) P
    (fun e h1 h2 => by
      rw [hP e h1 h2]
      simp only [OneEq.evalTau_eq])

/-- Multiplication is existentially definable from `+` and the tests `τ = 3`, `τ = 4`, given the
prime pattern. -/
theorem tau34_mulDef (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hP : OneEq.Pattern c₁ c₂ c₃ K₁ K₂) : LDef RTau34 {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  OneEq.mulDef_of_pattern c₁ c₂ c₃ K₁ K₂ ldef_psq_tau34 ldef_four_tau34
    (fun _ h => OneEq.semiT_of_card_four h)
    (fun _ _ hp hq hne => OneEq.card_divisors_mul_primes hp hq hne) hc0 hc12 hc23 hK₂ hP

/-- **Every computably enumerable set is defined by one equation of depth one in `+` and `τ`**,
given the prime pattern `OneEq.Pattern` (a consequence of the Green–Tao–Ziegler theorem for suitable
constants; not formalized): `p n` holds exactly when the equation `e` has a solution in `ℕ` in
which variable `0` has the value `n`. One direction of "exactly the computably enumerable sets". -/
theorem single_depth_one_tau_re (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃) (hK₂ : 0 < K₂)
    (hPat : OneEq.Pattern c₁ c₂ c₃ K₁ K₂) {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  obtain ⟨e, h1, h2, h⟩ := OneEq.single_re_of_kit OneEq.tauKit OneEq.tauKit_levels
    (tau34_mulDef hc0 hc12 hc23 hK₂ hPat) hp
  refine ⟨e, h1, h2, fun n => ?_⟩
  rw [h n]
  simp only [OneEq.evalTau_eq]

/-- **One fixed equation of depth one in `+` and `τ` with a parameter**, given the prime pattern:
its solvability with variable `0` set to `n` is not a computable predicate of `n`. -/
theorem single_depth_one_tau_param_undecidable (hc0 : 0 < c₁) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK₂ : 0 < K₂) (hPat : OneEq.Pattern c₁ c₂ c₃ K₁ K₂) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ =>
        ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  obtain ⟨e, h1, h2, h⟩ := OneEq.single_param_undecidable_of_kit OneEq.tauKit OneEq.tauKit_levels
    (tau34_mulDef hc0 hc12 hc23 hK₂ hPat)
  refine ⟨e, h1, h2, fun hc => h (ComputablePred.of_eq hc (fun n => ?_))⟩
  simp only [OneEq.evalTau_eq]

end Pattern

end FlatLang
