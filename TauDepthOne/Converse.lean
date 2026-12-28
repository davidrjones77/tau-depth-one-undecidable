/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.SigmaPhi

/-!
# Equations define computably enumerable sets

Let `f` be a primitive recursive unary function. For **every** equation `e` between terms built
from variables, numerals, `+` and `f` (nested freely), the set of `n` such that `e` has a solution
in `ℕ` with variable `0` equal to `n` is computably enumerable (`TauDepthOne.solvable_re`, no
hypothesis). This applies to `τ` (`TauDepthOne.tau_solvable_re`) and to `σ + φ`
(`TauDepthOne.sigma_totient_solvable_re`). With the main theorems, given
`TauDepthOne.GreenTaoCor`, the sets defined by one depth-one equation in `+` and `τ`, or in `+` and
`σ + φ`, are exactly the computably enumerable sets (`TauDepthOne.depth_one_tau_iff_re`,
`TauDepthOne.depth_one_sigma_totient_iff_re`).
-/

open ArithmeticFunction

namespace TauDepthOne

/-! ## Primitive recursive arithmetic functions -/

/-- Sums over `Finset.range k` of a primitive recursive function are primitive recursive. -/
theorem primrec_sum_range {α : Type*} [Primcodable α] {g : α → ℕ → ℕ} (hg : Primrec₂ g) :
    Primrec₂ fun a k => ∑ i ∈ Finset.range k, g a i := by
  refine (Primrec.nat_rec (f := fun _ : α => (0 : ℕ)) (g := fun a (p : ℕ × ℕ) => p.2 + g a p.1)
    (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun a k => ?_
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem card_divisors_eq_sum (n : ℕ) :
    n.divisors.card = ∑ i ∈ Finset.range (n + 1), if 0 < i ∧ n % i = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; rfl
  · rw [← Nat.filter_dvd_eq_divisors hn.ne', Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ∣ n ↔ 0 < i ∧ n % i = 0 := by
      constructor
      · intro h
        exact ⟨Nat.pos_of_dvd_of_pos h hn, Nat.mod_eq_zero_of_dvd h⟩
      · rintro ⟨-, h⟩; exact Nat.dvd_of_mod_eq_zero h
    simp only [this]

theorem primrec_divTest : PrimrecRel fun (n i : ℕ) => 0 < i ∧ n % i = 0 :=
  PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0))

theorem primrec_card_divisors : Primrec (fun n : ℕ => n.divisors.card) :=
  ((primrec_sum_range (Primrec.ite primrec_divTest (Primrec.const 1) (Primrec.const 0)).to₂).comp
    Primrec.id
    Primrec.succ).of_eq fun n => (card_divisors_eq_sum n).symm

theorem sigma_eq_sum (n : ℕ) :
    sigma 1 n = ∑ i ∈ Finset.range (n + 1), if 0 < i ∧ n % i = 0 then i else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sigma_one_apply, ← Nat.filter_dvd_eq_divisors hn.ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : i ∣ n ↔ 0 < i ∧ n % i = 0 := by
      constructor
      · intro h
        exact ⟨Nat.pos_of_dvd_of_pos h hn, Nat.mod_eq_zero_of_dvd h⟩
      · rintro ⟨-, h⟩; exact Nat.dvd_of_mod_eq_zero h
    simp only [this]

theorem primrec_sigma : Primrec (fun n : ℕ => sigma 1 n) :=
  ((primrec_sum_range (Primrec.ite (primrec_divTest.comp Primrec.fst Primrec.snd) Primrec.snd
    (Primrec.const 0)).to₂).comp Primrec.id Primrec.succ).of_eq fun n => (sigma_eq_sum n).symm

/-- The number of common divisors `d > 1` of `n` and `i` with `d ≤ n`. -/
def commonCount (n i : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), if 0 < d ∧ n % d = 0 ∧ i % d = 0 ∧ d ≠ 1 then 1 else 0

theorem coprime_iff_commonCount {n : ℕ} (hn : 0 < n) (i : ℕ) :
    n.Coprime i ↔ commonCount n i = 0 := by
  rw [commonCount, Finset.sum_eq_zero_iff]
  constructor
  · intro h d _
    rw [ite_eq_right_iff]
    rintro ⟨-, hnd, hid, hd1⟩
    have hdg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hnd) (Nat.dvd_of_mod_eq_zero hid)
    rw [Nat.Coprime.gcd_eq_one h] at hdg
    exact absurd (Nat.dvd_one.mp hdg) hd1
  · intro h
    by_contra hne
    have hg := h (n.gcd i) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_left i hn)))
    rw [ite_eq_right_iff] at hg
    exact one_ne_zero (hg ⟨Nat.gcd_pos_of_pos_left i hn,
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n i), Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n i),
      hne⟩)

theorem totient_eq_sum (n : ℕ) :
    n.totient = ∑ i ∈ Finset.range n, if commonCount n i = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.totient, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : n.Coprime i
    · simp [h, (coprime_iff_commonCount hn i).mp h]
    · simp [h, mt (coprime_iff_commonCount hn i).mpr h]

theorem primrec_commonCount : Primrec₂ commonCount := by
  have hc : PrimrecPred fun q : (ℕ × ℕ) × ℕ =>
      0 < q.2 ∧ q.1.1 % q.2 = 0 ∧ q.1.2 % q.2 = 0 ∧ q.2 ≠ 1 :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).and
      ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).and
      ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).and
      (Primrec.eq.comp Primrec.snd (Primrec.const 1)).not))
  exact ((primrec_sum_range (Primrec.ite hc (Primrec.const 1) (Primrec.const 0)).to₂).comp
    Primrec.id (Primrec.succ.comp Primrec.fst)).to₂.of_eq fun _ _ => rfl

theorem primrec_totient : Primrec (fun n : ℕ => n.totient) :=
  ((primrec_sum_range (Primrec.ite (Primrec.eq.comp primrec_commonCount (Primrec.const 0))
    (Primrec.const 1) (Primrec.const 0)).to₂).comp Primrec.id Primrec.id).of_eq
    fun n => (totient_eq_sum n).symm

/-! ## Terms are evaluated by a primitive recursive function -/

/-- One more than the largest variable index occurring in a term (`0` if there is none). -/
def bound : Tm ℕ → ℕ
  | Tm.var i => i + 1
  | Tm.num _ => 0
  | Tm.add a b => max (bound a) (bound b)
  | Tm.app a => bound a

/-- The value of a term depends only on the variables below `bound t`. -/
theorem evalF_congr (f : ℕ → ℕ) : ∀ (t : Tm ℕ) {w w' : ℕ → ℕ},
    (∀ i, i < bound t → w i = w' i) → evalF f w t = evalF f w' t
  | Tm.var i, _, _, h => h i (by simp [bound])
  | Tm.num _, _, _, _ => rfl
  | Tm.add a b, w, w', h => by
      simp only [evalF]
      rw [evalF_congr f a (fun i hi => h i (lt_of_lt_of_le hi (by simp [bound]))),
        evalF_congr f b (fun i hi => h i (lt_of_lt_of_le hi (by simp [bound])))]
  | Tm.app a, w, w', h => by
      simp only [evalF]
      rw [evalF_congr f a (fun i hi => h i (by simpa [bound] using hi))]

/-- The assignment read off a finite list (`0` beyond its end). -/
def asg (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- For a fixed term, evaluation is primitive recursive in the list of variable values. -/
theorem primrec_evalF {f : ℕ → ℕ} (hf : Primrec f) :
    ∀ t : Tm ℕ, Primrec fun l : List ℕ => evalF f (asg l) t
  | Tm.var i => (Primrec.list_getD 0).comp Primrec.id (Primrec.const i)
  | Tm.num n => Primrec.const n
  | Tm.add a b => Primrec.nat_add.comp (primrec_evalF hf a) (primrec_evalF hf b)
  | Tm.app a => hf.comp (primrec_evalF hf a)

/-- Solvability with variable `0` fixed is equivalent to solvability by a finite list. -/
theorem exists_iff_list (f : ℕ → ℕ) (e : Eqn ℕ) (n : ℕ) :
    (∃ w : ℕ → ℕ, w 0 = n ∧ evalF f w e.lhs = evalF f w e.rhs) ↔
      ∃ l : List ℕ, evalF f (asg (n :: l)) e.lhs = evalF f (asg (n :: l)) e.rhs := by
  constructor
  · rintro ⟨w, hw0, hw⟩
    set B := bound e.lhs + bound e.rhs
    refine ⟨(List.range B).map (fun i => w (i + 1)), ?_⟩
    have key : ∀ i, i ≤ B → asg (n :: (List.range B).map (fun i => w (i + 1))) i = w i := by
      intro i hi
      rcases i with _ | j
      · simp [asg, hw0]
      · have hj : j < B := by omega
        simp [asg, List.getD_eq_getElem?_getD, hj]
    rw [evalF_congr f e.lhs (w' := w) (fun i hi => key i (by omega)),
      evalF_congr f e.rhs (w' := w) (fun i hi => key i (by omega))]
    exact hw
  · rintro ⟨l, hl⟩
    exact ⟨asg (n :: l), by simp [asg], hl⟩

/-- **Equations define computably enumerable sets.** For a primitive recursive `f` and every
equation `e` (any nesting depth), the set of `n` for which `e` has a solution in `ℕ` with variable
`0` equal to `n` is computably enumerable. -/
theorem solvable_re {f : ℕ → ℕ} (hf : Primrec f) (e : Eqn ℕ) :
    REPred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ evalF f w e.lhs = evalF f w e.rhs := by
  classical
  let q : ℕ → List ℕ → Prop := fun n l =>
    evalF f (asg (n :: l)) e.lhs = evalF f (asg (n :: l)) e.rhs
  have hq : PrimrecPred fun p : ℕ × List ℕ => q p.1 p.2 := by
    have hc : Primrec fun p : ℕ × List ℕ => p.1 :: p.2 :=
      Primrec.list_cons.comp Primrec.fst Primrec.snd
    exact Primrec.eq.comp ((primrec_evalF hf e.lhs).comp hc) ((primrec_evalF hf e.rhs).comp hc)
  let g : ℕ → ℕ → Option Unit := fun n k =>
    if q n (Denumerable.ofNat (List ℕ) k) then some () else none
  have hg : Computable₂ g := by
    refine (Primrec.ite ?_ (Primrec.const (some ())) (Primrec.const none)).to_comp
    exact hq.comp (Primrec.pair Primrec.fst ((Primrec.ofNat (List ℕ)).comp Primrec.snd))
  refine (Partrec.dom_re (Partrec.rfindOpt hg)).of_eq fun n => ?_
  rw [Nat.rfindOpt_dom, exists_iff_list]
  constructor
  · rintro ⟨k, a, ha⟩
    refine ⟨Denumerable.ofNat (List ℕ) k, ?_⟩
    by_contra hne
    simp [g, q, hne] at ha
  · rintro ⟨l, hl⟩
    exact ⟨Encodable.encode l, (), by simp [g, q, hl]⟩

/-! ## The two functions -/

/-- **Equations in `+` and `τ` define computably enumerable sets** (any nesting depth). -/
theorem tau_solvable_re (e : Eqn ℕ) :
    REPred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w :=
  (solvable_re primrec_card_divisors e).of_eq fun n => by simp only [evalTau_eq]; rfl

/-- **Exactly the computably enumerable sets**, given Green–Tao's Corollary 1.9: a set `p ⊆ ℕ` is
computably enumerable if and only if it is defined by one equation of nesting depth at most one in
`+` and `τ`, as the values of variable `0` over the solutions in `ℕ`. -/
theorem depth_one_tau_iff_re (hGT : GreenTaoCor) (p : ℕ → Prop) :
    REPred p ↔ ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  constructor
  · exact fun hp => single_depth_one_tau_re_of_greenTao hGT hp
  · rintro ⟨e, -, -, h⟩
    exact (tau_solvable_re e).of_eq fun n => (h n).symm

/-- **Equations in `+` and `σ + φ` define computably enumerable sets** (any nesting depth). -/
theorem sigma_totient_solvable_re (e : Eqn ℕ) :
    REPred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧
      evalF (fun k => sigma 1 k + k.totient) w e.lhs
        = evalF (fun k => sigma 1 k + k.totient) w e.rhs :=
  solvable_re (Primrec.nat_add.comp primrec_sigma primrec_totient) e

/-- **Exactly the computably enumerable sets**, given Green–Tao's Corollary 1.9: a set `p ⊆ ℕ` is
computably enumerable if and only if it is defined by one equation of nesting depth at most one in
`+` and `σ + φ`, as the values of variable `0` over the solutions in `ℕ`. -/
theorem depth_one_sigma_totient_iff_re (hGT : GreenTaoCor) (p : ℕ → Prop) :
    REPred p ↔ ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧
        evalF (fun k => sigma 1 k + k.totient) w e.lhs
          = evalF (fun k => sigma 1 k + k.totient) w e.rhs := by
  constructor
  · exact fun hp => single_sigma_totient_re_of_greenTao hGT hp
  · rintro ⟨e, -, -, h⟩
    exact (sigma_totient_solvable_re e).of_eq fun n => (h n).symm

end TauDepthOne
