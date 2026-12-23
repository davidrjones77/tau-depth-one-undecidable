/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.GreenTao

/-!
# Equations in `+` and `τ` define computably enumerable sets

For **every** equation `e` between terms built from variables, numerals, `+` and `τ` (nested
freely), the set of `n` such that `e` has a solution in `ℕ` with variable `0` equal to `n` is
computably enumerable (`TauDepthOne.tau_solvable_re`, no hypothesis). With
`TauDepthOne.single_depth_one_tau_re_of_greenTao` this shows that, given
`TauDepthOne.GreenTaoCor`, the sets defined by one depth-one equation in `+` and `τ` are exactly
the computably enumerable sets (`TauDepthOne.depth_one_tau_iff_re`).
-/


namespace TauDepthOne

/-! ## Primitive recursive divisor counting -/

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

/-! ## Terms are evaluated by a primitive recursive function -/

/-- One more than the largest variable index occurring in a term (`0` if there is none). -/
def bound : Tm ℕ → ℕ
  | Tm.var i => i + 1
  | Tm.num _ => 0
  | Tm.add a b => max (bound a) (bound b)
  | Tm.tau a => bound a

/-- The value of a term depends only on the variables below `bound t`. -/
theorem evalTau_congr : ∀ (t : Tm ℕ) {w w' : ℕ → ℕ}, (∀ i, i < bound t → w i = w' i) →
    t.evalTau w = t.evalTau w'
  | Tm.var i, _, _, h => h i (by simp [bound])
  | Tm.num _, _, _, _ => rfl
  | Tm.add a b, w, w', h => by
      simp only [Tm.evalTau]
      rw [evalTau_congr a (fun i hi => h i (lt_of_lt_of_le hi (by simp [bound]))),
        evalTau_congr b (fun i hi => h i (lt_of_lt_of_le hi (by simp [bound])))]
  | Tm.tau a, w, w', h => by
      simp only [Tm.evalTau]
      rw [evalTau_congr a (fun i hi => h i (by simpa [bound] using hi))]

/-- The assignment read off a finite list (`0` beyond its end). -/
def asg (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- For a fixed term, evaluation is primitive recursive in the list of variable values. -/
theorem primrec_evalTau : ∀ t : Tm ℕ, Primrec fun l : List ℕ => t.evalTau (asg l)
  | Tm.var i => (Primrec.list_getD 0).comp Primrec.id (Primrec.const i)
  | Tm.num n => Primrec.const n
  | Tm.add a b => Primrec.nat_add.comp (primrec_evalTau a) (primrec_evalTau b)
  | Tm.tau a => primrec_card_divisors.comp (primrec_evalTau a)

/-- Solvability with variable `0` fixed is equivalent to solvability by a finite list. -/
theorem exists_iff_list (e : Eqn ℕ) (n : ℕ) :
    (∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w) ↔
      ∃ l : List ℕ, e.lhs.evalTau (asg (n :: l)) = e.rhs.evalTau (asg (n :: l)) := by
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
    rw [evalTau_congr e.lhs (w' := w) (fun i hi => key i (by omega)),
      evalTau_congr e.rhs (w' := w) (fun i hi => key i (by omega))]
    exact hw
  · rintro ⟨l, hl⟩
    exact ⟨asg (n :: l), by simp [asg], hl⟩

/-- **Equations in `+` and `τ` define computably enumerable sets.** For every equation `e` (any
nesting depth), the set of `n` for which `e` has a solution in `ℕ` with variable `0` equal to `n` is
computably enumerable. -/
theorem tau_solvable_re (e : Eqn ℕ) :
    REPred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  classical
  let q : ℕ → List ℕ → Prop := fun n l =>
    e.lhs.evalTau (asg (n :: l)) = e.rhs.evalTau (asg (n :: l))
  have hq : PrimrecPred fun p : ℕ × List ℕ => q p.1 p.2 := by
    have hc : Primrec fun p : ℕ × List ℕ => p.1 :: p.2 :=
      Primrec.list_cons.comp Primrec.fst Primrec.snd
    exact Primrec.eq.comp ((primrec_evalTau e.lhs).comp hc) ((primrec_evalTau e.rhs).comp hc)
  let f : ℕ → ℕ → Option Unit := fun n k =>
    if q n (Denumerable.ofNat (List ℕ) k) then some () else none
  have hf : Computable₂ f := by
    refine (Primrec.ite ?_ (Primrec.const (some ())) (Primrec.const none)).to_comp
    exact hq.comp (Primrec.pair Primrec.fst ((Primrec.ofNat (List ℕ)).comp Primrec.snd))
  refine (Partrec.dom_re (Partrec.rfindOpt hf)).of_eq fun n => ?_
  rw [Nat.rfindOpt_dom, exists_iff_list]
  constructor
  · rintro ⟨k, a, ha⟩
    refine ⟨Denumerable.ofNat (List ℕ) k, ?_⟩
    by_contra hne
    simp [f, q, hne] at ha
  · rintro ⟨l, hl⟩
    exact ⟨Encodable.encode l, (), by simp [f, q, hl]⟩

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

end TauDepthOne
