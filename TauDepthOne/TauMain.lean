/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.SquareLanguage
import TauDepthOne.DeficitMerge
import TauDepthOne.Converse
import TauDepthOne.Sieve.Supply

/-!
# One equation in `+` and `τ`

A system of atomic formulas in the language of the two levels becomes one equation of depth one
(`TauDepthOne.row`, `TauDepthOne.row_iff`). With squaring defined from the levels
(`TauDepthOne.ldef_square`, using the supply lemma `TauDepthOne.Sieve.supply`) this gives the main
theorems for `τ`, with no hypotheses:

* `TauDepthOne.single_depth_one_tau_undecidable`;
* `TauDepthOne.single_depth_one_tau_re` and `TauDepthOne.depth_one_tau_iff_re`;
* `TauDepthOne.single_depth_one_tau_param_undecidable`.
-/

namespace TauDepthOne
variable (B D : ℕ)

/-- The pair of terms of a level atom; other atoms give `0 = 0`. -/
def level : LAtom 2 ℕ → Pair :=
  LAtom.lift (fun _ => (Tm.num 0, Tm.num 0)) (fun _ => (Tm.num 0, Tm.num 0))
    (fun p => if p.1 = 0 then
      (Tm.add (Tm.app (Tm.var (2 * p.2.1))) (Tm.var (2 * p.2.2)), Tm.num B)
      else (Tm.add (Tm.app (Tm.var (2 * p.2.1)))
        (Tm.add (Tm.var (2 * p.2.2)) (Tm.var (2 * p.2.2))), Tm.num (2 * D + 1)))

/-- The conditions of an atom: its level and the equality gadget. -/
def tests (a : LAtom 2 ℕ) : List Pair :=
  level B D a :: gadConds tauKit (atomA a) (atomB a) (atomC a)

/-- A bound on the deficit of every condition. -/
def budget := B + 2 * D + 1 + 4

/-- The single equation of a system. -/
def row (S : List (LAtom 2 ℕ)) : Eqn ℕ :=
  let m := combine (budget B D) (S.flatMap (tests B D))
  ⟨m.2.1, m.2.2⟩

theorem level_spec (j : Fin 2) (x y : ℕ) (w : ℕ → ℕ) :
    ev w (level B D (.rel j x y)).1 = ev w (level B D (.rel j x y)).2 ↔
    Levels B D j (w (2 * x)) (w (2 * y)) := by
  fin_cases j
  · rfl
  · change ((w (2 * x)).divisors.card + (w (2 * y) + w (2 * y)) = 2 * D + 1) ↔
      (w (2 * x)).divisors.card + 2 * w (2 * y) = 2 * D + 1
    rw [two_mul (w (2 * y))]

theorem tests_bound (w : ℕ → ℕ) (a : LAtom 2 ℕ) :
    ∀ c ∈ tests B D a, ev w c.2 ≤ ev w c.1 + budget B D := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hg
  · suffices ev w (level B D a).2 ≤ budget B D from this.trans (Nat.le_add_left _ _)
    cases a with
    | add | const => exact Nat.zero_le _
    | rel j x y =>
      fin_cases j
      · change B ≤ B + 2 * D + 1 + 4; omega
      · change 2 * D + 1 ≤ B + 2 * D + 1 + 4; omega
  · exact (conds_le tauKit w a c (List.mem_cons_of_mem _ hg)).trans
      (Nat.add_le_add_left (by unfold budget; omega) _)

theorem row_depth (S : List (LAtom 2 ℕ)) :
    (row B D S).lhs.depth ≤ 1 ∧ (row B D S).rhs.depth ≤ 1 := by
  apply combine_depth (budget B D) (S.flatMap (tests B D))
  intro c hc
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp ha with rfl | hg
  · cases a with
    | add | const => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | rel j x y => fin_cases j <;> exact ⟨le_refl 1, Nat.zero_le _⟩
  · exact depth_conds tauKit a c (List.mem_cons_of_mem _ hg)

theorem from_tests {w : ℕ → ℕ} {a : LAtom 2 ℕ}
    (h : ∀ c ∈ tests B D a, ev w c.1 = ev w c.2) :
    a.Holds (Levels B D) (fun x => w (2 * x)) := by
  have hg : ev w (atomA a) = ev w (atomB a) :=
    eq_of_gadConds tauKit (fun c hc => h c (List.mem_cons_of_mem _ hc))
  cases a with
  | add | const => exact hg
  | rel j x y => exact (level_spec B D j x y w).mp (h _ (List.mem_cons_self ..))

theorem to_tests {w : ℕ → ℕ} {a : LAtom 2 ℕ}
    (ha : a.Holds (Levels B D) (fun x => w (2 * x))) (hw : ev w (atomC a) = wit (ev w (atomA a))) :
    ∀ c ∈ tests B D a, ev w c.1 = ev w c.2 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hg
  · cases a with
    | add | const => rfl
    | rel j x y => exact (level_spec B D j x y w).mpr ha
  · have hab : ev w (atomA a) = ev w (atomB a) := by
      cases a with
      | add | const => exact ha
      | rel => rfl
    exact gadConds_of_eq tauKit hab hw c hg

theorem row_iff (S : List (LAtom 2 ℕ)) (n : ℕ) :
    (∃ u : ℕ → ℕ, u 0 = n ∧ LHolds (Levels B D) u S) ↔
    ∃ w : ℕ → ℕ, w 0 = n ∧ (row B D S).lhs.evalTau w = (row B D S).rhs.evalTau w := by
  simp only [evalTau_eq]
  have he := fun w => (combine_correct (budget B D) w (S.flatMap (tests B D)) (by
    intro c hc
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hc
    exact tests_bound B D w a c ha)).2
  constructor
  · rintro ⟨u, hu, h⟩
    let val := fun a => ev (fun j => u (j/2)) (atomA a)
    let w := extW val u
    have hw : ∀ x, w (2 * x) = u x := extW_even val u
    refine ⟨w, (hw 0).trans hu, (he w).mpr (fun c hc => ?_)⟩
    obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
    have hA : ev w (atomA a) = val a := by
      exact atomA_congr tauKit (fun x => by
        rw [hw]; show u x = u (2 * x/2); congr 1; omega) a
    refine to_tests B D ?_ ?_ c hca
    · rw [show (fun x => w (2 * x)) = u from funext hw]
      exact h a ha
    · rw [hA]; exact extW_odd val u a
  · rintro ⟨w, hw, h⟩
    exact ⟨fun x => w (2 * x), hw, fun a ha => from_tests B D
      (fun c hc => (he w).mp h c (List.mem_flatMap.mpr ⟨a, ha, hc⟩))⟩

theorem primrec_level : Primrec (level B D) := by
  have hx : Primrec fun p : Fin 2 × ℕ × ℕ => Tm.app (Tm.var (2 * p.2.1)) :=
    Tm.primrec_app.comp (primrec_var2 (Primrec.fst.comp Primrec.snd))
  have hy : Primrec fun p : Fin 2 × ℕ × ℕ => Tm.var (2 * p.2.2) :=
    primrec_var2 (Primrec.snd.comp Primrec.snd)
  exact LAtom.primrec_lift (Primrec.const _) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      ((Tm.primrec_add.comp hx hy).pair (Primrec.const (Tm.num B)))
      ((Tm.primrec_add.comp hx (Tm.primrec_add.comp hy hy)).pair
          (Primrec.const (Tm.num (2 * D + 1)))))

theorem primrec_tests : Primrec (tests B D) := by
  have n1 : Primrec fun a : LAtom 2 ℕ => gadN (atomA a) (atomC a) :=
    primrec_gadN primrec_atomA primrec_atomC
  have n2 : Primrec fun a : LAtom 2 ℕ => gadN (atomB a) (atomC a) :=
    primrec_gadN primrec_atomB primrec_atomC
  have n3 : Primrec fun a : LAtom 2 ℕ =>
      Tm.add (gadN (atomA a) (atomC a)) (gadN (atomB a) (atomC a)) :=
    Tm.primrec_add.comp n1 n2
  have pr : ∀ {N : LAtom 2 ℕ → Tm ℕ}, Primrec N →
      Primrec fun a => (tauKit.tL (N a), tauKit.tR (N a)) :=
    fun hN => (tauKit.tL_prim.comp hN).pair (tauKit.tR_prim.comp hN)
  exact Primrec.list_cons.comp (primrec_level B D)
    (Primrec.list_cons.comp (pr n1)
      (Primrec.list_cons.comp (pr n2)
        (Primrec.list_cons.comp (pr n3) (Primrec.const []))))

theorem primrec_row : Primrec (row B D) := by
  have hc : Primrec fun S : List (LAtom 2 ℕ) => S.flatMap (tests B D) :=
    Primrec.list_flatMap Primrec.id ((primrec_tests B D).comp Primrec.snd).to₂
  have hm := (primrec_combine (budget B D)).comp hc
  exact Eqn.primrec_mk (Primrec.fst.comp (Primrec.snd.comp hm))
    (Primrec.snd.comp (Primrec.snd.comp hm))

/-! ## The main theorems for `τ` -/

theorem exists_row : ∃ B D : ℕ, LDef (Levels B D) {v : Fin 3 → ℕ | v 2 = v 0 * v 1} := by
  obtain ⟨C, B, D, hc, hp, hs⟩ := Sieve.supply
  exact ⟨B, D, mulDef_of_sqDef (ldef_square hc hp hs)⟩

/-- **Every computably enumerable set is defined by one equation of depth one in `+` and `τ`.** -/
theorem single_depth_one_tau_re {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  obtain ⟨B, D, hmul⟩ := exists_row
  obtain ⟨F, hF⟩ := exists_param_re hmul hp
  exact ⟨_, (row_depth B D F).1, (row_depth B D F).2, fun n => (hF n).trans (row_iff B D F n)⟩

/-- **Exactly the computably enumerable sets** are defined by one equation of depth one in `+` and
`τ`, as the values of variable `0` over the solutions in `ℕ`. -/
theorem depth_one_tau_iff_re (p : ℕ → Prop) :
    REPred p ↔ ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w :=
  ⟨single_depth_one_tau_re, fun ⟨e, _, _, he⟩ => (tau_solvable_re e).of_eq fun n => (he n).symm⟩

/-- **One fixed equation of depth one in `+` and `τ` with a parameter**: its solvability with
variable `0` set to `n` is not a computable predicate of `n`. -/
theorem single_depth_one_tau_param_undecidable :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w := by
  obtain ⟨B, D, hmul⟩ := exists_row
  obtain ⟨F, hF⟩ := exists_param_undecidable hmul
  exact ⟨_, (row_depth B D F).1, (row_depth B D F).2,
    fun hh => hF (ComputablePred.of_eq hh fun n => (row_iff B D F n).symm)⟩

/-- **One equation in `+` and `τ` of nesting depth one is undecidable.** No computable predicate
agrees with solvability in `ℕ` on the single equations `s = t` whose sides are built from
variables, numerals, `+` and `τ`, with `τ` applied only to `τ`-free terms. -/
theorem single_depth_one_tau_undecidable (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, e.lhs.evalTau w = e.rhs.evalTau w)) : ¬ ComputablePred P := by
  obtain ⟨B, D, hmul⟩ := exists_row
  obtain ⟨F, hF⟩ := exists_param_undecidable hmul
  refine not_computablePred_of_reduce (fun n => row B D (.const 0 n :: F))
    ((primrec_row B D).to_comp.comp (computable_const_cons F)) (fun n => ?_) hF
  let S := LAtom.const 0 n :: F
  rw [hP _ (row_depth B D S).1 (row_depth B D S).2]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, -, hu⟩ := (row_iff B D S (w 0)).mpr ⟨w, rfl, hw⟩
    exact ⟨u, hu _ (List.mem_cons_self ..), fun a ha => hu a (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨u, hu, hh⟩
    have hh' : LHolds (Levels B D) u S := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hu
      · exact hh a ha
    obtain ⟨w, -, hw⟩ := (row_iff B D S n).mp ⟨u, hu, hh'⟩
    exact ⟨w, hw⟩

end TauDepthOne
