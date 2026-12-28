/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Squares

/-!
# The tests as a language

The two levels `τ(n) + z = B` and `τ(n) + 2z = 2D + 1` as relations, and existential definitions of
the windows, of `Y = r²` and of squaring from them.
-/

namespace TauDepthOne

/-- The two levels; the second argument is the nonnegative slack. -/
def Levels (B D : ℕ) : Rels 2 := fun j n z =>
  if j = 0 then n.divisors.card + z = B else n.divisors.card + 2 * z = 2 * D + 1

variable {B D : ℕ} {γ : Type}

theorem ldef_slack (j : Fin 2) :
    LDef (Levels B D) {w : Fin 1 → ℕ | ∃ z, Levels B D j (w 0) z} := by
  have h := ldef_atom (R := Levels B D)
    (LAtom.rel j (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)))
  have he := ldef_exists (k := 1) (P := fun z (w : Fin 1 → ℕ) => Levels B D j (w 0) (z 0))
    (LDef.ext h (fun _ => Iff.rfl))
  refine LDef.ext he (fun w => ?_)
  exact ⟨fun ⟨z, hz⟩ => ⟨z 0, hz⟩, fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩⟩

theorem ldef_test {F : (γ → ℕ) → ℕ} (hf : LFn (Levels B D) F) :
    LDef (Levels B D) {w | Test D (F w)} :=
  ldef_pred (Q := Test D) (ldef_slack 1) hf

theorem ldef_window {F G : (γ → ℕ) → ℕ} (hf : LFn (Levels B D) F)
    (hg : LFn (Levels B D) G) (c : ℕ) :
    LDef (Levels B D) {w | Window D (F w) (G w) c} := by
  have u := lfn_add hg (lfn_const (c ^ 2))
  have t := lfn_smul (2 * c) hf
  have v : LFn (Levels B D) (fun w : γ ⊕ Fin 1 → ℕ => w (Sum.inr 0)) := lfn_proj _
  have body := ldef_and (ldef_eq_of_lfn (lfn_add v (lfn_comp t Sum.inl))
    (lfn_comp u Sum.inl)) (ldef_test v)
  have ex := ldef_exists (k := 1) (P := fun x w =>
    x 0 + 2 * c * F w = G w + c ^ 2 ∧ Test D (x 0)) (LDef.ext body (fun _ => Iff.rfl))
  refine LDef.ext (ldef_and (ldef_test (lfn_add u t)) ex) (fun w => ?_)
  exact ⟨fun ⟨h, x, hx⟩ => ⟨h, x 0, hx⟩, fun ⟨h, x, hx⟩ => ⟨h, fun _ => x, hx⟩⟩

theorem ldef_graph {C : Finset ℕ} (hc : C.card = B + 1)
    {F G : (γ → ℕ) → ℕ} (hf : LFn (Levels B D) F) (hg : LFn (Levels B D) G) :
    LDef (Levels B D) {w | Graph C D (F w) (G w)} := by
  have hall : ∀ S : Finset ℕ, LDef (Levels B D)
      {w | ∀ c ∈ S, Window D (F w) (G w) c} := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact LDef.ext (ldef_eq_of_lfn hf hf) (fun w => by simp)
    | insert c S _ ih =>
      exact LDef.ext (ldef_and (ldef_window hf hg c) ih) (fun w => by simp)
  have hbound : LDef (Levels B D) {w | (F w).divisors.card < C.card} := by
    refine LDef.ext (ldef_pred (Q := fun n => ∃ z, Levels B D 0 n z) (ldef_slack 0) hf)
      (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Levels, ite_true, hc]
    exact ⟨fun ⟨z, hz⟩ => by omega, fun h => ⟨B - (F w).divisors.card, by omega⟩⟩
  exact LDef.ext (ldef_and (ldef_le (lfn_const 1) hf) (ldef_and hbound (hall C)))
    (fun _ => Iff.rfl)

theorem ldef_square {C : Finset ℕ} (hc : C.card = B + 1)
    (hp : ∀ c ∈ C, Nat.Prime c) (hs : SieveInput C D) :
    LDef (Levels B D) {v : Fin 2 → ℕ | v 1 = v 0 ^ 2} := by
  have w : ∀ i : Fin 2, LFn (Levels B D) fun u : Fin 2 ⊕ Fin 4 → ℕ =>
      u (Sum.inl i) := fun i => lfn_proj _
  have a : ∀ i : Fin 4, LFn (Levels B D) fun u : Fin 2 ⊕ Fin 4 → ℕ =>
      u (Sum.inr i) := fun i => lfn_proj _
  have body := ldef_and (ldef_graph hc (a 0) (a 1))
    (ldef_and (ldef_graph hc (lfn_add (a 0) (lfn_smul 6 (w 0))) (a 2))
    (ldef_and (ldef_graph hc (lfn_add (a 0) (lfn_smul 12 (w 0))) (a 3))
    (ldef_eq_of_lfn (lfn_add (a 1) (a 3)) (lfn_add (lfn_smul 2 (a 2)) (lfn_smul 72 (w 1))))))
  have ex := ldef_exists (k := 4) (P := fun x (v : Fin 2 → ℕ) =>
    Graph C D (x 0) (x 1) ∧ Graph C D (x 0 + 6 * v 0) (x 2) ∧ Graph C D (x 0 + 12 * v 0) (x 3) ∧
    x 1 + x 3 = 2 * x 2 + 72 * v 1) (LDef.ext body (fun _ => Iff.rfl))
  refine LDef.ext ex (fun v => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← square_iff hp hs]
  exact ⟨fun ⟨x, h⟩ => ⟨x 0, x 1, x 2, x 3, h⟩, fun ⟨r, A, F, E, h⟩ => ⟨![r, A, F, E], h⟩⟩

end TauDepthOne
