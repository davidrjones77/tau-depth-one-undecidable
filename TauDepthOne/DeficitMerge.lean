/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Merge

/-!
# Merging with bounded deficits

A variant of `TauDepthOne.Merge` for conditions `l = r` with `r ≤ l + b`. Prepending `f = l - r` to
    a
merged residual `F ≥ -T` gives `((b + 1) T + 1) f + (b + 1) F`, which vanishes exactly when
    `f = F = 0`
and is at least `-((b + 1)² T + b)`. The accumulator records that deficit bound.
-/

namespace TauDepthOne

/-- A condition `l = r` as a pair of terms. -/
abbrev Pair := Tm ℕ × Tm ℕ

/-- A deficit bound and a merged pair. -/
abbrev Accum := ℕ × Pair

/-- Prepend one condition with deficit at most `b`. -/
def step (b : ℕ) (c : Pair) (m : Accum) : Accum :=
  ((b + 1) ^ 2 * m.1 + b,
    Tm.add (smul ((b + 1) * m.1 + 1) c.1) (smul (b + 1) m.2.1),
    Tm.add (smul ((b + 1) * m.1 + 1) c.2) (smul (b + 1) m.2.2))

/-- Merge a list of conditions with deficits at most `b`. -/
def combine (b : ℕ) (cs : List Pair) : Accum :=
  cs.foldr (step b) (0, Tm.num 0, Tm.num 0)

theorem step_correct {b T l r L R : ℕ} (hc : r ≤ l + b) (ht : R ≤ L + T) :
    ((b + 1) * T + 1) * r + (b + 1) * R ≤ ((b + 1) * T + 1) * l + (b + 1) * L +
        ((b + 1) ^ 2 * T + b) ∧
    (((b + 1) * T + 1) * l + (b + 1) * L = ((b + 1) * T + 1) * r + (b + 1) * R ↔ l = r ∧ L = R) :=
        by
  constructor
  · exact (Nat.add_le_add (Nat.mul_le_mul_left ((b + 1) * T + 1) hc)
      (Nat.mul_le_mul_left (b + 1) ht)).trans (le_of_eq (by ring))
  constructor
  · intro h
    have he : l = r := by
      rcases lt_trichotomy l r with hlt | hEq | hgt
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
        have hj : j < b + 1 := by omega
        have e : (b + 1) * L = (b + 1) * (T * j + R) + j := by
          rw [mul_add ((b + 1) * T + 1) l] at h
          linear_combination h
        have hmod := congrArg (fun n : ℕ => n % (b + 1)) e
        simp only [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
        omega
      · exact hEq
      · have h1 := Nat.mul_le_mul_left ((b + 1) * T + 1) (show r + 1 ≤ l from hgt)
        have h2 := Nat.mul_le_mul_left (b + 1) ht
        rw [mul_add, mul_one] at h1
        rw [mul_add] at h2
        omega
    subst r
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) (Nat.add_left_cancel h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Evaluation with the unary symbol read as `τ`. -/
abbrev ev := evalF tauKit.f

theorem combine_correct (b : ℕ) (w : ℕ → ℕ) (cs : List Pair)
    (h : ∀ c ∈ cs, ev w c.2 ≤ ev w c.1 + b) :
    ev w (combine b cs).2.2 ≤ ev w (combine b cs).2.1 + (combine b cs).1 ∧
    (ev w (combine b cs).2.1 = ev w (combine b cs).2.2 ↔
       ∀ c ∈ cs, ev w c.1 = ev w c.2) := by
  induction cs with
  | nil => simp [combine, ev, evalF]
  | cons c cs ih =>
    obtain ⟨ht, he⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hs := step_correct (h c (List.mem_cons_self ..)) ht
    rw [show combine b (c::cs) = step b c (combine b cs) from rfl]
    simp only [step, ev, evalF, evalF_smul, List.forall_mem_cons]
    exact ⟨hs.1, hs.2.trans (and_congr_right fun _ => he)⟩

theorem combine_depth (b : ℕ) (cs : List Pair) (h : ∀ c ∈ cs, c.1.depth ≤ 1 ∧ c.2.depth ≤ 1) :
    (combine b cs).2.1.depth ≤ 1 ∧ (combine b cs).2.2.depth ≤ 1 := by
  induction cs with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨i1, i2⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    obtain ⟨c1, c2⟩ := h c (List.mem_cons_self ..)
    exact ⟨max_le (depth_smul _ c1) (depth_smul _ i1), max_le (depth_smul _ c2) (depth_smul _ i2)⟩

theorem primrec_step (b : ℕ) : Primrec₂ (step b) := by
  have hW : Primrec fun p : Pair × Accum => (b + 1) * p.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const (b + 1)) (Primrec.fst.comp Primrec.snd))
  have hT : Primrec fun p : Pair × Accum => (b + 1) ^ 2 * p.2.1 + b :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const ((b + 1) ^ 2))
      (Primrec.fst.comp Primrec.snd)) (Primrec.const b)
  have hL : Primrec fun p : Pair × Accum =>
      Tm.add (smul ((b + 1) * p.2.1 + 1) p.1.1) (smul (b + 1) p.2.2.1) :=
    Tm.primrec_add.comp (primrec_smul.comp hW (Primrec.fst.comp Primrec.fst))
      (primrec_smul.comp (Primrec.const (b + 1)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hR : Primrec fun p : Pair × Accum =>
      Tm.add (smul ((b + 1) * p.2.1 + 1) p.1.2) (smul (b + 1) p.2.2.2) :=
    Tm.primrec_add.comp (primrec_smul.comp hW (Primrec.snd.comp Primrec.fst))
      (primrec_smul.comp (Primrec.const (b + 1)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact hT.pair (hL.pair hR)

theorem primrec_combine (b : ℕ) : Primrec (combine b) :=
  (Primrec.list_foldr Primrec.id (Primrec.const (0, Tm.num 0, Tm.num 0))
    ((primrec_step b).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

end TauDepthOne
