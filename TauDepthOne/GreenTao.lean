/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Merge

/-!
# The prime pattern from the Green–Tao corollary, and the main theorems

`TauDepthOne.GreenTaoCor` states Corollary 1.9 of B. Green and T. Tao, *Linear equations in primes*,
Ann. of Math. 171 (2010), 1753–1850, for open cones cut out by finitely many strict homogeneous
linear inequalities; such a cone is open and convex, so this is a special case of the published
statement. Finite complexity is replaced by its characterization in Lemma 1.6 there, in the strong
form that the linear parts are pairwise linearly independent. The corollary was proved assuming the
inverse conjecture `GI(s)` and the Möbius–nilsequences conjecture `MN(s)`, which are now theorems
(`GI(2)`: Green–Tao, Proc. Edinb. Math. Soc. 51 (2008); `GI(s)` in general: Green–Tao–Ziegler,
Ann. of Math. 176 (2012); `MN(s)`: Green–Tao, Ann. of Math. 175 (2012)).
`GreenTaoCor` is not proved here; it is an explicit hypothesis.

`TauDepthOne.pattern_of_greenTao` derives the prime pattern `TauDepthOne.Pattern c₁ c₂ c₃ 10 1`
from it, for any `10 ≤ c₁ < c₂ < c₃` divisible by every prime below 29, and
`TauDepthOne.pattern_P` gives it for `c = (P, 2P, 3P)` with `P = 2·3·5·7·11·13·17·19·23`.

Main theorems, assuming only `GreenTaoCor`:
* `TauDepthOne.single_depth_one_tau_undecidable_of_greenTao`;
* `TauDepthOne.single_depth_one_tau_re_of_greenTao`;
* `TauDepthOne.single_depth_one_tau_param_undecidable_of_greenTao`.
-/

namespace TauDepthOne

/-- The value `c + Σ_k L_k n_k` of an affine form. -/
def affV {δ : Type} [Fintype δ] (L : δ → ℤ) (c : ℤ) (n : δ → ℤ) : ℤ := c + ∑ k, L k * n k

/-- **Green–Tao, Corollary 1.9, for polyhedral open cones** (with `GI` and `MN` discharged by
Green–Tao–Ziegler and Green–Tao). Let `ψ_i(n) = c_i + L_i·n` (`i < t`, `t ≥ 1`) be affine forms on
`ℤ^d` whose linear parts are nonzero and pairwise linearly independent, and let
`K = {x : A_j·x > 0 for all j}`.
Suppose that for every prime `p` some `n ∈ ℤ^d` has every `ψ_i(n)` prime to `p`, and that some
`n ∈ K ∩ ℤ^d` has every `L_i·n > 0`. Then infinitely many `n ∈ K ∩ ℤ^d` have every `ψ_i(n)` a
(positive) prime. Used only as an explicit hypothesis. -/
def GreenTaoCor : Prop :=
  ∀ (d t a : ℕ) (L : Fin t → Fin d → ℤ) (c : Fin t → ℤ) (A : Fin a → Fin d → ℤ),
    0 < t →
    (∀ i, ∃ k, L i k ≠ 0) →
    (∀ i j, i ≠ j → ∃ k l, L i k * L j l ≠ L i l * L j k) →
    (∀ p : ℕ, p.Prime → ∃ n : Fin d → ℤ, ∀ i, ¬ (p : ℤ) ∣ affV (L i) (c i) n) →
    (∃ n : Fin d → ℤ, (∀ j, 0 < affV (A j) 0 n) ∧ ∀ i, 0 < affV (L i) 0 n) →
    Set.Infinite {n : Fin d → ℤ | (∀ j, 0 < affV (A j) 0 n) ∧
      ∀ i, ∃ q : ℕ, q.Prime ∧ affV (L i) (c i) n = q}

theorem affV_reindex {δ δ' : Type} [Fintype δ] [Fintype δ'] (e : δ ≃ δ') (L : δ → ℤ) (c : ℤ)
    (n : δ → ℤ) : affV (fun k => L (e.symm k)) c (fun k => n (e.symm k)) = affV L c n := by
  unfold affV
  congr 1
  exact Equiv.sum_comp e.symm (fun k => L k * n k)

/-- The corollary with forms, variables and inequalities indexed by arbitrary finite types. -/
theorem greenTao_fintype (hGT : GreenTaoCor) {ι δ α : Type} [Fintype ι] [Fintype δ] [Fintype α]
    [Nonempty ι]
    (L : ι → δ → ℤ) (c : ι → ℤ) (A : α → δ → ℤ)
    (hnz : ∀ i, ∃ k, L i k ≠ 0)
    (hind : ∀ i j, i ≠ j → ∃ k l, L i k * L j l ≠ L i l * L j k)
    (hloc : ∀ p : ℕ, p.Prime → ∃ n : δ → ℤ, ∀ i, ¬ (p : ℤ) ∣ affV (L i) (c i) n)
    (hinf : ∃ n : δ → ℤ, (∀ j, 0 < affV (A j) 0 n) ∧ ∀ i, 0 < affV (L i) 0 n) :
    Set.Infinite {n : δ → ℤ | (∀ j, 0 < affV (A j) 0 n) ∧
      ∀ i, ∃ q : ℕ, q.Prime ∧ affV (L i) (c i) n = q} := by
  let eι := Fintype.equivFin ι
  let eδ := Fintype.equivFin δ
  let eα := Fintype.equivFin α
  let L' : Fin (Fintype.card ι) → Fin (Fintype.card δ) → ℤ := fun i k => L (eι.symm i) (eδ.symm k)
  let c' : Fin (Fintype.card ι) → ℤ := fun i => c (eι.symm i)
  let A' : Fin (Fintype.card α) → Fin (Fintype.card δ) → ℤ := fun j k => A (eα.symm j) (eδ.symm k)
  have key : ∀ (M : δ → ℤ) (b : ℤ) (n : δ → ℤ),
      affV (fun k => M (eδ.symm k)) b (fun k => n (eδ.symm k)) = affV M b n :=
    fun M b n => affV_reindex eδ M b n
  have h := hGT _ _ _ L' c' A' Fintype.card_pos
    (fun i => by
      obtain ⟨k, hk⟩ := hnz (eι.symm i)
      exact ⟨eδ k, by simpa [L'] using hk⟩)
    (fun i j hij => by
      obtain ⟨k, l, hkl⟩ := hind (eι.symm i) (eι.symm j) (fun h => hij (eι.symm.injective h))
      exact ⟨eδ k, eδ l, by simpa [L'] using hkl⟩)
    (fun p hp => by
      obtain ⟨n, hn⟩ := hloc p hp
      exact ⟨fun k => n (eδ.symm k), fun i => by rw [key]; exact hn _⟩)
    (by
      obtain ⟨n, h1, h2⟩ := hinf
      exact ⟨fun k => n (eδ.symm k), fun j => by rw [key]; exact h1 _,
        fun i => by rw [key]; exact h2 _⟩)
  have himg : (fun n' : Fin (Fintype.card δ) → ℤ => fun v => n' (eδ v)) ''
      {n : Fin (Fintype.card δ) → ℤ | (∀ j, 0 < affV (A' j) 0 n) ∧
        ∀ i, ∃ q : ℕ, q.Prime ∧ affV (L' i) (c' i) n = q} ⊆
      {n : δ → ℤ | (∀ j, 0 < affV (A j) 0 n) ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ affV (L i) (c i) n = q} := by
    rintro _ ⟨n', ⟨h1, h2⟩, rfl⟩
    have e2 : (fun k => (fun v => n' (eδ v)) (eδ.symm k)) = n' := by funext k; simp
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have := h1 (eα j)
      have eA : A' (eα j) = fun k => A j (eδ.symm k) := by funext k; simp [A']
      rw [eA, ← e2] at this
      beta_reduce at this
      rw [key (A j) 0 (fun v => n' (eδ v))] at this
      exact this
    · obtain ⟨q, hq, hq'⟩ := h2 (eι i)
      have eL : L' (eι i) = fun k => L i (eδ.symm k) := by funext k; simp [L']
      have ec : c' (eι i) = c i := by simp [c']
      rw [eL, ec, ← e2] at hq'
      beta_reduce at hq'
      rw [key (L i) (c i) (fun v => n' (eδ v))] at hq'
      exact ⟨q, hq, hq'⟩
  refine Set.Infinite.mono himg (h.image ?_)
  intro x _ y _ hxy
  funext k
  have := congrFun hxy (eδ.symm k)
  simpa using this

/-! ## The system of forms -/

/-- Variables: `none` is `β`; `some (b, false)` and `some (b, true)` are `u_b` and `v_b`. -/
abbrev GVar := Option (Fin 3 × Bool)

/-- Forms: `none` is `β`; `some (b, k, j)` is lift `j` of direction `k` in block `b`. -/
abbrev GForm := Option (Fin 3 × Fin 5 × Fin 7)

/-- Cone inequalities: `β > 0` and, for each block, `v > β`, `v < 2β`, `u > 4β`, `u < 5β`. -/
abbrev GCone := Option (Fin 3 × Fin 4)

/-- Coefficient of `u` in direction `k`; the five forms are `u`, `v`, `u+v+3h`, `u−v+h`,
`u+2v+2h`. -/
def dirA : Fin 5 → ℤ := ![1, 0, 1, 1, 1]
/-- Coefficient of `v` in direction `k`. -/
def dirB : Fin 5 → ℤ := ![0, 1, 1, -1, 2]
/-- Coefficient of `h` in direction `k`. -/
def dirE : Fin 5 → ℤ := ![0, 0, 3, 1, 2]
/-- Coefficient of `β` in lift `j`: `r`, `c₁β ± r`, `c₂β ± r`, `c₃β ± r`. -/
def liftG (c₁ c₂ c₃ : ℤ) : Fin 7 → ℤ := ![0, c₁, c₁, c₂, c₂, c₃, c₃]
/-- Sign of `r` in lift `j`. -/
def liftS : Fin 7 → ℤ := ![1, 1, -1, 1, -1, 1, -1]

/-- Linear parts of the forms. -/
def formL (c₁ c₂ c₃ : ℤ) : GForm → GVar → ℤ
  | none, none => 1
  | none, some _ => 0
  | some (_, _, j), none => liftG c₁ c₂ c₃ j
  | some (b, k, j), some (b', f) =>
      if b' = b then liftS j * (if f then dirB k else dirA k) else 0

/-- Constant terms of the forms, for the three numbers `h b`. -/
def formC (h : Fin 3 → ℤ) : GForm → ℤ
  | none => 0
  | some (b, k, j) => liftS j * (dirE k * h b)

/-- The cone. -/
def coneA : GCone → GVar → ℤ
  | none, none => 1
  | none, some _ => 0
  | some (_, i), none => ![-1, 2, -4, 5] i
  | some (b, i), some (b', f) =>
      if b' = b then (if f then ![1, -1, 0, 0] i else ![0, 0, 1, -1] i) else 0

theorem sum_gvar (M : GVar → ℤ) :
    ∑ k, M k = M none + ∑ b : Fin 3, (M (some (b, false)) + M (some (b, true))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [add_comm]

theorem sum_block {b : Fin 3} (X Y : Fin 3 → ℤ) :
    ∑ b' : Fin 3, ((if b' = b then X b' else 0) + (if b' = b then Y b' else 0)) = X b + Y b := by
  fin_cases b <;> simp [Fin.sum_univ_three]

theorem affV_none (c₁ c₂ c₃ : ℤ) (n : GVar → ℤ) (e : ℤ) :
    affV (formL c₁ c₂ c₃ none) e n = e + n none := by
  unfold affV
  rw [sum_gvar]
  simp [formL]

theorem affV_some (c₁ c₂ c₃ : ℤ) (n : GVar → ℤ) (e : ℤ) (b : Fin 3) (k : Fin 5) (j : Fin 7) :
    affV (formL c₁ c₂ c₃ (some (b, k, j))) e n = e + (liftG c₁ c₂ c₃ j * n none +
      liftS j * (dirA k * n (some (b, false)) + dirB k * n (some (b, true)))) := by
  unfold affV
  rw [sum_gvar]
  have h := sum_block (b := b) (fun b' => liftS j * dirA k * n (some (b', false)))
    (fun b' => liftS j * dirB k * n (some (b', true)))
  simp only [formL, Bool.false_eq_true, ↓reduceIte, ite_mul, zero_mul]
  simp only [mul_assoc] at h ⊢
  rw [h]
  ring

theorem affV_cone_none (n : GVar → ℤ) : affV (coneA none) 0 n = n none := by
  unfold affV
  rw [sum_gvar]
  simp [coneA]

theorem affV_cone_some (n : GVar → ℤ) (b : Fin 3) (i : Fin 4) :
    affV (coneA (some (b, i))) 0 n = ![-1, 2, -4, 5] i * n none +
      (![0, 0, 1, -1] i * n (some (b, false)) + ![1, -1, 0, 0] i * n (some (b, true))) := by
  unfold affV
  rw [sum_gvar]
  have h := sum_block (b := b) (fun b' => ![0, 0, 1, -1] i * n (some (b', false)))
    (fun b' => ![1, -1, 0, 0] i * n (some (b', true)))
  simp only [coneA, Bool.false_eq_true, ↓reduceIte, ite_mul, zero_mul] at h ⊢
  rw [h]
  ring

/-! ## Finite complexity: the linear parts are pairwise independent -/

/-- A coordinate of block `b` where direction `k` has a nonzero coefficient. -/
def bcoord (b : Fin 3) (k : Fin 5) : GVar := some (b, decide (k = 1))

theorem dir_at_ne (k : Fin 5) : (if decide (k = 1) then dirB k else dirA k) ≠ 0 := by
  fin_cases k <;> simp [dirA, dirB]

theorem dir_det (k k' : Fin 5) (h : k ≠ k') : dirA k * dirB k' - dirB k * dirA k' ≠ 0 := by
  fin_cases k <;> fin_cases k' <;> simp_all [dirA, dirB]

theorem liftS_ne (j : Fin 7) : liftS j ≠ 0 := by fin_cases j <;> simp [liftS]

theorem lift_ne {c₁ c₂ c₃ : ℤ} (h0 : 0 < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (j j' : Fin 7)
    (h : j ≠ j') : liftG c₁ c₂ c₃ j * liftS j' ≠ liftG c₁ c₂ c₃ j' * liftS j := by
  fin_cases j <;> fin_cases j' <;> simp_all [liftG, liftS] <;> omega

theorem formL_nz (c₁ c₂ c₃ : ℤ) (i : GForm) : ∃ k, formL c₁ c₂ c₃ i k ≠ 0 := by
  rcases i with _ | ⟨b, k, j⟩
  · exact ⟨none, by simp [formL]⟩
  · refine ⟨bcoord b k, ?_⟩
    simp only [bcoord, formL, ↓reduceIte]
    exact mul_ne_zero (liftS_ne j) (dir_at_ne k)

theorem formL_ind {c₁ c₂ c₃ : ℤ} (h0 : 0 < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (i i' : GForm)
    (hii : i ≠ i') : ∃ k l, formL c₁ c₂ c₃ i k * formL c₁ c₂ c₃ i' l
      ≠ formL c₁ c₂ c₃ i l * formL c₁ c₂ c₃ i' k := by
  rcases i with _ | ⟨b, k, j⟩ <;> rcases i' with _ | ⟨b', k', j'⟩
  · exact absurd rfl hii
  · refine ⟨none, bcoord b' k', ?_⟩
    simp only [bcoord, formL, ↓reduceIte, one_mul, zero_mul]
    exact mul_ne_zero (liftS_ne j') (dir_at_ne k')
  · refine ⟨bcoord b k, none, ?_⟩
    simp only [bcoord, formL, ↓reduceIte, mul_one, mul_zero]
    exact mul_ne_zero (liftS_ne j) (dir_at_ne k)
  · by_cases hb : b = b'
    · subst hb
      by_cases hk : k = k'
      · subst hk
        have hj : j ≠ j' := fun h => hii (by rw [h])
        refine ⟨none, bcoord b k, ?_⟩
        simp only [bcoord, formL, ↓reduceIte]
        intro heq
        have hd := dir_at_ne k
        have hl := lift_ne h0 h12 h23 j j' hj
        apply hl
        have : (if decide (k = 1) = true then dirB k else dirA k) *
            (liftG c₁ c₂ c₃ j * liftS j' - liftG c₁ c₂ c₃ j' * liftS j) = 0 := by
          linear_combination heq
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hd
        · linarith
      · refine ⟨some (b, false), some (b, true), ?_⟩
        simp only [formL, ↓reduceIte, Bool.false_eq_true]
        intro heq
        have : liftS j * liftS j' * (dirA k * dirB k' - dirB k * dirA k') = 0 := by
          linear_combination heq
        rcases mul_eq_zero.mp this with h | h
        · exact mul_ne_zero (liftS_ne j) (liftS_ne j') h
        · exact dir_det k k' hk h
    · refine ⟨bcoord b k, bcoord b' k', ?_⟩
      simp only [bcoord, formL, ↓reduceIte, hb, Ne.symm hb, mul_zero]
      exact mul_ne_zero (mul_ne_zero (liftS_ne j) (dir_at_ne k))
        (mul_ne_zero (liftS_ne j') (dir_at_ne k'))

/-! ## Local solvability -/

theorem liftS_sq (j : Fin 7) : liftS j * liftS j = 1 := by fin_cases j <;> simp [liftS]

/-- One block is locally solvable at every prime. -/
theorem block_local {p : ℕ} (hp : p.Prime) {c₁ c₂ c₃ : ℤ}
    (hc : p < 29 → ∀ j, (p : ℤ) ∣ liftG c₁ c₂ c₃ j) (h : ℤ) (hh : h % 6 = 1) :
    ∃ u v : ℤ, ∀ k j,
      ¬ (p : ℤ) ∣ liftG c₁ c₂ c₃ j + liftS j * (dirA k * u + dirB k * v + dirE k * h) := by
  have h2 := hp.two_le
  by_cases hp23 : p ≤ 3
  · have hdiv := hc (by omega)
    have d1 := hdiv 1
    have d3 := hdiv 3
    have d5 := hdiv 5
    simp only [liftG] at d1 d3 d5
    norm_num at d1 d3 d5
    refine ⟨1, 1, fun k j => ?_⟩
    interval_cases p <;> fin_cases k <;> fin_cases j <;>
      simp [liftG, liftS, dirA, dirB, dirE] <;> omega
  · have h5 : 5 ≤ p := by
      rcases Nat.lt_or_ge p 5 with h | h
      · have : p = 4 := by omega
        subst this; norm_num at hp
      · exact h
    have := Fact.mk hp
    let F : Finset (ZMod p) := Finset.univ.image
      (fun j : Fin 7 => -((liftS j : ℤ) : ZMod p) * ((liftG c₁ c₂ c₃ j : ℤ) : ZMod p))
    have hF : 4 * F.card < p := by
      by_cases h29 : p < 29
      · have hsub : F ⊆ {0} := by
          intro y hy
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
          rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hc h29 j)]
          simp
        have := Finset.card_le_card hsub
        simp at this
        omega
      · have : F.card ≤ 7 := le_trans Finset.card_image_le (by simp)
        omega
    have hcard : (Finset.univ : Finset (ZMod p)).card = p := by
      rw [Finset.card_univ, ZMod.card]
    have key : ∀ r : ZMod p, r ∉ F → ∀ j,
        ((liftG c₁ c₂ c₃ j : ℤ) : ZMod p) + ((liftS j : ℤ) : ZMod p) * r ≠ 0 := by
      intro r hr j h0
      apply hr
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      have hs : ((liftS j : ℤ) : ZMod p) * ((liftS j : ℤ) : ZMod p) = 1 := by
        rw [← Int.cast_mul, liftS_sq]; simp
      linear_combination (-((liftS j : ℤ) : ZMod p)) * h0 + r * hs
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := F)
      (t := Finset.univ) (by omega)
    let G : Finset (ZMod p) := F ∪ F.image (fun f => f - v - 3 * (h : ZMod p)) ∪
      F.image (fun f => f + v - (h : ZMod p)) ∪ F.image (fun f => f - 2 * v - 2 * (h : ZMod p))
    have hG : G.card < p := by
      have e1 := Finset.card_union_le (F ∪ F.image (fun f => f - v - 3 * (h : ZMod p)) ∪
        F.image (fun f => f + v - (h : ZMod p))) (F.image (fun f => f - 2 * v - 2 * (h : ZMod p)))
      have e2 := Finset.card_union_le (F ∪ F.image (fun f => f - v - 3 * (h : ZMod p)))
        (F.image (fun f => f + v - (h : ZMod p)))
      have e3 := Finset.card_union_le F (F.image (fun f => f - v - 3 * (h : ZMod p)))
      have i1 := Finset.card_image_le (s := F) (f := fun f => f - v - 3 * (h : ZMod p))
      have i2 := Finset.card_image_le (s := F) (f := fun f => f + v - (h : ZMod p))
      have i3 := Finset.card_image_le (s := F) (f := fun f => f - 2 * v - 2 * (h : ZMod p))
      show (F ∪ F.image (fun f => f - v - 3 * (h : ZMod p)) ∪
        F.image (fun f => f + v - (h : ZMod p)) ∪
        F.image (fun f => f - 2 * v - 2 * (h : ZMod p))).card < p
      omega
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := G)
      (t := Finset.univ) (by omega)
    simp only [G, Finset.mem_union, not_or] at hu
    obtain ⟨⟨⟨hu0, hu1⟩, hu2⟩, hu3⟩ := hu
    refine ⟨(u.val : ℤ), (v.val : ℤ), fun k j => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    apply key _ _ j
    fin_cases k <;> simp only [dirA, dirB, dirE] <;> push_cast <;> intro hm
    · simp at hm; exact hu0 hm
    · simp at hm; exact hv hm
    · apply hu1
      exact Finset.mem_image.mpr ⟨_, hm, by ring⟩
    · apply hu2
      exact Finset.mem_image.mpr ⟨_, hm, by ring⟩
    · apply hu3
      exact Finset.mem_image.mpr ⟨_, hm, by ring⟩

/-- The whole system is locally solvable at every prime. -/
theorem system_local {c₁ c₂ c₃ : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → p < 29 → p ∣ c₁ ∧ p ∣ c₂ ∧ p ∣ c₃)
    (hb : Fin 3 → ℤ) (hh : ∀ b, hb b % 6 = 1) (p : ℕ) (hp : p.Prime) :
    ∃ n : GVar → ℤ, ∀ i, ¬ (p : ℤ) ∣ affV (formL c₁ c₂ c₃ i) (formC hb i) n := by
  have hc : p < 29 → ∀ j, (p : ℤ) ∣ liftG c₁ c₂ c₃ j := by
    intro h29 j
    obtain ⟨d1, d2, d3⟩ := hdiv p hp h29
    fin_cases j <;> simp [liftG] <;> exact_mod_cast (by assumption)
  have hblk : ∀ b : Fin 3, ∃ u v : ℤ, ∀ k j, ¬ (p : ℤ) ∣
      liftG c₁ c₂ c₃ j + liftS j * (dirA k * u + dirB k * v + dirE k * hb b) :=
    fun b => block_local hp hc (hb b) (hh b)
  choose U V hUV using hblk
  refine ⟨fun x => match x with
    | none => 1
    | some (b, false) => U b
    | some (b, true) => V b, fun i => ?_⟩
  rcases i with _ | ⟨b, k, j⟩
  · rw [affV_none]
    simp only [formC, zero_add]
    intro hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    norm_cast at this
    exact hp.one_lt.ne' this
  · rw [affV_some]
    have e : formC hb (some (b, k, j)) + (liftG c₁ c₂ c₃ j * 1 +
        liftS j * (dirA k * U b + dirB k * V b)) =
        liftG c₁ c₂ c₃ j + liftS j * (dirA k * U b + dirB k * V b + dirE k * hb b) := by
      simp only [formC]; ring
    simp only
    rw [e]
    exact hUV b k j

/-- A point of the cone at which every linear part is positive. -/
theorem system_infty {c₁ c₂ c₃ : ℕ} (h10 : 10 ≤ c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) :
    ∃ n : GVar → ℤ, (∀ a, 0 < affV (coneA a) 0 n) ∧ ∀ i, 0 < affV (formL c₁ c₂ c₃ i) 0 n := by
  refine ⟨fun x => match x with
    | none => 2
    | some (_, false) => 9
    | some (_, true) => 3, fun a => ?_, fun i => ?_⟩
  · rcases a with _ | ⟨b, i⟩
    · rw [affV_cone_none]; norm_num
    · rw [affV_cone_some]
      fin_cases i <;> simp
  · rcases i with _ | ⟨b, k, j⟩
    · rw [affV_none]; norm_num
    · rw [affV_some]
      fin_cases k <;> fin_cases j <;> simp [liftG, liftS, dirA, dirB] <;> omega

/-- Points of the cone with `β ≤ B` lie in a box. -/
theorem cone_box (B : ℤ) :
    {n : GVar → ℤ | (∀ a, 0 < affV (coneA a) 0 n) ∧ n none ≤ B} ⊆
      Set.pi Set.univ (fun _ => Set.Icc 0 (5 * B)) := by
  rintro n ⟨hn, hB⟩ x -
  have h0 := hn none
  rw [affV_cone_none] at h0
  rcases x with _ | ⟨b, f⟩
  · exact ⟨h0.le, by omega⟩
  · have a0 := hn (some (b, 0))
    have a1 := hn (some (b, 1))
    have a2 := hn (some (b, 2))
    have a3 := hn (some (b, 3))
    rw [affV_cone_some] at a0 a1 a2 a3
    simp at a0 a1 a2 a3
    cases f <;> constructor <;> omega

/-! ## From prime values to the pattern -/

/-- One tie from the seven prime lifts of one value `r`. -/
theorem tie_of_lifts {c₁ c₂ c₃ r β : ℕ} {ri : ℤ} (h10 : 10 ≤ c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (hr : (r : ℤ) = ri) (hβr : β < r) (hr10 : r < 10 * β)
    (hpr : ∀ j, ∃ q : ℕ, q.Prime ∧ liftG c₁ c₂ c₃ j * β + liftS j * ri = q) :
    TiePrimes c₁ c₂ c₃ 10 1 r β := by
  have hc : ∀ c : ℕ, 10 ≤ c → r < c * β := fun c hc =>
    lt_of_lt_of_le hr10 (Nat.mul_le_mul_right β hc)
  have plus : ∀ (c : ℕ) (j : Fin 7), liftG c₁ c₂ c₃ j = c → liftS j = 1 → (c * β + r).Prime := by
    intro c j hg hs
    obtain ⟨q, hq, hq'⟩ := hpr j
    rw [hg, hs, ← hr] at hq'
    have : c * β + r = q := by exact_mod_cast (by push_cast; linarith : ((c * β + r : ℕ) : ℤ) = q)
    rw [this]; exact hq
  have minus : ∀ (c : ℕ) (j : Fin 7), 10 ≤ c → liftG c₁ c₂ c₃ j = c → liftS j = -1 →
      (c * β - r).Prime := by
    intro c j h hg hs
    obtain ⟨q, hq, hq'⟩ := hpr j
    rw [hg, hs, ← hr] at hq'
    have hle : r ≤ c * β := (hc c h).le
    have : c * β - r = q := by
      have e : ((c * β - r : ℕ) : ℤ) = (c : ℤ) * β - r := by push_cast [Nat.cast_sub hle]; ring
      exact_mod_cast (by linarith : ((c * β - r : ℕ) : ℤ) = q)
    rw [this]; exact hq
  refine ⟨?_, by omega, by omega, by omega, ⟨plus c₁ 1 rfl rfl, hc c₁ h10, minus c₁ 2 h10 rfl rfl⟩,
    ⟨plus c₂ 3 rfl rfl, hc c₂ (by omega), minus c₂ 4 (by omega) rfl rfl⟩,
    ⟨plus c₃ 5 rfl rfl, hc c₃ (by omega), minus c₃ 6 (by omega) rfl rfl⟩⟩
  obtain ⟨q, hq, hq'⟩ := hpr 0
  simp only [liftG, liftS] at hq'
  norm_num at hq'
  rw [← hr] at hq'
  have : r = q := by exact_mod_cast hq'
  rw [this]; exact hq

/-- One block from its prime values. -/
theorem block_of_values {c₁ c₂ c₃ β U V h : ℕ} (h10 : 10 ≤ c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (hV1 : β < V) (hV2 : V < 2 * β) (hU1 : 4 * β < U) (hU2 : U < 5 * β) (hh : 2 * h < β)
    (hpr : ∀ k j, ∃ q : ℕ, q.Prime ∧
      liftG c₁ c₂ c₃ j * β + liftS j * (dirA k * U + dirB k * V + dirE k * h) = q) :
    BlockPrimes c₁ c₂ c₃ 10 1 β h := by
  refine ⟨U, V, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact tie_of_lifts h10 h12 h23 (ri := dirA 0 * U + dirB 0 * V + dirE 0 * h)
      (by simp [dirA, dirB, dirE]) (by omega) (by omega) (hpr 0)
  · exact tie_of_lifts h10 h12 h23 (ri := dirA 1 * U + dirB 1 * V + dirE 1 * h)
      (by simp [dirA, dirB, dirE]) (by omega) (by omega) (hpr 1)
  · exact tie_of_lifts h10 h12 h23 (ri := dirA 2 * U + dirB 2 * V + dirE 2 * h)
      (by simp [dirA, dirB, dirE]) (by omega) (by omega) (hpr 2)
  · exact tie_of_lifts h10 h12 h23 (ri := dirA 3 * U + dirB 3 * V + dirE 3 * h)
      (by simp [dirA, dirB, dirE]; push_cast [Nat.cast_sub (by omega : V ≤ U + h)]; ring)
      (by omega) (by omega) (hpr 3)
  · exact tie_of_lifts h10 h12 h23 (ri := dirA 4 * U + dirB 4 * V + dirE 4 * h)
      (by simp [dirA, dirB, dirE]) (by omega) (by omega) (hpr 4)

/-- **The prime pattern from the Green–Tao corollary.** For `10 ≤ c₁ < c₂ < c₃`, each divisible by
every prime below 29, `GreenTaoCor` gives `Pattern c₁ c₂ c₃ 10 1`. -/
theorem pattern_of_greenTao (hGT : GreenTaoCor) {c₁ c₂ c₃ : ℕ} (h10 : 10 ≤ c₁) (h12 : c₁ < c₂)
    (h23 : c₂ < c₃) (hdiv : ∀ p : ℕ, p.Prime → p < 29 → p ∣ c₁ ∧ p ∣ c₂ ∧ p ∣ c₃) :
    Pattern c₁ c₂ c₃ 10 1 := by
  intro x
  let hb : Fin 3 → ℤ := ![1, 6 * x + 1, 6 * x + 7]
  have hh : ∀ b, hb b % 6 = 1 := by intro b; fin_cases b <;> simp [hb]
  have hS := greenTao_fintype hGT (formL c₁ c₂ c₃) (formC hb) coneA (formL_nz _ _ _)
    (formL_ind (by omega) (by omega) (by omega)) (system_local hdiv hb hh)
    (system_infty h10 h12 h23)
  let B : ℤ := (cutoff c₃ 10 1 : ℤ) + 2 * (6 * x + 7) + 1
  have hfin : {n : GVar → ℤ | (∀ a, 0 < affV (coneA a) 0 n) ∧ n none ≤ B}.Finite :=
    (Set.Finite.pi (fun _ => Set.finite_Icc 0 (5 * B))).subset (cone_box B)
  obtain ⟨n, ⟨hcone, hprime⟩, hnB⟩ := hS.exists_notMem_finite hfin
  have hβB : B < n none := by
    by_contra hc
    exact hnB ⟨hcone, not_lt.mp hc⟩
  obtain ⟨β, hβ, hβe⟩ := hprime none
  rw [affV_none] at hβe
  simp only [formC, zero_add] at hβe
  rw [hβe] at hβB
  have hcut : cutoff c₃ 10 1 < β := by
    have : ((cutoff c₃ 10 1 : ℕ) : ℤ) < β := by simp only [B] at hβB; omega
    exact_mod_cast this
  have hx : 2 * (6 * x + 7) < β := by
    have : ((2 * (6 * x + 7) : ℕ) : ℤ) < β := by push_cast; simp only [B] at hβB; omega
    exact_mod_cast this
  have blk : ∀ (b : Fin 3) (h : ℕ), hb b = h → 2 * h < β → BlockPrimes c₁ c₂ c₃ 10 1 β h := by
    intro b h hbh h2
    have a0 := hcone (some (b, 0))
    have a1 := hcone (some (b, 1))
    have a2 := hcone (some (b, 2))
    have a3 := hcone (some (b, 3))
    rw [affV_cone_some] at a0 a1 a2 a3
    simp at a0 a1 a2 a3
    rw [hβe] at a0 a1 a2 a3
    obtain ⟨U, hU⟩ : ∃ U : ℕ, n (some (b, false)) = U :=
      ⟨(n (some (b, false))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨V, hV⟩ : ∃ V : ℕ, n (some (b, true)) = V :=
      ⟨(n (some (b, true))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    simp only [hU, hV] at a0 a1 a2 a3
    have b1 : β < V := by omega
    have b2 : V < 2 * β := by omega
    have b3 : 4 * β < U := by omega
    have b4 : U < 5 * β := by omega
    refine block_of_values (U := U) (V := V) h10 h12 h23 b1 b2 b3 b4 h2
      (fun k j => ?_)
    obtain ⟨q, hq, hq'⟩ := hprime (some (b, k, j))
    refine ⟨q, hq, ?_⟩
    rw [affV_some, hβe, hU, hV] at hq'
    simp only [formC, hbh] at hq'
    linear_combination hq'
  refine ⟨β, hβ, ?_, blk 0 1 rfl (by omega), blk 1 (6 * x + 1) (by simp [hb]) (by omega),
    blk 2 (6 * x + 7) (by simp [hb]) (by omega)⟩
  calc 1 * cutoff c₃ 10 1 < β := by omega
    _ ≤ β ^ 2 := Nat.le_self_pow (by norm_num) β

/-- `P = 2·3·5·7·11·13·17·19·23`, the product of the primes below 29. -/
def primorial23 : ℕ := 223092870

theorem primorial23_dvd (p : ℕ) (hp : p.Prime) (h29 : p < 29) : p ∣ primorial23 := by
  interval_cases p
  all_goals (try (norm_num at hp))
  all_goals norm_num [primorial23]

/-- **The prime pattern for `c = (P, 2P, 3P)`**, from the Green–Tao corollary. -/
theorem pattern_P (hGT : GreenTaoCor) :
    Pattern primorial23 (2 * primorial23) (3 * primorial23) 10 1 :=
  pattern_of_greenTao hGT (by norm_num [primorial23]) (by norm_num [primorial23])
    (by norm_num [primorial23])
    (fun p hp h29 => ⟨primorial23_dvd p hp h29, dvd_mul_of_dvd_right (primorial23_dvd p hp h29) _,
      dvd_mul_of_dvd_right (primorial23_dvd p hp h29) _⟩)

/-! ## The main theorems -/

/-- **One equation in `+` and `τ` of nesting depth one is undecidable**, given the Green–Tao
corollary `GreenTaoCor`. No computable predicate agrees with solvability in `ℕ` on the single
equations `s = t` whose sides are built from variables, numerals, `+` and `τ`, with `τ` applied
only to `τ`-free terms. -/
theorem single_depth_one_tau_undecidable_of_greenTao (hGT : GreenTaoCor) (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 1 → e.rhs.depth ≤ 1 →
      (P e ↔ ∃ w : ℕ → ℕ, e.lhs.evalTau w = e.rhs.evalTau w)) : ¬ ComputablePred P :=
  single_depth_one_tau_undecidable (by norm_num [primorial23]) (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num) (pattern_P hGT) P hP

/-- **Every computably enumerable set is defined by one depth-one equation in `+` and `τ`**, with
variable `0` as the parameter, given the Green–Tao corollary. -/
theorem single_depth_one_tau_re_of_greenTao (hGT : GreenTaoCor) {p : ℕ → Prop} (hp : REPred p) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w :=
  single_depth_one_tau_re (by norm_num [primorial23]) (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num) (pattern_P hGT) hp

/-- **One fixed depth-one equation in `+` and `τ` with a parameter**, given the Green–Tao corollary:
its solvability with variable `0` set to `n` is not a computable predicate of `n`. -/
theorem single_depth_one_tau_param_undecidable_of_greenTao (hGT : GreenTaoCor) :
    ∃ e : Eqn ℕ, e.lhs.depth ≤ 1 ∧ e.rhs.depth ≤ 1 ∧
      ¬ ComputablePred fun n : ℕ =>
        ∃ w : ℕ → ℕ, w 0 = n ∧ e.lhs.evalTau w = e.rhs.evalTau w :=
  single_depth_one_tau_param_undecidable (by norm_num [primorial23])
    (by norm_num [primorial23]) (by norm_num [primorial23]) (by norm_num)
    (pattern_P hGT)

end TauDepthOne
