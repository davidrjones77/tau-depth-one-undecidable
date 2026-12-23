/-
Copyright (c) 2026 David R. Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauDepthOne.Basic

/-!
# Flat languages: systems of atomic formulas

A *flat language* has addition, numerals and finitely many binary relation symbols. Its atomic
formulas are `x + y = z`, `x = c` and `r(x, y)`. A set is *existentially definable*
(`TauDepthOne.LDef`) if it is the projection of the solution set of a finite system of atomic
formulas.

If such a language defines multiplication, then every Diophantine set, and so (by the DPRM theorem)
every computably enumerable set, is defined by one fixed system with a parameter
(`TauDepthOne.exists_param_re`), and solvability of systems is undecidable
(`TauDepthOne.undecidable_of_mulDef`).
-/

namespace TauDepthOne

/-! ## Flat languages -/

/-- Atomic formulas of a flat language with `m` binary relation symbols, over variables `κ`:
`x + y = z`, `x = c` (a numeral), and `r(x, y)`. -/
inductive LAtom (m : ℕ) (κ : Type) where
  | add (x y z : κ)
  | const (x : κ) (c : ℕ)
  | rel (r : Fin m) (x y : κ)

/-- An interpretation of the `m` relation symbols on `ℕ`. -/
abbrev Rels (m : ℕ) : Type := Fin m → ℕ → ℕ → Prop

variable {m : ℕ}

namespace LAtom

variable {κ μ : Type}

/-- Truth of an atomic formula under an assignment. -/
def Holds (R : Rels m) (u : κ → ℕ) : LAtom m κ → Prop
  | add x y z => u x + u y = u z
  | const x c => u x = c
  | rel r x y => R r (u x) (u y)

/-- Renaming of variables. -/
def map (f : κ → μ) : LAtom m κ → LAtom m μ
  | add x y z => add (f x) (f y) (f z)
  | const x c => const (f x) c
  | rel r x y => rel r (f x) (f y)

theorem holds_map (R : Rels m) (f : κ → μ) (u : μ → ℕ) (a : LAtom m κ) :
    (a.map f).Holds R u ↔ a.Holds R (u ∘ f) := by
  cases a <;> rfl

/-- The variables of an atomic formula. -/
def vars : LAtom m κ → List κ
  | add x y z => [x, y, z]
  | const x _ => [x]
  | rel _ x y => [x, y]

theorem holds_congr (R : Rels m) {u u' : κ → ℕ} (a : LAtom m κ)
    (h : ∀ x ∈ a.vars, u x = u' x) : a.Holds R u ↔ a.Holds R u' := by
  cases a <;> simp_all [Holds, vars]

end LAtom

/-- A finite system of atomic formulas holds. -/
def LHolds (R : Rels m) {κ : Type} (u : κ → ℕ) (F : List (LAtom m κ)) : Prop :=
  ∀ a ∈ F, a.Holds R u

theorem lholds_map (R : Rels m) {κ μ : Type} (f : κ → μ) (u : μ → ℕ) (F : List (LAtom m κ)) :
    LHolds R u (F.map (LAtom.map f)) ↔ LHolds R (u ∘ f) F := by
  simp [LHolds, LAtom.holds_map]

theorem lholds_append (R : Rels m) {κ : Type} (u : κ → ℕ) (F G : List (LAtom m κ)) :
    LHolds R u (F ++ G) ↔ LHolds R u F ∧ LHolds R u G := by
  simp only [LHolds, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha); exacts [h1 a ha, h2 a ha]

section Def

variable {R : Rels m}

/-- `S` is existentially definable: the projection of the solution set of a finite system. -/
def LDef (R : Rels m) {γ : Type} (S : Set (γ → ℕ)) : Prop :=
  ∃ (δ : Type) (F : List (LAtom m (γ ⊕ δ))), ∀ w, w ∈ S ↔ ∃ e : δ → ℕ, LHolds R (Sum.elim w e) F

theorem LDef.ext {γ : Type} {S S' : Set (γ → ℕ)} (h : LDef R S) (H : ∀ w, w ∈ S ↔ w ∈ S') :
    LDef R S' := by
  obtain ⟨δ, F, hF⟩ := h; exact ⟨δ, F, fun w => (H w).symm.trans (hF w)⟩

theorem ldef_atom {γ : Type} (a : LAtom m γ) : LDef R {w | a.Holds R w} := by
  refine ⟨Empty, [a.map Sum.inl], fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, LHolds, List.mem_singleton, forall_eq, LAtom.holds_map]
  exact ⟨fun h => ⟨Empty.elim, h⟩, fun ⟨_, h⟩ => h⟩

/-- `w i = w j`, using one auxiliary variable equal to `0`. -/
theorem ldef_eqv {γ : Type} (i j : γ) : LDef R {w : γ → ℕ | w i = w j} := by
  refine ⟨Unit, [LAtom.const (Sum.inr ()) 0, LAtom.add (Sum.inl i) (Sum.inr ()) (Sum.inl j)],
    fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, LHolds, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, LAtom.Holds, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h; exact ⟨fun _ => 0, rfl, by simp [h]⟩
  · rintro ⟨e, h0, h1⟩; omega

theorem ldef_inter {γ : Type} {S T : Set (γ → ℕ)} (hS : LDef R S) (hT : LDef R T) :
    LDef R (S ∩ T) := by
  obtain ⟨δ₁, F₁, h₁⟩ := hS; obtain ⟨δ₂, F₂, h₂⟩ := hT
  let s₁ : γ ⊕ δ₁ → γ ⊕ (δ₁ ⊕ δ₂) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let s₂ : γ ⊕ δ₂ → γ ⊕ (δ₁ ⊕ δ₂) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  refine ⟨δ₁ ⊕ δ₂, F₁.map (LAtom.map s₁) ++ F₂.map (LAtom.map s₂), fun w => ?_⟩
  rw [Set.mem_inter_iff, h₁, h₂]
  simp only [lholds_append, lholds_map]
  have c₁ : ∀ e : δ₁ ⊕ δ₂ → ℕ, Sum.elim w e ∘ s₁ = Sum.elim w (e ∘ Sum.inl) := fun e => by
    funext i; rcases i with i | i <;> rfl
  have c₂ : ∀ e : δ₁ ⊕ δ₂ → ℕ, Sum.elim w e ∘ s₂ = Sum.elim w (e ∘ Sum.inr) := fun e => by
    funext i; rcases i with i | i <;> rfl
  simp only [c₁, c₂]
  constructor
  · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    exact ⟨Sum.elim e₁ e₂, by simpa using he₁, by simpa using he₂⟩
  · rintro ⟨e, he₁, he₂⟩
    exact ⟨⟨_, he₁⟩, ⟨_, he₂⟩⟩

/-- Renaming the free variables. -/
theorem ldef_rename {γ κ : Type} {S : Set (κ → ℕ)} (hS : LDef R S) (f : κ → γ) :
    LDef R {w : γ → ℕ | w ∘ f ∈ S} := by
  obtain ⟨δ, F, hF⟩ := hS
  let s : κ ⊕ δ → γ ⊕ δ := Sum.elim (Sum.inl ∘ f) Sum.inr
  refine ⟨δ, F.map (LAtom.map s), fun w => ?_⟩
  rw [Set.mem_ofPred_eq, hF]
  simp only [lholds_map]
  have c : ∀ e : δ → ℕ, Sum.elim w e ∘ s = Sum.elim (w ∘ f) e := fun e => by
    funext i; rcases i with i | i <;> rfl
  simp only [c]

/-- Existential quantification over finitely many variables. -/
theorem ldef_exists {γ : Type} {k : ℕ} {P : (Fin k → ℕ) → (γ → ℕ) → Prop}
    (h : LDef R {v : γ ⊕ Fin k → ℕ | P (v ∘ Sum.inr) (v ∘ Sum.inl)}) :
    LDef R {w : γ → ℕ | ∃ x, P x w} := by
  obtain ⟨δ, F, hF⟩ := h
  let s : (γ ⊕ Fin k) ⊕ δ → γ ⊕ (Fin k ⊕ δ) :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  refine ⟨Fin k ⊕ δ, F.map (LAtom.map s), fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, lholds_map]
  have c : ∀ e : Fin k ⊕ δ → ℕ,
      Sum.elim w e ∘ s = Sum.elim (Sum.elim w (e ∘ Sum.inl)) (e ∘ Sum.inr) := fun e => by
    funext i; rcases i with (i | i) | i <;> rfl
  simp only [c]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨e, he⟩ := (hF (Sum.elim w x)).1 (by simpa using hx)
    exact ⟨Sum.elim x e, by simpa using he⟩
  · rintro ⟨e, he⟩
    refine ⟨e ∘ Sum.inl, ?_⟩
    have := (hF (Sum.elim w (e ∘ Sum.inl))).2 ⟨e ∘ Sum.inr, he⟩
    simpa using this

theorem ldef_and {γ : Type} {A B : (γ → ℕ) → Prop} (hA : LDef R {w | A w}) (hB : LDef R {w | B w}) :
    LDef R {w | A w ∧ B w} :=
  ldef_inter hA hB

/-! ### Definable functions -/

/-- The graph of `F` is definable. -/
def LFn (R : Rels m) {γ : Type} (F : (γ → ℕ) → ℕ) : Prop :=
  LDef R {v : Option γ → ℕ | v none = F (v ∘ some)}

theorem LFn.congr {γ : Type} {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (h : ∀ w, F w = G w) :
    LFn R G :=
  LDef.ext hF (fun v => by simp [h])

theorem lfn_proj {γ : Type} (i : γ) : LFn R fun w : γ → ℕ => w i :=
  ldef_eqv none (some i)

theorem lfn_const {γ : Type} (n : ℕ) : LFn R fun _ : γ → ℕ => n :=
  LDef.ext (ldef_atom (LAtom.const none n)) (fun _ => Iff.rfl)

theorem lfn_comp {γ κ : Type} {F : (γ → ℕ) → ℕ} (hF : LFn R F) (f : γ → κ) :
    LFn R fun v : κ → ℕ => F (v ∘ f) := by
  refine LDef.ext (ldef_rename hF (Option.map f)) (fun v => ?_)
  simp only [Set.mem_ofPred_eq, Function.comp_def, Option.map_none, Option.map_some]

/-- A definable function, evaluated into one of finitely many new variables. -/
theorem lfn_at {γ : Type} {k : ℕ} {F : (γ → ℕ) → ℕ} (hF : LFn R F) (i : Fin k) :
    LDef R {v : γ ⊕ Fin k → ℕ | v (Sum.inr i) = F (v ∘ Sum.inl)} :=
  LDef.ext (ldef_rename hF (fun o => Option.elim' (Sum.inr i) Sum.inl o)) (fun v => by
    simp only [Set.mem_ofPred_eq, Function.comp_def, Option.elim'])

theorem lfn_bin {γ : Type} (op : ℕ → ℕ → ℕ) (hop : LDef R {v : Fin 3 → ℕ | v 2 = op (v 0) (v 1)})
    {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (hG : LFn R G) : LFn R fun w => op (F w) (G w) := by
  have D := ldef_and (ldef_and (lfn_at (lfn_comp hF some) 0) (lfn_at (lfn_comp hG some) 1))
    (ldef_rename hop (![Sum.inr 0, Sum.inr 1, Sum.inl none] : Fin 3 → Option γ ⊕ Fin 2))
  refine LDef.ext (ldef_exists (k := 2) (P := fun x v => v none = op (x 0) (x 1) ∧
      x 0 = F (v ∘ some) ∧ x 1 = G (v ∘ some)) (LDef.ext D (fun v => ?_))) (fun v => ?_)
  · simp only [Set.mem_ofPred_eq, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, h, h0, h1⟩; rw [h, h0, h1]
    · intro h; exact ⟨![F (v ∘ some), G (v ∘ some)], h, rfl, rfl⟩

theorem lfn_add {γ : Type} {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (hG : LFn R G) :
    LFn R fun w => F w + G w :=
  lfn_bin (· + ·) (LDef.ext (ldef_atom (LAtom.add 0 1 2)) (fun v => by
    simp only [Set.mem_ofPred_eq, LAtom.Holds]; exact eq_comm)) hF hG

theorem lfn_smul {γ : Type} (c : ℕ) {F : (γ → ℕ) → ℕ} (hF : LFn R F) :
    LFn R fun w => c * F w := by
  induction c with
  | zero => exact (lfn_const 0).congr (fun w => by simp)
  | succ c ih => exact (lfn_add ih hF).congr (fun w => by ring)

theorem ldef_eq_of_lfn {γ : Type} {A B : (γ → ℕ) → ℕ} (hA : LFn R A) (hB : LFn R B) :
    LDef R {w | A w = B w} := by
  have D := ldef_and (lfn_at (k := 1) hA 0) (lfn_at (k := 1) hB 0)
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => x 0 = A w ∧ x 0 = B w)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, h1, h2⟩; rw [← h1, h2]
  · intro h; exact ⟨fun _ => A w, rfl, h⟩

/-- A definable unary predicate applied to a definable function. -/
theorem ldef_pred {γ : Type} {Q : ℕ → Prop} (hQ : LDef R {v : Fin 1 → ℕ | Q (v 0)})
    {F : (γ → ℕ) → ℕ} (hF : LFn R F) : LDef R {w | Q (F w)} := by
  have D := ldef_and (lfn_at (k := 1) hF 0)
    (ldef_rename hQ (fun _ : Fin 1 => (Sum.inr 0 : γ ⊕ Fin 1)))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => x 0 = F w ∧ Q (x 0))
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, h1, h2⟩; rwa [← h1]
  · intro h; exact ⟨fun _ => F w, rfl, h⟩

theorem ldef_le {γ : Type} {A B : (γ → ℕ) → ℕ} (hA : LFn R A) (hB : LFn R B) :
    LDef R {w | A w ≤ B w} := by
  have D := ldef_eq_of_lfn (lfn_comp hB Sum.inl)
    (lfn_add (lfn_comp hA Sum.inl) (lfn_proj (Sum.inr (0 : Fin 1))))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => B w = A w + x 0)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, h⟩; omega
  · intro h; exact ⟨fun _ => B w - A w, by simp; omega⟩

/-! ### Polynomials, given a definition of multiplication -/

theorem poly_split {γ : Type} (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    ∃ A B : (γ → ℕ) → ℕ, LFn R A ∧ LFn R B ∧ ∀ w, P w = (A w : ℤ) - B w := by
  have hmul : ∀ {F G : (γ → ℕ) → ℕ}, LFn R F → LFn R G → LFn R fun w => F w * G w :=
    fun hF hG => lfn_bin (· * ·) hMul hF hG
  induction P using Poly.induction with
  | H1 i => exact ⟨fun w => w i, fun _ => 0, lfn_proj i, lfn_const 0, fun w => by simp⟩
  | H2 n => exact ⟨fun _ => n.toNat, fun _ => (-n).toNat, lfn_const _, lfn_const _,
      fun w => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w + B₂ w, fun w => B₁ w + A₂ w, lfn_add a₁ b₂, lfn_add b₁ a₂,
      fun w => ?_⟩
    simp only [Poly.sub_apply, e₁, e₂]; push_cast; ring
  | H4 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w * A₂ w + B₁ w * B₂ w, fun w => A₁ w * B₂ w + B₁ w * A₂ w,
      lfn_add (hmul a₁ a₂) (hmul b₁ b₂), lfn_add (hmul a₁ b₂) (hmul b₁ a₂), fun w => ?_⟩
    simp only [Poly.mul_apply, e₁, e₂]; push_cast; ring

theorem poly_ldef {γ : Type} (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    LDef R {w | P w = 0} := by
  obtain ⟨A, B, hA, hB, e⟩ := poly_split hMul P
  refine LDef.ext (ldef_eq_of_lfn hA hB) (fun w => ?_)
  simp only [Set.mem_ofPred_eq, e, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

end Def

/-! ## Diophantine and computably enumerable sets -/

section Param

variable {R : Rels m}

/-- A Diophantine set is defined by one fixed system, with variable `0` as the parameter. -/
theorem exists_param_dioph (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) {β : Type}
    (P : Poly (Unit ⊕ β)) :
    ∃ F : List (LAtom m ℕ), ∀ n : ℕ,
      (∃ w : ℕ → ℕ, w 0 = n ∧ LHolds R w F) ↔ ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := by
  obtain ⟨δ, F, hF⟩ := poly_ldef hMul P
  let _ : DecidableEq ((Unit ⊕ β) ⊕ δ) := Classical.decEq _
  let x₀ : (Unit ⊕ β) ⊕ δ := Sum.inl (Sum.inl ())
  let L : List ((Unit ⊕ β) ⊕ δ) := x₀ :: F.flatMap LAtom.vars
  let e : (Unit ⊕ β) ⊕ δ → ℕ := fun x => L.idxOf x
  have he0 : e x₀ = 0 := List.idxOf_cons_self
  refine ⟨F.map (LAtom.map e), fun n => ?_⟩
  simp only [lholds_map]
  constructor
  · rintro ⟨w, hw, hh⟩
    have hmem := (hF ((w ∘ e) ∘ Sum.inl)).2 ⟨(w ∘ e) ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨fun b => w (e (Sum.inl (Sum.inr b))), ?_⟩
    have eq : Sum.elim (fun _ => n) (fun b => w (e (Sum.inl (Sum.inr b)))) = (w ∘ e) ∘ Sum.inl := by
      funext i; rcases i with ⟨⟩ | b
      · simp only [Sum.elim_inl, Function.comp_apply]; rw [← hw, ← he0]
      · rfl
    rw [eq]; exact hmem
  · rintro ⟨t, ht⟩
    obtain ⟨c, hc⟩ := (hF (Sum.elim (fun _ => n) t)).1 ht
    set u : (Unit ⊕ β) ⊕ δ → ℕ := Sum.elim (Sum.elim (fun _ => n) t) c with hu
    let w : ℕ → ℕ := fun j => (L[j]?).elim 0 u
    have hwe : ∀ x ∈ L, w (e x) = u x := fun x hx => by
      simp only [w, e, List.getElem?_idxOf hx, Option.elim_some]
    refine ⟨w, ?_, fun a ha => ?_⟩
    · rw [← he0, hwe x₀ (List.mem_cons_self ..)]; rfl
    · exact (LAtom.holds_congr R a (fun x hx => hwe x
        (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, hx⟩)))).2 (hc a ha)

/-- **Every computably enumerable set is defined by one fixed system with a parameter**, in any
flat language that defines multiplication. -/
theorem exists_param_re (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) {p : ℕ → Prop}
    (hp : REPred p) :
    ∃ F : List (LAtom m ℕ), ∀ n : ℕ, p n ↔ ∃ w : ℕ → ℕ, w 0 = n ∧ LHolds R w F := by
  obtain ⟨β, P, hP⟩ := DPRM.re_dioph hp
  obtain ⟨F, hF⟩ := exists_param_dioph hMul P
  refine ⟨F, fun n => ?_⟩
  have hPn : p n ↔ ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := hP (fun _ => n)
  exact hPn.trans (hF n).symm

/-- One fixed system, with variables numbered by `ℕ`, whose solvability with variable `0` set to
`n` is not computable in `n`. -/
theorem exists_param_undecidable (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ∃ F : List (LAtom m ℕ), ¬ ComputablePred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ LHolds R w F := by
  obtain ⟨β, P, hP⟩ := DPRM.hilbert_tenth
  obtain ⟨F, hF⟩ := exists_param_dioph hMul P
  exact ⟨F, fun hc => hP (ComputablePred.of_eq hc hF)⟩

end Param

/-! ## Systems as data -/

section Data

variable {R : Rels m}

/-- Atomic formulas over `ℕ`-numbered variables, as data. -/
def LAtom.equiv : LAtom m ℕ ≃ (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (Fin m × ℕ × ℕ)) where
  toFun
    | .add x y z => Sum.inl (x, y, z)
    | .const x c => Sum.inr (Sum.inl (x, c))
    | .rel r x y => Sum.inr (Sum.inr (r, x, y))
  invFun
    | Sum.inl (x, y, z) => .add x y z
    | Sum.inr (Sum.inl (x, c)) => .const x c
    | Sum.inr (Sum.inr (r, x, y)) => .rel r x y
  left_inv a := by cases a <;> rfl
  right_inv s := by rcases s with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨r, x, y⟩ <;> rfl

instance : Primcodable (LAtom m ℕ) := Primcodable.ofEquiv _ LAtom.equiv

/-- A finite system of atomic formulas has a solution in `ℕ`. -/
def LSolvable (R : Rels m) (S : List (LAtom m ℕ)) : Prop := ∃ w : ℕ → ℕ, LHolds R w S

theorem computable_const_cons (F : List (LAtom m ℕ)) :
    Computable fun n : ℕ => (LAtom.const 0 n : LAtom m ℕ) :: F := by
  have h : Computable fun n : ℕ => (LAtom.const 0 n : LAtom m ℕ) :=
    ((Primrec.of_equiv_symm (e := (LAtom.equiv : LAtom m ℕ ≃ _))).comp
      (Primrec.sumInr.comp (Primrec.sumInl.comp ((Primrec.const 0).pair Primrec.id)))).to_comp
  exact Computable.list_cons.comp h (Computable.const F)

/-- **If a flat language defines multiplication, solvability of its systems is undecidable.** -/
theorem undecidable_of_mulDef (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ¬ ComputablePred (LSolvable R) := by
  obtain ⟨F, hF⟩ := exists_param_undecidable hMul
  refine TauDepthOne.not_computablePred_of_reduce (fun n => LAtom.const 0 n :: F)
    (computable_const_cons F) (fun n => ?_) hF
  simp only [LSolvable, LHolds, List.forall_mem_cons, LAtom.Holds]

/-- Definition by cases on an atomic formula with `ℕ`-numbered variables. -/
def LAtom.lift {m : ℕ} {β : Type} (fa : ℕ × ℕ × ℕ → β) (fc : ℕ × ℕ → β) (fr : Fin m × ℕ × ℕ → β)
    (a : LAtom m ℕ) : β :=
  Sum.elim fa (Sum.elim fc fr) (LAtom.equiv a)

theorem LAtom.primrec_lift {m : ℕ} {β : Type} [Primcodable β] {fa : ℕ × ℕ × ℕ → β}
    {fc : ℕ × ℕ → β} {fr : Fin m × ℕ × ℕ → β} (ha : Primrec fa) (hc : Primrec fc)
    (hr : Primrec fr) : Primrec (LAtom.lift fa fc fr) := by
  have hS : Primrec fun s : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (Fin m × ℕ × ℕ)) =>
      Sum.elim fa (Sum.elim fc fr) s :=
    (Primrec.sumCasesOn Primrec.id (ha.comp Primrec.snd).to₂
      (Primrec.sumCasesOn Primrec.snd (hc.comp Primrec.snd).to₂
        (hr.comp Primrec.snd).to₂).to₂).of_eq
      (fun s => by rcases s with s | s | s <;> rfl)
  exact hS.comp (Primrec.of_equiv (e := (LAtom.equiv : LAtom m ℕ ≃ _)))

end Data

end TauDepthOne
