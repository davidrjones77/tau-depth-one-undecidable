# One equation in addition and the number-of-divisors function is undecidable

David R. Jones · December 2026

**Paper:** [paper/tau-depth-one.pdf](paper/tau-depth-one.pdf) (LaTeX source [paper/tau-depth-one.tex](paper/tau-depth-one.tex)).

## Main result

Let τ(n) be the number of divisors of n (with τ(0) = 0). Consider single equations

  a₁τ(L₁) + ⋯ + aₖτ(Lₖ) + L₀ = b₁τ(M₁) + ⋯ + bₘτ(Mₘ) + M₀

in which every Lᵢ, Mⱼ is an affine form in the unknowns (a linear form plus a constant) with non-negative integer
coefficients. This means τ is
applied only to τ-free terms (nesting depth one). The unknowns range over the natural numbers.

**Theorem.**

* **Undecidability.** No algorithm decides, for every such equation, whether it has a solution
  (`TauDepthOne.single_depth_one_tau_undecidable`).
* **Computably enumerable sets.** For every computably enumerable set S ⊆ ℕ there is one such equation e with
  n ∈ S exactly when e has a solution in which the first unknown equals n
  (`TauDepthOne.single_depth_one_tau_re`).
  * Conversely, every equation in + and τ, of any depth, defines a computably enumerable set
    (`TauDepthOne.tau_solvable_re`).
  * So the sets defined by these equations are exactly the computably enumerable sets
    (`TauDepthOne.depth_one_tau_iff_re`).
* **One fixed equation.** There is one such equation whose solvability, with the first unknown set to n, is not a
  computable function of n (`TauDepthOne.single_depth_one_tau_param_undecidable`).

These are proved in Lean 4 with Mathlib with no hypotheses, no `sorry` and only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**The same for σ + φ, assuming Green–Tao.** All of the above holds with τ replaced by ψ(n) = σ(n) + φ(n), where σ is
the sum of divisors and φ is Euler's function: `TauDepthOne.single_sigma_totient_undecidable_of_greenTao`,
`TauDepthOne.single_sigma_totient_re_of_greenTao`,
`TauDepthOne.single_sigma_totient_param_undecidable_of_greenTao`, and, with no hypothesis,
`TauDepthOne.sigma_totient_solvable_re`; hence `TauDepthOne.depth_one_sigma_totient_iff_re`. In Lean these take the
Green–Tao corollary on linear equations in primes (below) as an explicit hypothesis.

## The hypothesis for σ + φ

`TauDepthOne.GreenTaoCor` is Corollary 1.9 of B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010),
1753–1850, in the special case of cones cut out by finitely many strict linear inequalities. Finite complexity appears
in the form of their Lemma 1.6: the linear parts are pairwise linearly independent.

The corollary was proved in that paper assuming two conjectures, both since proved:
* the inverse conjecture GI(s): classical for s = 1, by B. Green and T. Tao, *An inverse theorem for the Gowers U³(G)
  norm*, Proc. Edinb. Math. Soc. 51 (2008), 73–153, for s = 2, and in general by B. Green, T. Tao and T. Ziegler,
  *An inverse theorem for the Gowers U^{s+1}[N]-norm*,
  Ann. of Math. 176 (2012), 1231–1372;
* the Möbius–nilsequences conjecture MN(s), by B. Green and T. Tao, *The Möbius function is strongly orthogonal to
  nilsequences*, Ann. of Math. 175 (2012), 541–566.

`GreenTaoCor` is not proved in Lean here. It has been checked against the published statement; the prime pattern the
proof for σ + φ needs has 106 linear forms in 7 variables. Everything after the hypothesis is in Lean, including the
derivation of that pattern (`TauDepthOne.pattern_of_greenTao`). The theorems for τ do not use it.

## How the proof works

For τ:
* For n ≥ 1, τ(n) is odd exactly when n is a square. Since τ(0) = 0, the equation τ(n) + 2z = 2D + 1 has a solution
  in z exactly when n is a positive square with at most 2D + 1 divisors (`TauDepthOne.test_iff`).
* Fix a set C of B + 1 primes. If r ≥ 1, τ(r) ≤ B and Y + c² ± 2cr are such squares for every c ∈ C, then Y = r².
  Each c selects a divisor of r. Two select the same divisor, which must be 1 (`TauDepthOne.graph_sound`). The second
  difference of r², (r + 6x)², (r + 12x)² is 72x², which defines squaring (`TauDepthOne.square_iff`).
* An elementary sieve with two cutoffs supplies, for every x, an r for which these conditions can be met, with B and D
  independent of x (`TauDepthOne.Sieve.supply`). It needs only Chebyshev's bound, Bonferroni's inequalities and the
  Chinese remainder theorem.
* The tests are bounded below, so a finite list of them merges into one equation of depth one
  (`TauDepthOne.combine_correct`). Multiplication follows, and undecidability then comes from the DPRM theorem
  (Hilbert's tenth problem).

For ψ = σ + φ the construction is different. The levels ψ(n) = 2n + 1 and ψ(n) = 2n + 2 single out the squares of
primes and the products of two distinct primes, an elementary *tie lemma* (`TauDepthOne.tie_sound`) turns them into a
sound squaring formula, and the prime pattern from Green–Tao supplies solutions. Here ψ(n) ≥ 2n, with
ψ(n) = 2n + 1 exactly for squares of primes and ψ(n) = 2n + 2 exactly for products of two distinct primes (`TauDepthOne.psi_eq_one_iff`,
`TauDepthOne.semi_of_psi`, `TauDepthOne.psi_mul_primes`). For n ≥ 1, ψ(4n) ≥ 2ψ(2n) + 1, with equality exactly when
n is a power of two (`TauDepthOne.psi_test_iff`).

## Building

Lean 4.34.1 with Mathlib (revision pinned in `lake-manifest.json`):

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

`CheckAxioms.lean` prints the axioms of the ten main theorems; each is `[propext, Classical.choice, Quot.sound]`.
The build has no warnings.

### Independent check

[Nanoda](https://github.com/ammkrn/nanoda_lib), a type checker written separately from Lean, rechecks the ten main
theorems and everything they depend on, Mathlib included. Lean's exporter writes the declarations out and Nanoda checks
them from scratch. `CheckNanoda.json` permits only the three axioms above and prints the statements of `GreenTaoCor`
and the ten theorems.

The Lean 4.34.1 toolchain ships neither tool. Build the exporter
[lean4export](https://github.com/leanprover/lean4export) at tag `v4.34.0` with Lean 4.34.1 (set its
`lean-toolchain` to `leanprover/lean4:v4.34.1`, then `lake build`). Nanoda's binary `nanoda_bin` ships with the Lean
4.35.0 toolchain (`elan toolchain install leanprover/lean4:v4.35.0`) and reads the exporter's format 3.1.0. After
building this repository, run in Bash:

```bash
set -o pipefail
lake env /path/to/lean4export/.lake/build/bin/lean4export TauDepthOne -- \
    $(awk '/^#print axioms /{print $3}' CheckAxioms.lean) |
  ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/nanoda_bin CheckNanoda.json
```

On 29 December 2026 Nanoda checked all **22,447 declarations** of this export with no errors.

## Files

| File | Contents |
|---|---|
| `TauDepthOne/DPRM/BoundedQuantifier.lean` | DPRM theorem, part 1: Davis's bounded universal quantifier theorem |
| `TauDepthOne/DPRM/HilbertTenth.lean` | DPRM theorem, part 2: computably enumerable sets are Diophantine; Hilbert's tenth problem |
| `TauDepthOne/Basic.lean` | Terms in `+` and one unary function, equations, depth, and their coding as data |
| `TauDepthOne/FlatLanguages.lean` | Systems of atomic formulas; from a definition of multiplication to undecidability |
| `TauDepthOne/Tie.lean` | The tie lemma and the squaring formula from prime squares and semiprimes |
| `TauDepthOne/Merge.lean` | Merging bounded-below tests into one depth-one equation; the equality gadget |
| `TauDepthOne/GreenTao.lean` | `GreenTaoCor` and the derivation of the prime pattern |
| `TauDepthOne/SigmaPhi.lean` | The tests for `σ + φ` and the main theorems for `σ + φ` |
| `TauDepthOne/Converse.lean` | Every equation in `+` and a primitive recursive function (`τ`, `σ + φ`) defines a computably enumerable set |
| `TauDepthOne/Sieve/Band.lean` | The band sieve: Chinese remainder counting, Bonferroni truncation, the survivor bound |
| `TauDepthOne/Sieve/Bounds.lean` | Chebyshev's bound on a band, the model main term, truncation levels, error sizes |
| `TauDepthOne/Sieve/Arith.lean` | Divisor counts through the number of prime factors; residues of shifts; lifts modulo prime powers |
| `TauDepthOne/Sieve/Supply.lean` | The sieve at one scale and the supply lemma `TauDepthOne.Sieve.supply` |
| `TauDepthOne/Squares.lean` | Squares with few divisors, the soundness of `Y = r²`, the squaring formula |
| `TauDepthOne/SquareLanguage.lean` | The two levels of `τ` as a language; squaring defined in it |
| `TauDepthOne/DeficitMerge.lean` | Merging conditions with bounded deficits into one equation |
| `TauDepthOne/TauMain.lean` | One equation per system, and the main theorems for `τ` |
| `CheckAxioms.lean`, `CheckNanoda.json` | Lean axiom report and the configuration of the independent check |
| [`paper/tau-depth-one.pdf`](paper/tau-depth-one.pdf), [`paper/tau-depth-one.tex`](paper/tau-depth-one.tex) | The article and its LaTeX source |

The Lean code was extracted from a larger research development. Only the declarations that the ten main theorems
depend on are included.

## Relation to earlier work

> **No novelty is claimed.** Any claim that a result here is new would need independent checking.

* H. Pasten proved that multiplication over ℤ is positive-existentially definable from + and τ, with τ(n) = 0
  for n ≤ 0 (*Arithmetic problems around the ABC conjecture and connections with logic*, PhD thesis, Queen's
  University, 2014, Chapter 8, Corollary 197). The [companion paper](https://hexagonmath.org/pdf/2612.09752v1)
  gives an independent proof over ℕ.
* The results here concern a *single* equation of nesting depth one. A targeted search found no earlier treatment of
  single equations in + and τ, or in + and σ + φ; it was not exhaustive.
* For single equations in + and the sum-of-divisors function σ, see
  [plus-sigma-undecidable](https://github.com/davidrjones77/plus-sigma-undecidable). There the single-equation result
  uses nesting depth two and no hypothesis.

## What is not claimed

* A Lean proof without `GreenTaoCor` of the undecidability theorems for σ + φ or of
  `depth_one_sigma_totient_iff_re`. (`sigma_totient_solvable_re` needs no hypothesis, and the theorems for τ assume
  nothing.)
* Anything about equations in + and σ alone at nesting depth one, or about any particular equation.
* Novelty or priority (see above).

## License

The Lean code and the rest of this repository are licensed under the Apache License 2.0 ([LICENSE](LICENSE)), the
license used by Mathlib. The article in `paper/` is licensed under CC BY 4.0
([paper/LICENSE](paper/LICENSE)). Copyright 2026 David R. Jones.

## Provenance

The results, proofs and Lean formalization were developed with substantial assistance from AI systems, mainly Claude
(Anthropic); the elementary proof for τ, which avoids Green–Tao, was first proposed by Codex (OpenAI, GPT-6.3 Astra).
David R. Jones, who has a background in software engineering, directed and checked the work and is responsible for its
content.
