/-
Copyright (c) 2026 Attia Ahmed. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Low-degree bounds for planted Subset Sum: statements

Planted Subset Sum: weights `a = (a_1, …, a_n)` uniform, a hidden `x* ∈ {0,1}ⁿ` uniform and
independent of `a`, and the target `T = ⟨x*, a⟩ = Σ_j x*_j a_j`. A *coordinate-degree-`D`*
estimator is a real linear combination of functions of `(a, T)` each of which depends on at most
`D` of the `n + 1` coordinates `a_1, …, a_n, T`. (Every polynomial of total degree `≤ D` in the
`n + 1` numbers, or of degree `≤ D` in their binary digits, is one.) The statements bound how
well such estimators can correlate with the signs `σ_i(x*) = 2x*_i − 1`.

## `SubsetSumLowDegree.Modular`: the target is reduced mod `M` (`a_j, T ∈ ZMod M`, `M ≥ 1`)

* null `Q`: uniform on `(ZMod M)^{n+1}` (`nullExp`); planted `P` as above (`plantedExp`);
* `V n D = Σ_{j<D} C(n, j)`: the number of `x ∈ {0,1}ⁿ` with `|x| < D`;
* `theoremG`, `theoremG_eq`: `Σ_i E_P[σ_i f_i] ≤ √(n(M−1)·V n D)/2ⁿ · √(Σ_i E_Q f_i²)` for all
  `f_i` of coordinate degree `≤ D`, with equality at explicit `f_i`;
* `theoremG'_norm`, `theoremG'`: `E_P g² ≥ (1 − V n (2D)/2ⁿ) E_Q g²` for every `D`, and, when
  `V n (2D) < 2ⁿ`, the recovery bound in the planted norm `√(Σ_i E_P f_i²)` with the extra factor
  `(1 − V n (2D)/2ⁿ)^{−1/2}` (the null-norm coefficient alone can fail in the planted norm);
* `theoremH`: the greatest value of `E_P g / √(E_Q g²)` over nonzero `g` of coordinate degree
  `≤ D` is `√(1 + (M−1)·V n D/4ⁿ)`.

## `SubsetSumLowDegree.Integer`: the target is an integer (`a_j ∈ {0, …, M−1}`, `T ∈ ℕ`)

* null `Q′`: `a` uniform, independent of `T`, and `T` with its planted law (`nullExp`);
* `theoremI1_T`: for `M > 0` (`[NeZero M]`) and functions `f_i(T)` of the target alone,
  `Σ_i E_P[σ_i f_i(T)] ≤ √(Σ_i E_P f_i(T)²)`;
* `theoremI1_V1`: for `M > 0` (`[NeZero M]`) and `f_i = g_i(T) + c_i(a)` (this contains every function of coordinate
  degree `≤ 1`), `Σ_i E_P[σ_i f_i] ≤ √(Σ_i E_{Q′} f_i²)`.

Proofs: `SubsetSumLowDegree.Solution`.
-/

@[expose] public section

open Finset

namespace SubsetSumLowDegree.Modular

/-- The sample space `(ZMod M)^{n+1}` of points `(a_1, …, a_n, T)`. -/
abbrev Pt (n M : ℕ) := Fin (n + 1) → ZMod M

variable {n M : ℕ}

/-- `⟨x, a⟩ = Σ_j x_j a_j` in `ZMod M`. -/
def ip (x : Fin n → Bool) (a : Fin n → ZMod M) : ZMod M := ∑ j, if x j then a j else 0

/-- `1_x(z) = 1[T = ⟨x, a⟩]`. -/
def ind (x : Fin n → Bool) (z : Pt n M) : ℝ :=
  if z (Fin.last n) = ip x (fun j => z j.castSucc) then 1 else 0

/-- `M·1_x − 1`. -/
def phi (x : Fin n → Bool) (z : Pt n M) : ℝ := (M : ℝ) * ind x z - 1

/-- `g` depends only on the coordinates in `S`. -/
def DependsOnFin (g : Pt n M → ℝ) (S : Finset (Fin (n + 1))) : Prop :=
  ∀ z z' : Pt n M, (∀ k ∈ S, z k = z' k) → g z = g z'

variable [NeZero M]

/-- Number of ones of `x`, i.e. `|x|`. -/
def weight (x : Fin n → Bool) : ℕ := #{j | x j = true}

/-- Coordinate-degree-`≤ D` functions: span of functions depending on at most `D` coordinates. -/
def lowDeg (n M D : ℕ) : Submodule ℝ (Pt n M → ℝ) :=
  Submodule.span ℝ {g | ∃ S : Finset (Fin (n + 1)), #S ≤ D ∧ DependsOnFin g S}

/-- `σ_i(x) = 2x_i − 1`. -/
def sgn (x : Fin n → Bool) (i : Fin n) : ℝ := if x i then 1 else -1

/-- `E_Q h`, `Q` uniform on `(ZMod M)^{n+1}`. -/
noncomputable def nullExp (h : Pt n M → ℝ) : ℝ := ((M : ℝ) ^ (n + 1))⁻¹ * ∑ z, h z

/-- `E_P h` for `h(z, x*)`: `a` uniform, `x*` uniform on `{0,1}^n`, `T = ⟨x*, a⟩`. -/
noncomputable def plantedExp (h : Pt n M → (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n * (M : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, ∑ a : Fin n → ZMod M, h (Fin.snoc a (ip x a)) x

/-- `V n D = Σ_{j < D} C(n, j)`, the paper's `V(n,D)` (so `V n 0 = 0`). -/
def V (n D : ℕ) : ℕ := ∑ j ∈ range D, n.choose j

/-- The `x` with `|x| < D`. -/
def low (n D : ℕ) : Finset (Fin n → Bool) := univ.filter fun x => weight x < D

/-- `Σ_{|x| < D} w(x) (M·1_x − 1)`: the degree-`≤ D` projection of the weighted likelihood. -/
noncomputable def proj (w : (Fin n → Bool) → ℝ) (D : ℕ) (z : Pt n M) : ℝ :=
  ∑ x ∈ low n D, w x * phi x z

/-- **Theorem G**: recovery bound in the null norm, for every `D`. The constant
`V n D = Σ_{j<D} C(n,j)` is the paper's `V(n,D)`. -/
theorem theoremG (D : ℕ) (f : Fin n → Pt n M → ℝ) (hf : ∀ i, f i ∈ lowDeg n M D) :
    ∑ i, plantedExp (fun z x => sgn x i * f i z)
      ≤ √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n * √(∑ i, nullExp (fun z => f i z ^ 2)) := by
  sorry

/-- Equality in Theorem G at `f_i = proj σ_i D = 2^n·A_i` (the atom estimator; equality is
scale-invariant, so this is equality at `A_i`), which lies in
`V_{≤D}`. -/
theorem theoremG_eq (D : ℕ) :
    (∀ i : Fin n, proj (M := M) (fun x => sgn x i) D ∈ lowDeg n M D) ∧
    ∑ i : Fin n, plantedExp (fun z x => sgn x i * proj (M := M) (fun x => sgn x i) D z)
      = √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n *
          √(∑ i : Fin n, nullExp (fun z => proj (M := M) (fun x => sgn x i) D z ^ 2)) := by
  sorry

/-- **Theorem G′**, first part: planted versus null second moment on `V_{≤D}`,
`E_P g² ≥ (1 − V(n,2D)/2^n) E_Q g²`, with `V(n,2D) = V n (2D)`. -/
theorem theoremG'_norm (D : ℕ) (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) :
    (1 - (V n (2 * D) : ℝ) / 2 ^ n) * nullExp (fun z => g z ^ 2)
      ≤ plantedExp (fun z _ => g z ^ 2) := by
  sorry

/-- **Theorem G′**, second part: recovery bound in the planted norm when `V(n,2D) < 2^n`. -/
theorem theoremG' (D : ℕ) (hD : V n (2 * D) < 2 ^ n) (f : Fin n → Pt n M → ℝ)
    (hf : ∀ i, f i ∈ lowDeg n M D) :
    ∑ i, plantedExp (fun z x => sgn x i * f i z)
      ≤ √(n * ((M : ℝ) - 1) * V n D / (4 ^ n * (1 - (V n (2 * D) : ℝ) / 2 ^ n))) *
          √(∑ i, plantedExp (fun z _ => f i z ^ 2)) := by
  sorry

/-- **Theorem H**, upper bound: for every `g ∈ V_{≤D}`,
`E_P g ≤ √(1 + (M−1) V(n,D) / 4^n) · √(E_Q g²)`. -/
theorem theoremH_le (D : ℕ) (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) :
    plantedExp (fun z _ => g z)
      ≤ √(1 + ((M : ℝ) - 1) * V n D / 4 ^ n) * √(nullExp (fun z => g z ^ 2)) := by
  sorry

/-- **Theorem H**, exact value: over nonzero `g ∈ V_{≤D}` the greatest value of
`E_P g / √(E_Q g²)` is `√(1 + (M−1) V(n,D) / 4^n)`, attained at `likeLow`. -/
theorem theoremH (D : ℕ) :
    IsGreatest {r : ℝ | ∃ g ∈ lowDeg n M D, g ≠ 0 ∧
        r = plantedExp (fun z _ => g z) / √(nullExp (fun z => g z ^ 2))}
      (√(1 + ((M : ℝ) - 1) * V n D / 4 ^ n)) := by
  sorry

end SubsetSumLowDegree.Modular

namespace SubsetSumLowDegree.Integer

variable {n M : ℕ}

/-- `⟨x, a⟩ = Σ_j x_j a_j` as a natural number (no reduction mod `M`). -/
def ip (x : Fin n → Bool) (a : Fin n → Fin M) : ℕ := ∑ j, if x j then (a j : ℕ) else 0

/-- `σ_i(x) = 2x_i − 1`. -/
def sgn (x : Fin n → Bool) (i : Fin n) : ℝ := if x i then 1 else -1

/-- Planted expectation `E_P[h(a, x*)]`, `a` uniform on `(Fin M)^n`, `x*` uniform on `{0,1}^n`. -/
noncomputable def plantedExp (h : (Fin n → Fin M) → (Fin n → Bool) → ℝ) : ℝ :=
  ((M : ℝ) ^ n * 2 ^ n)⁻¹ * ∑ a, ∑ x, h a x

/-- `E_{Q′}[F(T, a)]`, `Q′` = (law of `T` under `P`) × (uniform `a`). -/
noncomputable def nullExp (F : ℕ → (Fin n → Fin M) → ℝ) : ℝ :=
  ((M : ℝ) ^ n)⁻¹ * plantedExp (n := n) (M := M) (fun a x => ∑ b, F (ip x a) b)

/-- **Theorem I1 (functions of `T` alone).** For every family `f_i` of functions of `T`,
`Σ_i E_P[σ_i f_i(T)] ≤ √(Σ_i E_{Q′}[f_i(T)²])` (`E_{Q′} = E_P` on functions of `T`). -/
theorem theoremI1_T [NeZero M] (f : Fin n → ℕ → ℝ) :
    ∑ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * f i (ip x a))
      ≤ Real.sqrt (∑ i, plantedExp (n := n) (M := M) (fun a x => f i (ip x a) ^ 2)) := by
  sorry

/-- **Theorem I1, `V_{≤1}` form** (estimators `g_i(T) + c_i(a)`). -/
theorem theoremI1_V1 [NeZero M] (g : Fin n → ℕ → ℝ) (c : Fin n → (Fin n → Fin M) → ℝ) :
    ∑ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * (g i (ip x a) + c i a))
      ≤ Real.sqrt (∑ i, nullExp (n := n) (M := M) (fun t b => (g i t + c i b) ^ 2)) := by
  sorry

end SubsetSumLowDegree.Integer
