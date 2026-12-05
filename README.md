# Low-degree bounds for planted Subset Sum, modulo M and over the integers

Lean 4 proofs of exact low-degree bounds for planted Subset Sum. Weights `a = (a_1, …, a_n)` are
uniform, a hidden `x* ∈ {0,1}ⁿ` is uniform and independent of `a`, and the target is
`T = ⟨x*, a⟩`. An estimator of *coordinate degree* `D` is a real linear combination of functions of
`(a, T)` that each depend on at most `D` of the `n + 1` coordinates. Every polynomial of total
degree `≤ D` in the numbers `a_1, …, a_n, T`, or of degree `≤ D` in their binary digits, is one.
The theorems bound how well such estimators correlate with the signs `σ_i = 2x*_i − 1`.

These are bounds against one class of estimators. They say nothing about other polynomial-time
algorithms. In particular they make no claim about P vs NP.

**Modulo `M`** (`a_j, T ∈ ZMod M`, any `M ≥ 1`; `V = Σ_{j<D} C(n, j)`; every `D` except where a
condition on `D` is stated):

- `SubsetSumLowDegree.Modular.theoremG`, `theoremG_eq`: for all `f_i` of coordinate degree `≤ D`,
  `Σ_i E_P[σ_i f_i] ≤ √(n(M−1)V)/2ⁿ · √(Σ_i E_Q f_i²)`, with `Q` uniform on `(ZMod M)^{n+1}`, and
  equality at the explicit estimator `f_i = Σ_{|x| < D} σ_i(x) (M·1[T = ⟨x, a⟩] − 1)`, each centred
  indicator weighted by the candidate's sign `σ_i(x) = 2x_i − 1` (`proj (sgn · i) D` in Lean).
- `theoremG'_norm`, `theoremG'`: `E_P g² ≥ (1 − Σ_{j<2D} C(n, j)/2ⁿ) E_Q g²` for `g` of
  coordinate degree `≤ D` (every `D`), and hence, when `V(n, 2D) = Σ_{j<2D} C(n, j) < 2ⁿ`, the
  recovery bound in the planted norm `√(Σ_i E_P f_i²)`.
- `theoremH_le`, `theoremH`: the greatest value of `E_P g / √(E_Q g²)` over nonzero `g` of
  coordinate degree `≤ D` is `√(1 + (M−1)V/4ⁿ)`.

**Over the integers** (`M ≥ 1`, `a_j ∈ {0, …, M−1}`, `T ∈ ℕ` not reduced; null `Q′` = uniform `a` times
the planted law of `T`):

- `SubsetSumLowDegree.Integer.theoremI1_T`: for functions `f_i(T)` of the target alone,
  `Σ_i E_P[σ_i f_i(T)] ≤ √(Σ_i E_P f_i(T)²)`.
- `theoremI1_V1`: for `f_i = g_i(T) + c_i(a)`, a class that contains coordinate degree 1,
  `Σ_i E_P[σ_i f_i] ≤ √(Σ_i E_{Q′} f_i²)`.

Files:

- `SubsetSumLowDegree/Challenge.lean`: the definitions and the eight statements (with `sorry`).
- `SubsetSumLowDegree/Solution.lean`: the proofs. Main lemmas: `sum_phi_mul_eq_zero` (a function
  that leaves out a coordinate of `supp(x) ∪ {T}` is orthogonal to `M·1_x − 1`),
  `sum_phi_mul_phi` (the `M·1_x − 1` are orthogonal with equal norms), `planted_weight` (planted
  expectations as null inner products), `sum_sgn_eq` (permutation symmetry in the integer model)
  and `var_le` (the variance step for `g_i(T) + c_i(a)`).
- `comparator.json`: the eight theorems checked by Comparator.
- `scripts/check.py`: local checker. Compiles Challenge and Solution, elaborates every Challenge
  statement against the Solution's theorem, checks `#print axioms`, and runs `lake comparator`
  on `leanexport` exports of both modules (on macOS without the Linux-only `bwrap` sandbox).

Companion manuscript: A. Ahmed, *Low-degree bounds for planted Subset Sum, modulo M and over the
integers* (in preparation, not yet public). It was written alongside this development and gives the
same argument in prose; this repository is the public presentation accompanying it.

Prior work. The low-degree projection method is standard (Schramm–Wein 2022), and the `D`-wise
uniformity behind the orthogonality step is folklore. We did not find these statements, or a
low-degree analysis of planted Subset Sum modulo `M` or over the integers, in the literature we
checked. The closest work: planted number partitioning (Kızıldağ, arXiv:2309.15115) and low-degree
hardness for number partitioning (Mallarapu–Sellke, arXiv:2505.20607) treat the partition problem,
not a planted target with uniform modular or integer weights; Yu–Zadik (arXiv:2603.22192) treat
Gaussian Subset Sum by stability arguments; Vafa–Vaikuntanathan (arXiv:2501.16517) give
lattice-based hardness; Agrawal–Saha–Schwartzbach–Vanukuri–Vasudevan (IACR ePrint 2023/488) study
planted k-SUM modulo `M` in the sparse regime through reductions and conditional hardness, not
low-degree bounds. The search was limited, so no strong novelty claim is made: the contribution is
the exact statements and their formalization.

Registered on Palomar as [`PALOMAR-2026-12-05-000090`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000090&version=1)
(version 1, commit `ff9e17d`, Comparator configuration `comparator.json`).

Lean `v4.35.0-rc4`, Mathlib `f0469b25`. Build with `lake exe cache get && lake build`.
Check with `python3 scripts/check.py .`.
`#print axioms` for all eight theorems gives `propext`, `Classical.choice`, `Quot.sound`.

Licence: Apache 2.0.
