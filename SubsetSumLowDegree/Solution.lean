/-
Copyright (c) 2026 Attia Ahmed. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Low-degree bounds for planted Subset Sum: proofs

Proofs of the statements of `SubsetSumLowDegree.Challenge`.

* `SubsetSumLowDegree.Modular` (planted Subset Sum mod `M`): Theorems G, G′, H. The three lemmas
  are `sum_phi_mul_eq_zero` (one free coordinate), `planted_weight` (planted expectation as a
  null inner product) and `sum_phi_mul_phi` (Gram matrix of the centred indicators).
* `SubsetSumLowDegree.Integer` (target not reduced): Theorem I1, for estimators that are functions
  of `T` alone and for estimators `g_i(T) + c_i(a)`.

No `sorry`, no `axiom`, no `native_decide`.
-/

@[expose] public section

/-!
# Low-degree bounds for planted Subset Sum mod `M` (Theorems G, G′, H)


## Setting
Points `z : Fin (n+1) → ZMod M`; coordinate `castSucc j` is `a_j`, coordinate `last n` is `T`.
`x : Fin n → Bool` is a point of `{0,1}^n`, `ip x a = ⟨x, a⟩`, `ind x z = 1[T = ⟨x, a⟩]`,
`phi x = M·1_x − 1`, `sgn x i = σ_i(x) = 2x_i − 1`.
* null `Q`: uniform on `(ZMod M)^{n+1}` (`nullExp`);
* planted `P`: `a` uniform, `x*` uniform on `{0,1}^n`, `T = ⟨x*, a⟩` (`plantedExp`);
* `lowDeg n M D` = `V_{≤D}`: real span of the functions depending on at most `D` of the `n+1`
  coordinates;
* `V n D = Σ_{j<D} C(n,j)` is the paper's `V(n,D)` (so `V n 0 = 0`).

## Main results (all for every `D : ℕ` and every `M ≥ 1`, as in the paper)
* `theoremG` : `Σ_i E_P[σ_i f_i] ≤ √(n(M−1)V(n,D)) / 2^n · √(Σ_i E_Q f_i²)` for `f_i ∈ V_{≤D}`;
* `theoremG_eq` : equality at `f_i = proj σ_i D = 2^n A_i ∈ V_{≤D}`;
* `theoremG'_norm` : `(1 − V(n,2D)/2^n) E_Q g² ≤ E_P g²` for `g ∈ V_{≤D}`;
* `theoremG'` : if `V(n,2D) < 2^n`, `Σ_i E_P[σ_i f_i] ≤ √(n(M−1)V(n,D)/(4^n(1−V(n,2D)/2^n)))
  · √(Σ_i E_P f_i²)`;
* `theoremH_le`, `theoremH` : the greatest value of `E_P g / √(E_Q g²)` over nonzero
  `g ∈ V_{≤D}` is `√(1 + (M−1)V(n,D)/4^n)`.

The three lemmas of §3 of the paper are `sum_phi_mul_eq_zero` (Lemma 1), `sum_phi_mul_phi`
(Lemma 2, unnormalised) and `planted_weight` (Lemma 3, any weight `w` on `{0,1}^n`).
Theorem G′ (first part): terms with `|x| < 2D` are dropped (they are `≥ 0`), and for `|x| ≥ 2D`
Lemma 1 gives `Σ_z 1_x g² = M⁻¹ Σ_z g²`.
-/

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

variable [NeZero M] in
/-- Split a sum over `(ZMod M)^{n+1}` into `a` and `T`. -/
lemma sum_snoc (F : Pt n M → ℝ) :
    ∑ z, F z = ∑ a : Fin n → ZMod M, ∑ t : ZMod M, F (Fin.snoc a t) := by
  rw [← (Fin.snocEquiv (fun _ => ZMod M)).sum_comp, Fintype.sum_prod_type_right]
  rfl

variable [NeZero M] in
lemma sum_ind_mul (x : Fin n → Bool) (h : Pt n M → ℝ) :
    ∑ z, ind x z * h z = ∑ a : Fin n → ZMod M, h (Fin.snoc a (ip x a)) := by
  rw [sum_snoc]
  refine sum_congr rfl fun a _ => ?_
  simp [ind, Fin.snoc_last, Fin.snoc_castSucc]

lemma ip_add (x : Fin n → Bool) (a b : Fin n → ZMod M) :
    ip x (a + b) = ip x a + ip x b := by
  simp only [ip, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma ip_single (x : Fin n → Bool) (j0 : Fin n) (u : ZMod M) :
    ip x (Pi.single j0 u) = if x j0 then u else 0 := by
  rw [ip, sum_eq_single j0]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Shift of the coordinate `c` by `u`. -/
def shift (z : Pt n M) (c : Fin (n + 1)) (u : ZMod M) : Pt n M := z + Pi.single c u

lemma shift_apply (z : Pt n M) (c k : Fin (n + 1)) (u : ZMod M) :
    shift z c u k = if k = c then z k + u else z k := by
  by_cases h : k = c
  · subst h; simp [shift]
  · simp [shift, h]

variable [NeZero M]

/-- Lemma 1 of the paper (one free coordinate). -/
lemma sum_phi_mul_eq_zero (x : Fin n → Bool) (g : Pt n M → ℝ) (S : Finset (Fin (n + 1)))
    (hg : DependsOnFin g S) (c : Fin (n + 1))
    (hc : c = Fin.last n ∨ ∃ j, x j = true ∧ c = j.castSucc) (hcS : c ∉ S) :
    ∑ z, phi x z * g z = 0 := by
  -- the defect ℓ z = T − ⟨x,a⟩ moves by ε u under the shift by `Pi.single c u`
  obtain ⟨ε, hε, hshift⟩ : ∃ ε : ZMod M, (ε = 1 ∨ ε = -1) ∧ ∀ (z : Pt n M) (u : ZMod M),
      (shift z c u) (Fin.last n) - ip x (fun j => (shift z c u) j.castSucc)
        = z (Fin.last n) - ip x (fun j => z j.castSucc) + ε * u := by
    rcases hc with rfl | ⟨j0, hj0, rfl⟩
    · refine ⟨1, Or.inl rfl, fun z u => ?_⟩
      have : (fun j : Fin n => (shift z (Fin.last n) u) j.castSucc)
          = fun j => z j.castSucc := by
        funext j; simp [shift_apply, Fin.castSucc_ne_last]
      rw [this]; simp [shift_apply]; ring
    · refine ⟨-1, Or.inr rfl, fun z u => ?_⟩
      have : (fun j : Fin n => (shift z j0.castSucc u) j.castSucc)
          = (fun j => z j.castSucc) + Pi.single j0 u := by
        funext j; simp only [shift_apply, Pi.add_apply, Pi.single_apply, Fin.castSucc_inj]
        split_ifs <;> simp
      rw [this, ip_add, ip_single]
      simp [hj0, shift_apply, (Fin.castSucc_ne_last j0).symm]
      ring
  have hgu : ∀ (z : Pt n M) (u : ZMod M), g (shift z c u) = g z := by
    intro z u
    apply hg
    intro k hk
    have : k ≠ c := fun h => hcS (h ▸ hk)
    simp [shift_apply, this]
  have hinner : ∀ z : Pt n M, ∑ u : ZMod M, phi x (shift z c u) = 0 := by
    intro z
    have hind : ∀ u, ind x (shift z c u)
        = if z (Fin.last n) - ip x (fun j => z j.castSucc) + ε * u = 0 then 1 else 0 := by
      intro u; simp only [ind, ← hshift z u, sub_eq_zero]
    simp only [phi, hind, sum_sub_distrib, ← mul_sum]
    set k := z (Fin.last n) - ip x (fun j => z j.castSucc)
    have : ∑ u : ZMod M, (if k + ε * u = 0 then (1 : ℝ) else 0) = 1 := by
      rcases hε with rfl | rfl
      · simp only [one_mul, add_eq_zero_iff_neg_eq]
        simp
      · simp only [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
        simp
    rw [this]; simp [ZMod.card]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have key : (M : ℝ) * ∑ z, phi x z * g z = 0 := by
    calc (M : ℝ) * ∑ z, phi x z * g z
        = ∑ u : ZMod M, ∑ z, phi x z * g z := by simp [ZMod.card]
      _ = ∑ u : ZMod M, ∑ z, phi x (shift z c u) * g z := by
          refine sum_congr rfl fun u _ => ?_
          exact (Fintype.sum_equiv (Equiv.addRight (Pi.single c u : Pt n M))
            (fun z => phi x (shift z c u) * g z) (fun w => phi x w * g w)
            (fun z => by rw [← hgu z u]; rfl)).symm
      _ = ∑ z, g z * ∑ u : ZMod M, phi x (shift z c u) := by
          rw [sum_comm]; simp [mul_sum, mul_comm]
      _ = 0 := by simp [hinner]
  simpa [hM] using key


/-- Number of ones of `x`, i.e. `|x|`. -/
def weight (x : Fin n → Bool) : ℕ := #{j | x j = true}

/-- `{T} ∪ supp x` as a set of coordinates. -/
def supp (x : Fin n → Bool) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) ((univ.filter fun j => x j = true).map Fin.castSuccEmb)

omit [NeZero M] in
lemma card_supp (x : Fin n → Bool) : #(supp x) = weight x + 1 := by
  rw [supp, card_insert_of_notMem, card_map, weight]
  simp [Fin.castSucc_ne_last]

/-- Coordinate-degree-`≤ D` functions: span of functions depending on at most `D` coordinates. -/
def lowDeg (n M D : ℕ) : Submodule ℝ (Pt n M → ℝ) :=
  Submodule.span ℝ {g | ∃ S : Finset (Fin (n + 1)), #S ≤ D ∧ DependsOnFin g S}

omit [NeZero M] in
lemma ind_dependsOn (x : Fin n → Bool) : DependsOnFin (ind (M := M) x) (supp x) := by
  intro z z' h
  have hT : z (Fin.last n) = z' (Fin.last n) := h _ (mem_insert_self _ _)
  have ha : ip x (fun j => z j.castSucc) = ip x (fun j => z' j.castSucc) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : x j = true
    · simp only [hj, ite_true]
      exact h _ (mem_insert_of_mem (by simp [hj]))
    · simp [hj]
  simp [ind, hT, ha]

omit [NeZero M] in
lemma phi_dependsOn (x : Fin n → Bool) : DependsOnFin (phi (M := M) x) (supp x) := by
  intro z z' h
  simp [phi, ind_dependsOn x z z' h]

/-- Lemma 1, extended to the span: `M·1_x − 1 ⊥ V_{≤D}` when `|x| ≥ D`. -/
lemma sum_phi_mul_eq_zero_of_mem (D : ℕ) (x : Fin n → Bool) (hx : D ≤ weight x)
    (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) : ∑ z, phi x z * g z = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, hgS⟩ := hg
    have hnot : ¬ supp x ⊆ S := fun hsub => by
      have := card_le_card hsub
      rw [card_supp] at this
      omega
    obtain ⟨c, hc, hcS⟩ := not_subset.1 hnot
    refine sum_phi_mul_eq_zero x g S hgS c ?_ hcS
    simp only [supp, mem_insert, mem_map, mem_filter, mem_univ, true_and,
      Fin.coe_castSuccEmb] at hc
    rcases hc with hc | ⟨j, hj, rfl⟩
    · exact Or.inl hc
    · exact Or.inr ⟨j, hj, rfl⟩
  | zero => simp
  | add g h _ _ hg hh => simp [mul_add, sum_add_distrib, hg, hh]
  | smul r g _ hg => simp [mul_left_comm, ← mul_sum, hg]

lemma sum_ind (x : Fin n → Bool) : ∑ z : Pt n M, ind x z = (M : ℝ) ^ n := by
  have := sum_ind_mul (M := M) x (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp [ZMod.card]

/-- Lemma 2 of the paper (unnormalised Gram matrix). -/
lemma sum_phi_mul_phi (x y : Fin n → Bool) :
    ∑ z : Pt n M, phi x z * phi y z = if x = y then (M : ℝ) ^ (n + 1) * (M - 1) else 0 := by
  split_ifs with hxy
  · subst hxy
    have hsq : ∀ z : Pt n M, phi x z * phi x z = ((M : ℝ) ^ 2 - 2 * M) * ind x z + 1 := by
      intro z; simp only [phi, ind]; split_ifs <;> ring
    simp only [hsq, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, Fintype.card_pi,
      ZMod.card, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra h; push Not at h; exact hxy (funext h)
    have hnot : ∀ (x y : Fin n → Bool) (j : Fin n), x j = true → y j = false →
        ∑ z : Pt n M, phi x z * phi y z = 0 := by
      intro x y j hx hy
      refine sum_phi_mul_eq_zero x (phi y) (supp y) (phi_dependsOn y) j.castSucc
        (Or.inr ⟨j, hx, rfl⟩) ?_
      simp [supp, hy, (Fin.castSucc_ne_last j)]
    cases hx : x j <;> cases hy : y j <;> simp_all
    · simp only [mul_comm (phi x _)]
      exact hnot y x j hy hx
    · exact hnot x y j hx hy

/-- Lemma 3 of the paper, for a general weight `w` on `{0,1}^n` (unnormalised). -/
lemma planted_weight (w : (Fin n → Bool) → ℝ) (h : Pt n M → ℝ) :
    (M : ℝ) * ∑ x, w x * ∑ a : Fin n → ZMod M, h (Fin.snoc a (ip x a))
      = ∑ x, w x * ∑ z, phi x z * h z + (∑ x, w x) * ∑ z, h z := by
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_ind_mul]
  simp only [phi, sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring


/-! ### Normalised expectations, counts, projections -/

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

omit [NeZero M] in
lemma sgn_sq (x : Fin n → Bool) (i : Fin n) : sgn x i ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

omit [NeZero M] in
lemma sum_sgn (i : Fin n) : ∑ x : Fin n → Bool, sgn x i = 0 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj] }
  have h := Fintype.sum_equiv e (fun x => sgn x i) (fun x => -sgn x i) (fun x => by
    simp only [e, Equiv.coe_fn_mk, sgn, Function.update_self]
    cases x i <;> norm_num)
  rw [sum_neg_distrib] at h
  linarith

omit [NeZero M] in
lemma card_low (D : ℕ) : (#(low n D) : ℕ) = V n D := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => univ.filter fun j => x j = true
      invFun := fun s j => decide (j ∈ s)
      left_inv := fun x => by funext j; simp
      right_inv := fun s => by ext j; simp }
  have h1 : (#(low n D) : ℕ) = ∑ s : Finset (Fin n), if #s < D then 1 else 0 := by
    rw [low, card_filter]
    exact Fintype.sum_equiv e _ _ (fun x => rfl)
  rw [h1, ← powerset_univ, sum_powerset_apply_card (fun m => if m < D then 1 else 0)]
  simp only [card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, V]
  symm
  rw [← sum_filter_of_ne (p := fun m => m < n + 1)]
  · congr 1; ext m; simp only [mem_filter, mem_range]; omega
  · intro m _ hm
    by_contra h
    exact hm (Nat.choose_eq_zero_of_lt (by omega))

lemma sum_phi (x : Fin n → Bool) : ∑ z : Pt n M, phi x z = 0 := by
  simp only [phi, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, card_univ, Fintype.card_pi,
    ZMod.card, prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- Only the low part of the weighted likelihood sees `V_{≤D}`. -/
lemma sum_weight_phi_mul (w : (Fin n → Bool) → ℝ) (D : ℕ) (g : Pt n M → ℝ)
    (hg : g ∈ lowDeg n M D) :
    ∑ x, w x * ∑ z, phi x z * g z = ∑ z, proj w D z * g z := by
  rw [← sum_filter_add_sum_filter_not univ (fun x => weight x < D)]
  rw [sum_eq_zero (s := univ.filter fun x => ¬ weight x < D) (fun x hx => by
    simp only [mem_filter, mem_univ, true_and, not_lt] at hx
    rw [sum_phi_mul_eq_zero_of_mem D x hx g hg, mul_zero]), add_zero]
  simp only [proj, low, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma sum_proj_sq (w : (Fin n → Bool) → ℝ) (D : ℕ) :
    ∑ z : Pt n M, proj w D z ^ 2
      = (M : ℝ) ^ (n + 1) * (M - 1) * ∑ x ∈ low n D, w x ^ 2 := by
  simp only [proj, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have : ∀ y, ∑ z : Pt n M, w x * phi x z * (w y * phi y z)
      = w x * w y * ∑ z : Pt n M, phi x z * phi y z := by
    intro y; rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  simp only [this, sum_phi_mul_phi, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp only [ite_eq_left_iff.mpr (fun h => absurd ‹x ∈ low n D› h)]
  ring

/-- Lemma 3 for `g ∈ V_{≤D}`, in projected form. -/
lemma planted_eq_proj (w : (Fin n → Bool) → ℝ) (D : ℕ) (g : Pt n M → ℝ)
    (hg : g ∈ lowDeg n M D) :
    ∑ x, w x * ∑ a : Fin n → ZMod M, g (Fin.snoc a (ip x a))
      = (M : ℝ)⁻¹ * (∑ z, proj w D z * g z + (∑ x, w x) * ∑ z, g z) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [← sum_weight_phi_mul w D g hg, ← planted_weight, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

omit [NeZero M] in
lemma proj_mem (w : (Fin n → Bool) → ℝ) (D : ℕ) : proj (M := M) w D ∈ lowDeg n M D := by
  have : proj (M := M) w D = ∑ x ∈ low n D, w x • phi x := by
    funext z; simp [proj, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨supp x, ?_, phi_dependsOn x⟩
  simp only [low, mem_filter, mem_univ, true_and] at hx
  rw [card_supp]; omega

omit [NeZero M] in
lemma one_mem (D : ℕ) : (fun _ => (1 : ℝ)) ∈ lowDeg n M D :=
  Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩

omit [NeZero M] in
lemma mul_mem_lowDeg {D D' : ℕ} {g h : Pt n M → ℝ} (hg : g ∈ lowDeg n M D)
    (hh : h ∈ lowDeg n M D') : g * h ∈ lowDeg n M (D + D') := by
  have := Submodule.mul_mem_mul hg hh
  rw [lowDeg, lowDeg, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ⟨S, hS, ha⟩, b, ⟨S', hS', hb⟩, rfl⟩
  refine ⟨S ∪ S', (card_union_le _ _).trans (by omega), fun z z' hzz => ?_⟩
  simp only [Pi.mul_apply]
  rw [ha z z' fun k hk => hzz k (mem_union_left _ hk),
    hb z z' fun k hk => hzz k (mem_union_right _ hk)]


/-! ### Main theorems -/

omit [NeZero M] in
lemma sqrt_algebra {N K Y : ℝ} (hN : 0 < N) (_hK : 0 ≤ K) :
    N⁻¹ * (√(N * K) * √Y) = √K * √(N⁻¹ * Y) := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have hNs : N = √N * √N := (Real.mul_self_sqrt hN.le).symm
  rw [Real.sqrt_mul hN.le, Real.sqrt_mul (inv_nonneg.2 hN.le), Real.sqrt_inv]
  have : N⁻¹ * √N = (√N)⁻¹ := by
    nth_rewrite 1 [hNs]; field_simp
  calc N⁻¹ * (√N * √K * √Y) = (N⁻¹ * √N) * √K * √Y := by ring
    _ = _ := by rw [this]; ring

/-- The planted correlation of each `f_i` against `σ_i`, in projected form. -/
lemma plantedExp_sgn (D : ℕ) (i : Fin n) (h : Pt n M → ℝ) (hh : h ∈ lowDeg n M D) :
    plantedExp (fun z x => sgn x i * h z)
      = ((2 : ℝ) ^ n * (M : ℝ) ^ (n + 1))⁻¹ * ∑ z, proj (fun x => sgn x i) D z * h z := by
  have := planted_eq_proj (fun x => sgn x i) D h hh
  rw [sum_sgn, zero_mul, add_zero] at this
  simp only [plantedExp, ← mul_sum, this, pow_succ]
  ring

/-- **Theorem G**: recovery bound in the null norm, for every `D`. The constant
`V n D = Σ_{j<D} C(n,j)` is the paper's `V(n,D)`. -/
theorem theoremG (D : ℕ) (f : Fin n → Pt n M → ℝ) (hf : ∀ i, f i ∈ lowDeg n M D) :
    ∑ i, plantedExp (fun z x => sgn x i * f i z)
      ≤ √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n * √(∑ i, nullExp (fun z => f i z ^ 2)) := by
  set N : ℝ := (M : ℝ) ^ (n + 1) with hN
  have hNpos : 0 < N := by have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
                           positivity
  have hM1 : (0 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
    linarith
  set P : Fin n → Pt n M → ℝ := fun i => proj (fun x => sgn x i) D
  have hLHS : ∑ i, plantedExp (fun z x => sgn x i * f i z)
      = (2 ^ n)⁻¹ * (N⁻¹ * ∑ p : Fin n × Pt n M, P p.1 p.2 * f p.1 p.2) := by
    rw [Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [plantedExp_sgn D i (f i) (hf i), mul_inv, mul_assoc]
  have hP : ∑ p : Fin n × Pt n M, P p.1 p.2 ^ 2 = N * (n * (M - 1) * V n D) := by
    rw [Fintype.sum_prod_type]
    simp only [P, sum_proj_sq, sgn_sq, sum_const, card_low, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_fin]
    ring
  have hf2 : ∑ i, nullExp (fun z => f i z ^ 2)
      = N⁻¹ * ∑ p : Fin n × Pt n M, f p.1 p.2 ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]; rfl
  rw [hLHS, hf2, div_eq_mul_inv, mul_comm _ ((2 : ℝ) ^ n)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc N⁻¹ * ∑ p : Fin n × Pt n M, P p.1 p.2 * f p.1 p.2
      ≤ N⁻¹ * (√(∑ p : Fin n × Pt n M, P p.1 p.2 ^ 2) * √(∑ p : Fin n × Pt n M, f p.1 p.2 ^ 2)) :=
        by gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [hP, sqrt_algebra hNpos (by positivity)]

/-- Equality in Theorem G at `f_i = proj σ_i D = 2^n·A_i` (the atom estimator; equality is
scale-invariant, so this is equality at `A_i`), which lies in
`V_{≤D}`. -/
theorem theoremG_eq (D : ℕ) :
    (∀ i : Fin n, proj (M := M) (fun x => sgn x i) D ∈ lowDeg n M D) ∧
    ∑ i : Fin n, plantedExp (fun z x => sgn x i * proj (M := M) (fun x => sgn x i) D z)
      = √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n *
          √(∑ i : Fin n, nullExp (fun z => proj (M := M) (fun x => sgn x i) D z ^ 2)) := by
  refine ⟨fun i => proj_mem _ D, ?_⟩
  set N : ℝ := (M : ℝ) ^ (n + 1) with hN
  have hNpos : 0 < N := by have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
                           positivity
  have hM1 : (0 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
    linarith
  have hK : (0 : ℝ) ≤ n * ((M : ℝ) - 1) * V n D := by positivity
  have hsq : ∀ i : Fin n, ∑ z : Pt n M, proj (fun x => sgn x i) D z ^ 2
      = N * ((M : ℝ) - 1) * V n D := by
    intro i; simp only [sum_proj_sq, sgn_sq, sum_const, card_low, nsmul_eq_mul, mul_one]; rfl
  simp only [plantedExp_sgn D _ _ (proj_mem _ D), ← sq, hsq, nullExp, ← hN, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : ℝ) * (N⁻¹ * (N * (M - 1) * V n D)) = n * (M - 1) * V n D by field_simp,
    div_mul_eq_mul_div, Real.mul_self_sqrt hK]
  field_simp

omit [NeZero M] in
/-- `V_{≤D}` is closed under squaring into `V_{≤2D}` (step 1 of Theorem G′). -/
lemma sq_mem_lowDeg {D : ℕ} {g : Pt n M → ℝ} (hg : g ∈ lowDeg n M D) :
    (fun z => g z ^ 2) ∈ lowDeg n M (2 * D) := by
  have := mul_mem_lowDeg hg hg
  rw [two_mul]
  convert this using 1
  funext z; simp [sq]

/-- **Theorem G′**, first part: planted versus null second moment on `V_{≤D}`,
`E_P g² ≥ (1 − V(n,2D)/2^n) E_Q g²`, with `V(n,2D) = V n (2D)`. -/
theorem theoremG'_norm (D : ℕ) (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) :
    (1 - (V n (2 * D) : ℝ) / 2 ^ n) * nullExp (fun z => g z ^ 2)
      ≤ plantedExp (fun z _ => g z ^ 2) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hg2 := sq_mem_lowDeg hg
  set G := ∑ z : Pt n M, g z ^ 2
  -- high `x` contribute exactly `G / M`, low `x` contribute `≥ 0`
  have hhigh : ∀ x, 2 * D ≤ weight x →
      ∑ a : Fin n → ZMod M, g (Fin.snoc a (ip x a)) ^ 2 = (M : ℝ)⁻¹ * G := by
    intro x hx
    have h0 := sum_phi_mul_eq_zero_of_mem (2 * D) x hx _ hg2
    rw [← sum_ind_mul x (fun z => g z ^ 2)]
    simp only [phi, sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at h0
    field_simp
    linarith
  have hlow : ∀ x, 0 ≤ ∑ a : Fin n → ZMod M, g (Fin.snoc a (ip x a)) ^ 2 :=
    fun x => sum_nonneg fun a _ => sq_nonneg _
  have hcard : ((#(univ.filter fun x : Fin n → Bool => ¬ weight x < 2 * D) : ℕ) : ℝ)
      = 2 ^ n - V n (2 * D) := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
      (fun x => weight x < 2 * D)
    rw [← low, card_low, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
  have hsum : (2 ^ n - V n (2 * D) : ℝ) * ((M : ℝ)⁻¹ * G)
      ≤ ∑ x : Fin n → Bool, ∑ a : Fin n → ZMod M, g (Fin.snoc a (ip x a)) ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => weight x < 2 * D)]
    rw [sum_congr rfl (s₁ := univ.filter fun x => ¬ weight x < 2 * D)
      (g := fun _ => (M : ℝ)⁻¹ * G) (fun x hx => by
      simp only [mem_filter, mem_univ, true_and, not_lt] at hx
      exact hhigh x hx), sum_const, nsmul_eq_mul, hcard]
    linarith [sum_nonneg fun x (_ : x ∈ univ.filter fun x => weight x < 2 * D) => hlow x]
  simp only [plantedExp, nullExp]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hMp : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [show (1 - (V n (2 * D) : ℝ) / 2 ^ n) * (((M : ℝ) ^ (n + 1))⁻¹ * G)
      = ((2 : ℝ) ^ n * (M : ℝ) ^ n)⁻¹ * ((2 ^ n - V n (2 * D) : ℝ) * ((M : ℝ)⁻¹ * G)) by
    field_simp; ring]
  gcongr

/-- **Theorem G′**, second part: recovery bound in the planted norm when `V(n,2D) < 2^n`. -/
theorem theoremG' (D : ℕ) (hD : V n (2 * D) < 2 ^ n) (f : Fin n → Pt n M → ℝ)
    (hf : ∀ i, f i ∈ lowDeg n M D) :
    ∑ i, plantedExp (fun z x => sgn x i * f i z)
      ≤ √(n * ((M : ℝ) - 1) * V n D / (4 ^ n * (1 - (V n (2 * D) : ℝ) / 2 ^ n))) *
          √(∑ i, plantedExp (fun z _ => f i z ^ 2)) := by
  set p : ℝ := 1 - (V n (2 * D) : ℝ) / 2 ^ n
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hp : 0 < p := by
    have : (V n (2 * D) : ℝ) < 2 ^ n := by exact_mod_cast hD
    simp only [p, sub_pos, div_lt_one h2]; exact this
  have hM1 : (0 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
    linarith
  have hQ : ∑ i, nullExp (fun z => f i z ^ 2) ≤ p⁻¹ * ∑ i, plantedExp (fun z _ => f i z ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [le_inv_mul_iff₀ hp]
    exact theoremG'_norm D (f i) (hf i)
  refine (theoremG D f hf).trans ?_
  have hK : (0 : ℝ) ≤ n * ((M : ℝ) - 1) * V n D := by positivity
  calc √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n * √(∑ i, nullExp (fun z => f i z ^ 2))
      ≤ √(n * ((M : ℝ) - 1) * V n D) / 2 ^ n *
          √(p⁻¹ * ∑ i, plantedExp (fun z _ => f i z ^ 2)) := by gcongr
    _ = _ := by
      have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4, Real.sqrt_mul (inv_nonneg.2 hp.le), Real.sqrt_div' _ (by positivity),
        Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ n)) p, Real.sqrt_sq h2.le, Real.sqrt_inv]
      field_simp


/-- The degree-`≤ D` projection of the likelihood ratio `L`: `1 + 2^{-n} Σ_{|x|<D} (M·1_x − 1)`. -/
noncomputable def likeLow (n M D : ℕ) (z : Pt n M) : ℝ :=
  1 + ((2 : ℝ) ^ n)⁻¹ * proj (fun _ => 1) D z

omit [NeZero M] in
lemma likeLow_mem (D : ℕ) : likeLow n M D ∈ lowDeg n M D := by
  have : likeLow n M D = (fun _ => (1 : ℝ)) + ((2 : ℝ) ^ n)⁻¹ • proj (M := M) (fun _ => 1) D := by
    funext z; simp [likeLow]
  rw [this]
  exact Submodule.add_mem _ (one_mem D) (Submodule.smul_mem _ _ (proj_mem _ D))

lemma plantedExp_eq_likeLow (D : ℕ) (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) :
    plantedExp (fun z _ => g z) = ((M : ℝ) ^ (n + 1))⁻¹ * ∑ z, likeLow n M D z * g z := by
  have := planted_eq_proj (fun _ => (1 : ℝ)) D g hg
  simp only [one_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  simp only [plantedExp, this, likeLow, add_mul, one_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  push_cast
  field_simp
  ring

lemma sum_likeLow_sq (D : ℕ) :
    ∑ z : Pt n M, likeLow n M D z ^ 2
      = (M : ℝ) ^ (n + 1) * (1 + ((M : ℝ) - 1) * V n D / 4 ^ n) := by
  have h0 : ∑ z : Pt n M, proj (fun _ => (1 : ℝ)) D z = 0 := by
    simp only [proj, one_mul]; rw [sum_comm]; simp [sum_phi]
  have h1 := sum_proj_sq (n := n) (M := M) (fun _ => (1 : ℝ)) D
  simp only [one_pow, sum_const, card_low, nsmul_eq_mul, mul_one] at h1
  have hexp : ∀ z : Pt n M, likeLow n M D z ^ 2 = 1 + 2 * ((2 : ℝ) ^ n)⁻¹ *
      proj (fun _ => 1) D z + ((4 : ℝ) ^ n)⁻¹ * proj (fun _ => 1) D z ^ 2 := by
    intro z
    have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [likeLow, h4]; ring
  simp only [hexp, sum_add_distrib, ← mul_sum, h0, h1, sum_const, card_univ, Fintype.card_pi,
    ZMod.card, prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- **Theorem H**, upper bound: for every `g ∈ V_{≤D}`,
`E_P g ≤ √(1 + (M−1) V(n,D) / 4^n) · √(E_Q g²)`. -/
theorem theoremH_le (D : ℕ) (g : Pt n M → ℝ) (hg : g ∈ lowDeg n M D) :
    plantedExp (fun z _ => g z)
      ≤ √(1 + ((M : ℝ) - 1) * V n D / 4 ^ n) * √(nullExp (fun z => g z ^ 2)) := by
  have hNpos : (0 : ℝ) < (M : ℝ) ^ (n + 1) := by
    have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    positivity
  have hM1 : (0 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
    linarith
  rw [plantedExp_eq_likeLow D g hg, nullExp]
  calc ((M : ℝ) ^ (n + 1))⁻¹ * ∑ z, likeLow n M D z * g z
      ≤ ((M : ℝ) ^ (n + 1))⁻¹ * (√(∑ z, likeLow n M D z ^ 2) * √(∑ z, g z ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [sum_likeLow_sq, sqrt_algebra hNpos (by positivity)]

/-- **Theorem H**, exact value: over nonzero `g ∈ V_{≤D}` the greatest value of
`E_P g / √(E_Q g²)` is `√(1 + (M−1) V(n,D) / 4^n)`, attained at `likeLow`. -/
theorem theoremH (D : ℕ) :
    IsGreatest {r : ℝ | ∃ g ∈ lowDeg n M D, g ≠ 0 ∧
        r = plantedExp (fun z _ => g z) / √(nullExp (fun z => g z ^ 2))}
      (√(1 + ((M : ℝ) - 1) * V n D / 4 ^ n)) := by
  set K : ℝ := 1 + ((M : ℝ) - 1) * V n D / 4 ^ n with hKdef
  have hNpos : (0 : ℝ) < (M : ℝ) ^ (n + 1) := by
    have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    positivity
  have hM1 : (0 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
    linarith
  have hK : 1 ≤ K := by simp only [hKdef]; have : (0:ℝ) ≤ (M - 1) * V n D / 4 ^ n := by positivity
                        linarith
  have hKpos : 0 < K := by linarith
  have hnull : nullExp (fun z => likeLow n M D z ^ 2) = K := by
    rw [nullExp, sum_likeLow_sq, hKdef]; field_simp
  constructor
  · refine ⟨likeLow n M D, likeLow_mem D, ?_, ?_⟩
    · intro h
      have := sum_likeLow_sq (M := M) (n := n) D
      simp only [h, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero] at this
      nlinarith
    · rw [hnull, plantedExp_eq_likeLow D _ (likeLow_mem D)]
      simp only [← sq]
      rw [sum_likeLow_sq]
      field_simp
      rw [Real.sq_sqrt hKpos.le, hKdef]
      field_simp
  · rintro r ⟨g, hg, hg0, rfl⟩
    have hpos : 0 < nullExp (fun z => g z ^ 2) := by
      obtain ⟨z0, hz0⟩ : ∃ z, g z ≠ 0 := by
        by_contra h; push Not at h; exact hg0 (funext h)
      rw [nullExp]
      refine mul_pos (inv_pos.2 hNpos) ?_
      exact sum_pos' (fun z _ => sq_nonneg _) ⟨z0, mem_univ _, by positivity⟩
    rw [div_le_iff₀ (Real.sqrt_pos.2 hpos)]
    exact theoremH_le D g hg

/-! ### Non-vacuity checks -/

/-- The hypotheses of Theorem G are satisfiable by the extremal `A_i` (here `n = 2`, `M = 3`,
`D = 2`). -/
example : ∑ i : Fin 2, plantedExp (M := 3) (fun z x => sgn x i * proj (fun x => sgn x i) 2 z)
    ≤ √(2 * ((3 : ℕ) - 1 : ℝ) * V 2 2) / 2 ^ 2 *
      √(∑ i : Fin 2, nullExp (M := 3) (fun z => proj (fun x => sgn x i) 2 z ^ 2)) := by
  have := theoremG (n := 2) (M := 3) 2 (fun i => proj (fun x => sgn x i) 2)
    (fun i => proj_mem _ 2)
  simpa using this

/-- The condition of Theorem G′ holds at `n = 4`, `D = 1`: `V(4,2) = 1 + 4 = 5 < 16`. -/
example : V 4 (2 * 1) < 2 ^ 4 := by decide

end SubsetSumLowDegree.Modular

/-!
# Integer planted Subset Sum: Theorem I1  (functions of `T`, and the `V_{≤1}` form)


## Setting
`a : Fin n → Fin M` uniform, `x : Fin n → Bool` uniform, `T = ⟨x, a⟩ ∈ ℕ` (not reduced mod `M`).
Planted expectations are normalised sums over `(a, x)`. For a function `f` of `T` alone,
`E_{Q′}[f(T)²] = E_P[f(T)²]`, since `Q′` and `P` have the same `T`-marginal `q`; so the
right-hand side below is `Σ_i E_{Q′} f_i²` written as a planted sum.

## Main result
* `theoremI1_T` : for `M > 0` (`[NeZero M]`) and all `f : Fin n → ℕ → ℝ`,
  `Σ_i E_P[σ_i f_i(T)] ≤ √(Σ_i E_{Q′} f_i(T)²)`.

* `theoremI1_V1` : for `M > 0` (`[NeZero M]`) and all `g : Fin n → ℕ → ℝ` and `c : Fin n → (Fin n → Fin M) → ℝ`,
  `Σ_i E_P[σ_i (g_i(T) + c_i(a))] ≤ √(Σ_i E_{Q′} (g_i(T) + c_i(a))²)`.
  Every `f_i ∈ V_{≤1}` has the form `g_i(T) + Σ_j h_{ij}(a_j)`, so this covers the paper's
  `V_{≤1}` (with `c_i` arbitrary in `a`); proof by centring `g_i`, `E_P[σ_i c_i(a)] = 0`,
  `theoremI1_T`, and the variance step `var_le`. The proof of
  `theoremI1_T` uses the permutation symmetry of `(a, x*)` and one Cauchy–Schwarz inequality on
  the joint space with `E[w²] = 1/n` (`w = (2|x|−n)/n`).
-/

namespace SubsetSumLowDegree.Integer

variable {n M : ℕ}

/-- `⟨x, a⟩ = Σ_j x_j a_j` as a natural number (no reduction mod `M`). -/
def ip (x : Fin n → Bool) (a : Fin n → Fin M) : ℕ := ∑ j, if x j then (a j : ℕ) else 0

/-- `σ_i(x) = 2x_i − 1`. -/
def sgn (x : Fin n → Bool) (i : Fin n) : ℝ := if x i then 1 else -1

/-- Planted expectation `E_P[h(a, x*)]`, `a` uniform on `(Fin M)^n`, `x*` uniform on `{0,1}^n`. -/
noncomputable def plantedExp (h : (Fin n → Fin M) → (Fin n → Bool) → ℝ) : ℝ :=
  ((M : ℝ) ^ n * 2 ^ n)⁻¹ * ∑ a, ∑ x, h a x

lemma sgn_sq (x : Fin n → Bool) (i : Fin n) : sgn x i ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma ip_comp (x : Fin n → Bool) (a : Fin n → Fin M) (e : Equiv.Perm (Fin n)) :
    ip (x ∘ e) (a ∘ e) = ip x a := by
  unfold ip
  exact Equiv.sum_comp e (fun j => if x j then (a j : ℕ) else 0)

/-- Permutation symmetry: `E_P[σ_i F(T)]` does not depend on `i`. -/
lemma sum_sgn_eq (i j : Fin n) (F : ℕ → ℝ) :
    ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, sgn x i * F (ip x a)
      = ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, sgn x j * F (ip x a) := by
  set e : Equiv.Perm (Fin n) := Equiv.swap i j
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin M))).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  have h1 : (Equiv.arrowCongr e (Equiv.refl Bool)) x = x ∘ e.symm := rfl
  have h2 : (Equiv.arrowCongr e (Equiv.refl (Fin M))) a = a ∘ e.symm := rfl
  rw [h1, h2, ip_comp]
  congr 1
  simp [sgn, e]

/-- `Σ_x (Σ_i σ_i(x))² = n·2^n`. -/
lemma sum_sgn_mul_sgn {i j : Fin n} (hij : i ≠ j) :
    ∑ x : Fin n → Bool, sgn x i * sgn x j = 0 := by
  let e : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x => Function.update x i (!(x i))
      invFun := fun x => Function.update x i (!(x i))
      left_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk] }
  have h := Equiv.sum_comp e (fun x => sgn x i * sgn x j)
  have h' : ∀ x, sgn (e x) i * sgn (e x) j = -(sgn x i * sgn x j) := by
    intro x
    simp only [e, Equiv.coe_fn_mk, sgn, Function.update_self, Function.update_of_ne hij.symm]
    rcases Bool.eq_false_or_eq_true (x i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (x j) with h2 | h2 <;> simp [h1, h2]
  simp only [h', sum_neg_distrib] at h
  linarith

/-- `Σ_x (Σ_i σ_i(x))² = n·2^n`. -/
lemma sum_sq_sum_sgn : ∑ x : Fin n → Bool, (∑ i, sgn x i) ^ 2 = (n : ℝ) * 2 ^ n := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun i _ => sum_comm]
  have : ∀ i : Fin n, ∑ j, ∑ x : Fin n → Bool, sgn x i * sgn x j = 2 ^ n := by
    intro i
    rw [sum_eq_single i]
    · simp_rw [← sq, sgn_sq]; simp
    · intro j _ hj; exact sum_sgn_mul_sgn (Ne.symm hj)
    · simp
  simp [this]

/-- Exchange of three finite sums. -/
lemma sum_sum_sum_comm (G : (Fin n → Fin M) → (Fin n → Bool) → Fin n → ℝ) :
    ∑ a, ∑ x, ∑ i, G a x i = ∑ i, ∑ a, ∑ x, G a x i :=
  calc _ = ∑ a, ∑ i, ∑ x, G a x i := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- **Theorem I1 (functions of `T` alone).** For every family `f_i` of functions of `T`,
`Σ_i E_P[σ_i f_i(T)] ≤ √(Σ_i E_{Q′}[f_i(T)²])` (`E_{Q′} = E_P` on functions of `T`). -/
theorem theoremI1_T [NeZero M] (f : Fin n → ℕ → ℝ) :
    ∑ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * f i (ip x a))
      ≤ Real.sqrt (∑ i, plantedExp (n := n) (M := M) (fun a x => f i (ip x a) ^ 2)) := by
  set X := ∑ i, ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, sgn x i * f i (ip x a) with hX
  set Y := ∑ i, ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, f i (ip x a) ^ 2 with hY
  set N : ℝ := (M : ℝ) ^ n * 2 ^ n with hN
  have hL : ∑ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * f i (ip x a)) = N⁻¹ * X := by
    rw [hX, mul_sum]; simp only [plantedExp, mul_sum, hN]
  have hR : ∑ i, plantedExp (n := n) (M := M) (fun a x => f i (ip x a) ^ 2) = N⁻¹ * Y := by
    rw [hY, mul_sum]; simp only [plantedExp, mul_sum, hN]
  rw [hL, hR]
  -- Step A: symmetry
  have hA : (n : ℝ) * X = ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool,
      (∑ j, sgn x j) * (∑ i, f i (ip x a)) := by
    have h1 : ∀ i, (n : ℝ) * ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, sgn x i * f i (ip x a)
        = ∑ j, ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, sgn x j * f i (ip x a) := by
      intro i
      rw [sum_congr rfl fun j _ => (sum_sgn_eq i j (f i)).symm]
      simp
    rw [hX, mul_sum, sum_congr rfl fun i _ => h1 i]
    simp_rw [mul_sum, sum_mul]
    rw [sum_sum_sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sum_sum_comm]
  -- Step B: Cauchy–Schwarz on the joint space
  have hB : ((n : ℝ) * X) ^ 2 ≤ ((M : ℝ) ^ n * ((n : ℝ) * 2 ^ n)) *
      ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, (∑ i, f i (ip x a)) ^ 2 := by
    rw [hA]
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ((Fin n → Fin M) × (Fin n → Bool)))
      (fun p => ∑ j, sgn p.2 j) (fun p => ∑ i, f i (ip p.2 p.1))
    simp only [Fintype.sum_prod_type] at this
    convert this using 2
    simp [sum_sq_sum_sgn]
  -- Step C: (Σ_i f_i)² ≤ n Σ_i f_i²
  have hC : ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, (∑ i, f i (ip x a)) ^ 2 ≤ (n : ℝ) * Y := by
    calc _ ≤ ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, (n : ℝ) * ∑ i, f i (ip x a) ^ 2 := by
          gcongr with a _ x _
          simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => f i (ip x a))
      _ = (n : ℝ) * Y := by
          rw [hY, ← sum_sum_sum_comm]; simp [mul_sum]
  have hN0 : 0 ≤ N := by positivity
  rcases eq_or_lt_of_le hN0 with h0 | hNpos
  · rw [← h0]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [hX]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hXY : X ^ 2 ≤ N * Y := by
    have h2 : (n : ℝ) ^ 2 * X ^ 2 ≤ (n : ℝ) ^ 2 * (N * Y) := by
      calc (n : ℝ) ^ 2 * X ^ 2 = ((n : ℝ) * X) ^ 2 := by ring
        _ ≤ _ := hB
        _ ≤ ((M : ℝ) ^ n * ((n : ℝ) * 2 ^ n)) * ((n : ℝ) * Y) := by gcongr
        _ = (n : ℝ) ^ 2 * (N * Y) := by rw [hN]; ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  apply le_trans (le_abs_self _)
  apply Real.abs_le_sqrt
  rw [mul_pow, inv_pow]
  calc (N ^ 2)⁻¹ * X ^ 2 ≤ (N ^ 2)⁻¹ * (N * Y) := by gcongr
    _ = N⁻¹ * Y := by field_simp

/-- `Σ_x σ_i(x) = 0`. -/
lemma sum_sgn (i : Fin n) : ∑ x : Fin n → Bool, sgn x i = 0 := by
  let e : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x => Function.update x i (!(x i))
      invFun := fun x => Function.update x i (!(x i))
      left_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk] }
  have h := Equiv.sum_comp e (fun x => sgn x i)
  have h' : ∀ x, sgn (e x) i = -(sgn x i) := by
    intro x
    simp only [e, Equiv.coe_fn_mk, sgn, Function.update_self]
    rcases Bool.eq_false_or_eq_true (x i) with h1 | h1 <;> simp [h1]
  simp only [h', sum_neg_distrib] at h
  linarith

/-- The `h`-part has zero planted correlation with `σ_i`. -/
lemma plantedExp_sgn_add (i : Fin n) (g : ℕ → ℝ) (c : (Fin n → Fin M) → ℝ) :
    plantedExp (n := n) (M := M) (fun a x => sgn x i * (g (ip x a) + c a))
      = plantedExp (n := n) (M := M) (fun a x => sgn x i * g (ip x a)) := by
  unfold plantedExp
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_sgn, zero_mul, add_zero]

/-- `E_{Q′}[F(T, a)]`, `Q′` = (law of `T` under `P`) × (uniform `a`). -/
noncomputable def nullExp (F : ℕ → (Fin n → Fin M) → ℝ) : ℝ :=
  ((M : ℝ) ^ n)⁻¹ * plantedExp (n := n) (M := M) (fun a x => ∑ b, F (ip x a) b)

/-- Variance step: `E_P (g − μ)² ≤ E_{Q′} (g + c)²`. -/
lemma var_le (g : ℕ → ℝ) (c : (Fin n → Fin M) → ℝ) :
    plantedExp (n := n) (M := M) (fun a x =>
        (g (ip x a) - plantedExp (n := n) (M := M) (fun a x => g (ip x a))) ^ 2)
      ≤ nullExp (n := n) (M := M) (fun t b => (g t + c b) ^ 2) := by
  have hKc : (Fintype.card (Fin n → Fin M) : ℝ) = (M : ℝ) ^ n := by simp
  have hXc : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rcases eq_or_ne ((M : ℝ) ^ n) 0 with hK0 | hK0
  · simp [nullExp, plantedExp, hK0]
  have hK : 0 < (M : ℝ) ^ n := lt_of_le_of_ne (by positivity) (Ne.symm hK0)
  have hN : 0 < (M : ℝ) ^ n * 2 ^ n := by positivity
  set μ := plantedExp (n := n) (M := M) (fun a x => g (ip x a)) with hμ
  set u := ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, g (ip x a) ^ 2 with hu
  set S1 := ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, g (ip x a) with hS1def
  set C1 := ∑ b : Fin n → Fin M, c b with hC1
  set C2 := ∑ b : Fin n → Fin M, c b ^ 2 with hC2
  have hS1 : S1 = ((M : ℝ) ^ n * 2 ^ n) * μ := by
    rw [hμ, plantedExp, ← hS1def]; field_simp
  have hLsum : ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, (g (ip x a) - μ) ^ 2
      = u - 2 * S1 * μ + ((M : ℝ) ^ n * 2 ^ n) * μ ^ 2 := by
    have : ∀ a : Fin n → Fin M, ∑ x : Fin n → Bool, (g (ip x a) - μ) ^ 2
        = ∑ x : Fin n → Bool, g (ip x a) ^ 2 - 2 * (∑ x : Fin n → Bool, g (ip x a)) * μ
          + 2 ^ n * μ ^ 2 := by
      intro a
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        hXc, ← sum_mul, ← mul_sum]
    rw [sum_congr rfl fun a _ => this a]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hKc,
      ← sum_mul, ← mul_sum, hu, hS1def]
    ring
  have hRsum : ∑ a : Fin n → Fin M, ∑ x : Fin n → Bool, ∑ b : Fin n → Fin M, (g (ip x a) + c b) ^ 2
      = (M : ℝ) ^ n * u + 2 * S1 * C1 + ((M : ℝ) ^ n * 2 ^ n) * C2 := by
    have : ∀ a : Fin n → Fin M, ∀ x : Fin n → Bool,
        ∑ b : Fin n → Fin M, (g (ip x a) + c b) ^ 2
          = (M : ℝ) ^ n * g (ip x a) ^ 2 + 2 * g (ip x a) * C1 + C2 := by
      intro a x
      have e : ∀ b : Fin n → Fin M, (g (ip x a) + c b) ^ 2
          = g (ip x a) ^ 2 + 2 * g (ip x a) * c b + c b ^ 2 := fun b => by ring
      simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hKc, ← mul_sum, hC1,
        hC2]
    simp only [this, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hXc, hKc,
      ← sum_mul, ← mul_sum, hu, hS1def]
    ring
  have hL : plantedExp (n := n) (M := M) (fun a x => (g (ip x a) - μ) ^ 2)
      = ((M : ℝ) ^ n * 2 ^ n)⁻¹ * u - μ ^ 2 := by
    rw [plantedExp, hLsum, hS1]; field_simp; ring
  have hR : nullExp (n := n) (M := M) (fun t b => (g t + c b) ^ 2)
      = ((M : ℝ) ^ n * 2 ^ n)⁻¹ * u + 2 * μ * (C1 / (M : ℝ) ^ n) + C2 / (M : ℝ) ^ n := by
    rw [nullExp, plantedExp, hRsum, hS1]; field_simp
  rw [hL, hR]
  have hCS : C1 ^ 2 ≤ (M : ℝ) ^ n * C2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n → Fin M))) (f := c)
    simpa [hC1, hC2] using h
  have hν : (C1 / (M : ℝ) ^ n) ^ 2 ≤ C2 / (M : ℝ) ^ n := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hK]
    nlinarith [mul_le_mul_of_nonneg_left hCS hK.le]
  nlinarith [sq_nonneg (μ + C1 / (M : ℝ) ^ n)]

/-- **Theorem I1, `V_{≤1}` form** (estimators `g_i(T) + c_i(a)`). -/
theorem theoremI1_V1 [NeZero M] (g : Fin n → ℕ → ℝ) (c : Fin n → (Fin n → Fin M) → ℝ) :
    ∑ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * (g i (ip x a) + c i a))
      ≤ Real.sqrt (∑ i, nullExp (n := n) (M := M) (fun t b => (g i t + c i b) ^ 2)) := by
  set μ : Fin n → ℝ := fun i => plantedExp (n := n) (M := M) (fun a x => g i (ip x a))
  have h1 : ∀ i, plantedExp (n := n) (M := M) (fun a x => sgn x i * (g i (ip x a) + c i a))
      = plantedExp (n := n) (M := M) (fun a x => sgn x i * (g i (ip x a) - μ i)) := by
    intro i
    rw [plantedExp_sgn_add, ← plantedExp_sgn_add i (fun t => g i t - μ i) (fun _ => μ i)]
    simp
  simp_rw [h1]
  refine (theoremI1_T (n := n) (M := M) (fun i t => g i t - μ i)).trans ?_
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ => var_le (g i) (c i))

end SubsetSumLowDegree.Integer
