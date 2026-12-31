/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Construction.Chain
import ECGroups.Construction.ECExtension
import ECGroups.Construction.Steps
import ECGroups.Criterion

/-!
# The transfinite construction of Sections 6 and 7 of the paper

Both main theorems are deduced from one construction, depending on an infinite cardinal `κ ≤ θ`, where `θ` is
a regular uncountable cardinal: the case `κ = ℵ₀` gives Theorem 1.1 and the case `κ > ℵ₀` gives Theorem 1.3.

We construct a continuous chain `(N σ)`, for `σ < θ⁺`, of subgroups of cardinality `θ` of an ambient group. At
the stage `σ` the group `N (σ + 1)` is obtained from `N σ` in four steps:

1. if `cf(σ) = θ`, we adjoin five elements `z₁, …, z₅` as in Proposition 4.7, for `H = N σ`;
2. if an extension problem over a subgroup of `N σ` is assigned to `σ`, we solve it by an amalgamated product;
3. if a pair `(γ, w)` is assigned to `σ`, where `γ < σ`, `cf(γ) = θ` and `w` is a 5-tuple, and there is a
   non-inner automorphism `f` of `N γ` which maps the centralizers of the five elements adjoined at the stage
   `γ` to the centralizers of the elements of `w`, we apply Proposition 4.5 to `f`, and the subgroup `f(A)` is
   protected from now on;
4. we adjoin an element which is free over the group obtained in this way.
-/

open Cardinal Function Order

universe u

namespace ECGroups

variable {U : Type u} [Group U] {κ θ : Cardinal.{u}}

/-! ### The requirements -/

/-- The elements `z i` of `P` have the property of Proposition 4.7: the identity is the only automorphism of
`H` which leaves invariant their centralizers in `H`. -/
def RigidAt (H P : Subgroup U) (z : Fin 5 → U) : Prop :=
  (∀ i, z i ∈ P) ∧ ∀ f : MulAut H,
    (∀ i, (centralizerIn H (z i)).map f.toMonoidHom = centralizerIn H (z i)) → f = 1

/-- The requirement for the pair `(H, w)`: every non-inner automorphism `f` of `H` which maps the centralizers
of the elements `z i` to the centralizers of the elements `w i` is prevented from being extended, by an
element of `P` as in Proposition 4.5, where `B = f(A)`. -/
def KillAt (H : Subgroup U) (z w : Fin 5 → U) (P B : Subgroup U) : Prop :=
  ∀ f : MulAut H, ¬ IsInner f →
    (∀ i, (centralizerIn H (z i)).map f.toMonoidHom = centralizerIn H (w i)) →
    ∃ (A : Subgroup H) (z' : U), z' ∈ P ∧ z' ∉ H ∧ (∀ a ∈ A, z' * a = a * z') ∧ autImage f A = B ∧
      ∀ x ∈ P, (∀ a ∈ autImage f A, x * a = a * x) → x ∈ H

/-- There is at most one automorphism of `H` which maps the centralizers of the elements `z i` to given
subgroups. -/
theorem RigidAt.eq {H P : Subgroup U} {z w : Fin 5 → U} (h : RigidAt H P z) {f f' : MulAut H}
    (hf : ∀ i, (centralizerIn H (z i)).map f.toMonoidHom = centralizerIn H (w i))
    (hf' : ∀ i, (centralizerIn H (z i)).map f'.toMonoidHom = centralizerIn H (w i)) : f' = f := by
  have key : f⁻¹ * f' = 1 := by
    refine h.2 _ fun i => ?_
    have h1 : (f⁻¹ * f').toMonoidHom = (f⁻¹).toMonoidHom.comp f'.toMonoidHom := rfl
    rw [h1, ← Subgroup.map_map, hf' i, ← hf i, Subgroup.map_map]
    have h2 : (f⁻¹).toMonoidHom.comp f.toMonoidHom = MonoidHom.id H := by
      ext x
      simp
    rw [h2, Subgroup.map_id]
  exact (inv_mul_eq_one.1 key).symm

/-- The requirement `KillAt` is preserved by the extensions satisfying the transporter condition for `B`. -/
theorem KillAt.of_adm {H P Q B : Subgroup U} {z w : Fin 5 → U} {𝓑 : Set (Subgroup U)}
    (h : KillAt H z w P B) (hPQ : Adm κ 𝓑 P Q) (hB : B ∈ 𝓑) (hBP : B ≤ P) : KillAt H z w Q B := by
  intro f hf hfw
  obtain ⟨A, z', hz'P, hz'H, hz'A, hAB, hcen⟩ := h f hf hfw
  refine ⟨A, z', hPQ.le hz'P, hz'H, hz'A, hAB, fun x hx hxA => hcen x ?_ hxA⟩
  refine hPQ.transporter B hB x hx fun b hb => ?_
  have : x * b = b * x := hxA b (hAB ▸ hb)
  rw [mul_assoc, ← this, inv_mul_cancel_left]
  exact hBP hb

/-! ### The enumeration of the pairs -/

/-- An enumeration of the pairs `(γ, w)`, where `γ ≤ α < θ⁺` and `w` is a 5-tuple of elements of `N`. -/
theorem exists_enum (hθ : ℵ₀ ≤ θ) {α : Ordinal.{u}} (hα : α < (succ θ).ord) {N : Subgroup U}
    (hN : #N ≤ θ) :
    ∃ t : θ.out → Ordinal.{u} × (Fin 5 → U), ∀ γ ≤ α, ∀ w : Fin 5 → U, (∀ i, w i ∈ N) →
      ∃ k, t k = (γ, w) := by
  classical
  let S : Set (Ordinal.{u} × (Fin 5 → U)) := {p | p.1 ≤ α ∧ ∀ i, p.2 i ∈ N}
  let g : S → (succ α).ToType × (Fin 5 → N) := fun p =>
    (Ordinal.ToType.mk ⟨p.1.1, lt_succ_of_le p.2.1⟩, fun i => ⟨p.1.2 i, p.2.2 i⟩)
  have hg : Injective g := by
    rintro ⟨⟨γ, w⟩, h1, h2⟩ ⟨⟨γ', w'⟩, h1', h2'⟩ h
    simp only [g, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : w = w' := by
      funext i
      exact congrArg Subtype.val (congrFun h i)
    subst this
    rfl
  have hcard : #((succ α).ToType × (Fin 5 → N)) ≤ #θ.out := by
    rw [mk_out, mk_prod, lift_id, lift_id, Cardinal.mk_toType]
    have h1 : (succ α).card ≤ θ :=
      card_le_of_lt_ord_succ ((isSuccLimit_ord (hθ.trans (le_succ θ))).succ_lt hα)
    have h2 : #(Fin 5 → N) ≤ θ := by
      rw [mk_arrow, mk_fin, lift_natCast, lift_uzero, power_natCast]
      exact (pow_le_pow_left hN 5).trans (power_nat_le hθ)
    exact (mul_le_mul' h1 h2).trans (mul_eq_self hθ).le
  obtain ⟨e⟩ := hcard
  have he : Injective (e ∘ g) := e.injective.comp hg
  refine ⟨extend (e ∘ g) Subtype.val fun _ => (0, fun _ => 1), fun γ hγ w hw => ?_⟩
  exact ⟨(e ∘ g) ⟨(γ, w), hγ, hw⟩, he.extend_apply _ _ _⟩

/-! ### The successor stages -/

theorem ne_bot_of_mk_eq (hθ : ℵ₀ < θ) {B : Subgroup U} (hB : #B = θ) : B ≠ ⊥ := by
  rintro rfl
  have h1 : #(⊥ : Subgroup U) = 1 := by simp
  exact absurd (hB.symm.trans h1 ▸ hθ) (not_lt.2 one_le_aleph0)

theorem mk_eq_of_le_of_le {N P : Subgroup U} (hN : #N = θ) (hNP : N ≤ P) (hP : #P ≤ θ) : #P = θ :=
  le_antisymm hP (hN ▸ mk_le_of_le hNP)

/-- The first step: the five elements. -/
theorem step_rigid (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (amb : Ambient θ U) {N : Subgroup U} (hN : amb.Good N)
    (hNc : #N = θ) {𝓗 : Set (Subgroup U)} (h𝓗 : ∀ B ∈ 𝓗, B ≤ N ∧ #B = θ) (h𝓗c : #𝓗 ≤ θ)
    (p : Prop) (hp : p → FreeExtensionProperty θ N) :
    ∃ (P : Subgroup U) (z : Fin 5 → U), amb.Good P ∧ #P = θ ∧ Adm κ 𝓗 N P ∧ (p → RigidAt N P z) := by
  by_cases h : p
  · obtain ⟨P, z, hP, hPc, hadm, hz, hf⟩ :=
      amb.exists_rigid hκ hθ hN hNc le_rfl (hp h) h𝓗c h𝓗
    exact ⟨P, z, hP, hPc, hadm, fun _ => ⟨hz, hf⟩⟩
  · exact ⟨N, fun _ => 1, hN, hNc, Adm.refl κ 𝓗 N, fun h' => absurd h' h⟩

/-- The second step: an extension problem is solved. -/
theorem step_task (hκ : ℵ₀ ≤ κ) (hκθ : κ ≤ θ) (hθ : ℵ₀ < θ) (amb : Ambient θ U) {N : Subgroup U}
    (hN : amb.Good N) (hNc : #N = θ) {𝓗 : Set (Subgroup U)} (h𝓗 : ∀ B ∈ 𝓗, B ≤ N ∧ #B = θ)
    (T : ExtTask κ U) (hT : T.K ≤ N) :
    ∃ P : Subgroup U, amb.Good P ∧ #P = θ ∧ Adm κ 𝓗 N P ∧ T.SolvedIn P := by
  obtain ⟨L, hL, ham, hgood, hc, hsol⟩ := amb.exists_solution hκ hκθ hN hNc.le T hT
  exact ⟨N ⊔ L, hgood, mk_eq_of_le_of_le hNc le_sup_left hc, Adm.of_isAmalgam hκ ham T.genK hL fun B hB =>
    ⟨(h𝓗 B hB).1, (T.genK.card_lt_of_le hκθ hθ).trans_eq (h𝓗 B hB).2.symm⟩, hsol⟩

/-- The third step: a non-inner automorphism is prevented from being extended. -/
theorem step_kill (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (amb : Ambient θ U) {H N Q : Subgroup U}
    (hN : amb.Good N) (hNc : #N = θ) {𝓗 : Set (Subgroup U)} (h𝓗 : ∀ B ∈ 𝓗, B ≤ N ∧ #B = θ)
    (h𝓗c : #𝓗 ≤ θ) (htr : H ≤ₜᵣ N) (hH : FreeExtensionProperty θ H) {z : Fin 5 → U}
    (hz : RigidAt H Q z) (w : Fin 5 → U) :
    ∃ P B : Subgroup U, amb.Good P ∧ #P = θ ∧ Adm κ 𝓗 N P ∧ B ≤ P ∧ #B = θ ∧ KillAt H z w P B := by
  by_cases h : ∃ f : MulAut H, ¬ IsInner f ∧
      ∀ i, (centralizerIn H (z i)).map f.toMonoidHom = centralizerIn H (w i)
  · obtain ⟨f, hf, hfw⟩ := h
    obtain ⟨A, z', -, -, hgood, hcard, hadm, hz'N, hAc, hz'A, hcen⟩ :=
      amb.exists_kill hκ hθ hN hNc htr hH f hf h𝓗c h𝓗
    refine ⟨N ⊔ Subgroup.zpowers z', autImage f A, hgood, hcard, hadm,
      ((autImage_le f A).trans htr.1).trans le_sup_left, hAc, fun f' hf' hf'w => ?_⟩
    obtain rfl := hz.eq hfw hf'w
    exact ⟨A, z', le_sup_right (a := N) (Subgroup.mem_zpowers z'), fun h => hz'N (htr.1 h), hz'A, rfl,
      hcen⟩
  · push Not at h
    exact ⟨N, N, hN, hNc, Adm.refl κ 𝓗 N, le_rfl, hNc, fun f hf hfw =>
      absurd hfw (not_forall.2 (h f hf))⟩

/-- The fourth step: a free element is adjoined. -/
theorem step_free (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (amb : Ambient θ U) {N : Subgroup U} (hN : amb.Good N)
    (hNc : #N = θ) {𝓗 : Set (Subgroup U)} (h𝓗 : ∀ B ∈ 𝓗, B ≤ N ∧ #B = θ) :
    ∃ (P : Subgroup U) (t : U), amb.Good P ∧ #P = θ ∧ Adm κ 𝓗 N P ∧ t ∈ P ∧ FreeOver N t ∧
      ∀ x ∈ P, (∀ y ∈ P, x * y = y * x) → x = 1 := by
  obtain ⟨t, ht, hgood⟩ := amb.exists_freeOver hθ.le hN hNc.le
  have htP : t ∈ N ⊔ Subgroup.zpowers t := le_sup_right (a := N) (Subgroup.mem_zpowers t)
  refine ⟨N ⊔ Subgroup.zpowers t, t, hgood, mk_eq_of_le_of_le hNc le_sup_left ?_,
    Adm.of_freeOver hκ ht fun B hB => ⟨(h𝓗 B hB).1, ne_bot_of_mk_eq hθ (h𝓗 B hB).2⟩, htP, ht,
    fun x hx hxP => ht.eq_one_of_central (ne_bot_of_mk_eq hθ hNc) hx (hxP t htP)
      fun k hk => hxP k (le_sup_left (a := N) hk)⟩
  exact (mk_sup_zpowers_le N t).trans (max_le hθ.le hNc.le)

/-! ### The construction -/

/-- The requirements at the stage `σ` of the construction. Here `a σ` is the stage at which the requirement
assigned to `σ` arises, together with its index, and `t α N` is an enumeration of the pairs `(γ, w)`. -/
structure StageReq {Λ : Type u} (T : Subgroup U → Λ → ExtTask κ U)
    (a : Ordinal.{u} → Ordinal.{u} × (Λ ⊕ θ.out))
    (t : Ordinal.{u} → Subgroup U → θ.out → Ordinal.{u} × (Fin 5 → U))
    (σ : Ordinal.{u}) (N B : Ordinal.{u} → Subgroup U) (z : Ordinal.{u} → Fin 5 → U) : Prop where
  free : ∃ c ∈ N (succ σ), FreeOver (N σ) c
  center : ∀ x ∈ N (succ σ), (∀ y ∈ N (succ σ), x * y = y * x) → x = 1
  rigid : σ.cof = θ → RigidAt (N σ) (N (succ σ)) (z (succ σ))
  task : ∀ l, (a σ).2 = Sum.inl l → (T (N (a σ).1) l).SolvedIn (N (succ σ))
  kill : ∀ k, (a σ).2 = Sum.inr k → ∀ γ w, t (a σ).1 (N (a σ).1) k = (γ, w) → γ < σ → γ.cof = θ →
    KillAt (N γ) (z (succ γ)) w (N (succ σ)) (B (succ σ))

theorem StageReq.congr {Λ : Type u} {T : Subgroup U → Λ → ExtTask κ U}
    {a : Ordinal.{u} → Ordinal.{u} × (Λ ⊕ θ.out)} (ha : ∀ σ, (a σ).1 ≤ σ)
    {t : Ordinal.{u} → Subgroup U → θ.out → Ordinal.{u} × (Fin 5 → U)} {σ : Ordinal.{u}}
    {N B N' B' : Ordinal.{u} → Subgroup U} {z z' : Ordinal.{u} → Fin 5 → U}
    (h : ∀ τ ≤ succ σ, N τ = N' τ ∧ B τ = B' τ ∧ z τ = z' τ) (hs : StageReq T a t σ N B z) :
    StageReq T a t σ N' B' z' := by
  have hσ := h σ (le_succ σ)
  have hσ' := h (succ σ) le_rfl
  have hα := h (a σ).1 ((ha σ).trans (le_succ σ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hσ.1, ← hσ'.1]; exact hs.free
  · rw [← hσ'.1]; exact hs.center
  · rw [← hσ.1, ← hσ'.1, ← hσ'.2.2]; exact hs.rigid
  · rw [← hσ'.1, ← hα.1]; exact hs.task
  · intro k hk γ w hγw hγσ
    rw [← hσ'.1, ← hσ'.2.1, ← (h γ (hγσ.le.trans (le_succ σ))).1,
      ← (h (succ γ) (succ_le_succ hγσ.le)).2.2]
    rw [← hα.1] at hγw
    exact hs.kill k hk γ w hγw hγσ

/-- In the chain, the groups `N γ` with `cf(γ) = θ` have the `θ`-free extension property. -/
theorem freeExtensionProperty_stage (hθ : ℵ₀ < θ) {amb : Ambient θ U} {𝓑 : Set (Subgroup U)}
    {N B : Ordinal.{u} → Subgroup U} {σ γ : Ordinal.{u}} (hc : ∀ τ ≤ σ, ChainAt κ amb 𝓑 N B τ)
    (hfree : ∀ τ < σ, ∃ c ∈ N (succ τ), FreeOver (N τ) c) (hγ : γ ≤ σ) (hcof : γ.cof = θ) :
    FreeExtensionProperty θ (N γ) :=
  freeExtensionProperty_of_chain hθ.le hcof
    (fun _ _ hαβ hβ => ChainAt.mono (σ := γ) (fun τ hτ => hc τ (hτ.trans hγ)) hαβ hβ)
    (fun x hx => (hc γ hγ).continuous (isSuccLimit_of_aleph0_le_cof (hcof ▸ hθ.le)) x hx)
    (hc γ hγ).card_eq fun α hα => hfree α (hα.trans_le hγ)

/-- The successor stages: the requirements at the stage `σ` can be satisfied. -/
theorem exists_stage (hκ : ℵ₀ ≤ κ) (hκθ : κ ≤ θ) (hθ : ℵ₀ < θ) (amb : Ambient θ U)
    {Λ : Type u} (T : Subgroup U → Λ → ExtTask κ U) (hT : ∀ N l, (T N l).K ≤ N)
    {a : Ordinal.{u} → Ordinal.{u} × (Λ ⊕ θ.out)} (ha : ∀ σ, (a σ).1 ≤ σ)
    (t : Ordinal.{u} → Subgroup U → θ.out → Ordinal.{u} × (Fin 5 → U)) {σ : Ordinal.{u}}
    {N B : Ordinal.{u} → Subgroup U} {z : Ordinal.{u} → Fin 5 → U}
    (hc : ∀ τ ≤ σ, ChainAt κ amb ∅ N B τ) (hs : ∀ τ < σ, StageReq T a t τ N B z)
    (hfam : ∀ H ∈ protectedFam ∅ N B σ, H ≤ N σ ∧ #H = θ) (hfamc : #(protectedFam ∅ N B σ) ≤ θ) :
    ∃ (P B' : Subgroup U) (e : Fin 5 → U), amb.Good P ∧ #P = θ ∧ B' ≤ P ∧ #B' = θ ∧
      Adm κ (protectedFam ∅ N B σ) (N σ) P ∧
      StageReq T a t σ (update N (succ σ) P) (update B (succ σ) B') (update z (succ σ) e) := by
  classical
  set 𝓗 := protectedFam ∅ N B σ with h𝓗
  have hfep : ∀ γ ≤ σ, γ.cof = θ → FreeExtensionProperty θ (N γ) := fun γ hγ hcof =>
    freeExtensionProperty_stage hθ hc (fun τ hτ => (hs τ hτ).free) hγ hcof
  -- the first step
  obtain ⟨P₁, e, hP₁, hP₁c, hadm₁, hrig⟩ := step_rigid hκ hθ amb (hc σ le_rfl).good
    (hc σ le_rfl).card_eq hfam hfamc (σ.cof = θ) (hfep σ le_rfl)
  have hfam₁ : ∀ H ∈ 𝓗, H ≤ P₁ ∧ #H = θ := fun H hH =>
    ⟨(hfam H hH).1.trans hadm₁.le, (hfam H hH).2⟩
  -- the second step
  obtain ⟨P₂, hP₂, hP₂c, hadm₂, htask⟩ : ∃ P : Subgroup U, amb.Good P ∧ #P = θ ∧ Adm κ 𝓗 P₁ P ∧
      ∀ l, (a σ).2 = Sum.inl l → (T (N (a σ).1) l).SolvedIn P := by
    rcases h : (a σ).2 with l | k
    · have hK : (T (N (a σ).1) l).K ≤ P₁ :=
        (hT _ l).trans ((ChainAt.mono hc (ha σ) le_rfl).trans hadm₁.le)
      obtain ⟨P, hP, hPc, hadm, hsol⟩ := step_task hκ hκθ hθ amb hP₁ hP₁c hfam₁ _ hK
      refine ⟨P, hP, hPc, hadm, fun l' hl' => ?_⟩
      obtain rfl : l = l' := Sum.inl_injective hl'
      exact hsol
    · exact ⟨P₁, hP₁, hP₁c, Adm.refl κ 𝓗 P₁, fun l hl => absurd hl (by simp)⟩
  have hadm₁₂ : Adm κ 𝓗 (N σ) P₂ := hadm₁.trans hadm₂ subset_rfl
  have hfam₂ : ∀ H ∈ 𝓗, H ≤ P₂ ∧ #H = θ := fun H hH =>
    ⟨(hfam₁ H hH).1.trans hadm₂.le, (hfam₁ H hH).2⟩
  -- the third step
  obtain ⟨P₃, B', hP₃, hP₃c, hadm₃, hB'P₃, hB'c, hkill⟩ : ∃ P B' : Subgroup U, amb.Good P ∧ #P = θ ∧
      Adm κ 𝓗 P₂ P ∧ B' ≤ P ∧ #B' = θ ∧
      ∀ k, (a σ).2 = Sum.inr k → ∀ γ w, t (a σ).1 (N (a σ).1) k = (γ, w) → γ < σ → γ.cof = θ →
        KillAt (N γ) (z (succ γ)) w P B' := by
    by_cases h : ∃ k γ w, (a σ).2 = Sum.inr k ∧ t (a σ).1 (N (a σ).1) k = (γ, w) ∧ γ < σ ∧ γ.cof = θ
    · obtain ⟨k, γ, w, hk, hw, hγσ, hγ⟩ := h
      have htr : N γ ≤ₜᵣ P₂ := by
        refine ⟨(ChainAt.mono hc hγσ.le le_rfl).trans hadm₁₂.le, fun x hx hxγ => ?_⟩
        have hxσ : x ∈ N σ := hadm₁₂.transporter (N γ) (mem_protectedFam_left hγσ.le) x hx
          fun b hb => ChainAt.mono hc hγσ.le le_rfl (hxγ b hb)
        exact ((hc σ le_rfl).adm γ hγσ).transporter (N γ) (mem_protectedFam_left le_rfl) x hxσ hxγ
      obtain ⟨P, B', hP, hPc, hadm, hB'P, hB'c, hkill⟩ := step_kill hκ hθ amb hP₂ hP₂c hfam₂ hfamc htr
        (hfep γ hγσ.le hγ) ((hs γ hγσ).rigid hγ) w
      refine ⟨P, B', hP, hPc, hadm, hB'P, hB'c, fun k' hk' γ' w' hw' _ _ => ?_⟩
      obtain rfl : k = k' := Sum.inr_injective (hk.symm.trans hk')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hw.symm.trans hw')
      exact hkill
    · exact ⟨P₂, P₂, hP₂, hP₂c, Adm.refl κ 𝓗 P₂, le_rfl, hP₂c, fun k hk γ w hw hγσ hγ =>
        absurd ⟨k, γ, w, hk, hw, hγσ, hγ⟩ h⟩
  -- the fourth step
  have hfam₃ : ∀ H ∈ insert B' 𝓗, H ≤ P₃ ∧ #H = θ := by
    rintro H (rfl | hH)
    · exact ⟨hB'P₃, hB'c⟩
    · exact ⟨(hfam₂ H hH).1.trans hadm₃.le, (hfam₂ H hH).2⟩
  obtain ⟨P₄, c, hP₄, hP₄c, hadm₄, hcP₄, hc₄, hcen⟩ := step_free hκ hθ amb hP₃ hP₃c hfam₃
  have hadm₁₃ : Adm κ 𝓗 (N σ) P₃ := hadm₁₂.trans hadm₃ subset_rfl
  refine ⟨P₄, B', e, hP₄, hP₄c, hB'P₃.trans hadm₄.le, hB'c,
    hadm₁₃.trans hadm₄ (Set.subset_insert _ _), ?_⟩
  have hne : ∀ τ ≤ σ, τ ≠ succ σ := fun τ hτ => (hτ.trans_lt (lt_succ σ)).ne
  have hNσ : update N (succ σ) P₄ σ = N σ := update_of_ne (hne σ le_rfl) _ _
  have hNα : update N (succ σ) P₄ (a σ).1 = N (a σ).1 := update_of_ne (hne _ (ha σ)) _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hNσ, update_self]
    exact ⟨c, hcP₄, hc₄.mono hadm₁₃.le⟩
  · rw [update_self]
    exact hcen
  · rw [hNσ, update_self, update_self]
    intro hcof
    have h := hrig hcof
    exact ⟨fun i => (hadm₂.le.trans (hadm₃.le.trans hadm₄.le)) (h.1 i), h.2⟩
  · rw [hNα, update_self]
    intro l hl
    obtain ⟨j, hj, hjK, hjP⟩ := htask l hl
    exact ⟨j, hj, hjK, hjP.trans (hadm₃.le.trans hadm₄.le)⟩
  · intro k hk γ w hw hγσ hγ
    rw [hNα] at hw
    rw [update_self, update_self, update_of_ne (hne γ hγσ.le),
      update_of_ne (a := succ γ) (succ_lt_succ hγσ).ne]
    exact (hkill k hk γ w hw hγσ hγ).of_adm hadm₄ (Set.mem_insert _ _) hB'P₃

/-- The first group of the chain: a free group of rank `θ`. -/
theorem exists_first (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (amb : Ambient θ U) :
    ∃ N₀ : Subgroup U, amb.Good N₀ ∧ #N₀ = θ ∧ AbBound κ N₀ ∧ Subgroup.center N₀ = ⊥ := by
  have hrank : IsFreeOfRank (FreeGroup θ.out) θ := by
    simpa using isFreeOfRank_freeGroup θ.out
  have hcard : #(FreeGroup θ.out) = θ := isFreeOfRank_mk hθ.le hrank
  obtain ⟨j, hj, hgood⟩ := amb.exists_embedding hθ.le (FreeGroup θ.out) hcard.le
  have h : IsFreeOfRank j.range θ := isFreeOfRank_of_equiv (MonoidHom.ofInjective hj) hrank
  exact ⟨j.range, hgood, isFreeOfRank_mk hθ.le h, abBound_of_isFreeGroup hκ (isFreeOfRank_isFreeGroup h),
    center_eq_bot_of_isFreeOfRank (one_lt_aleph0.trans hθ) h⟩

/-- Let `ℵ₀ ≤ κ ≤ θ`, where `θ` is regular and uncountable. Suppose that at most `θ⁺` extension problems `T N
l` are given over every subgroup `N` of the ambient group. Then there is a continuous chain `(N α)_{α < θ⁺}`
of groups of cardinality `θ`, whose union is a complete group of cardinality `θ⁺` in which the abelian
subgroups have cardinality at most `κ` and in which all the extension problems `T (N α) l` have a solution. -/
theorem master (hκ : ℵ₀ ≤ κ) (hκθ : κ ≤ θ) (hθ : θ.IsRegular) (hθ' : ℵ₀ < θ) (amb : Ambient θ U)
    {Λ : Type u} (hΛ : #Λ ≤ succ θ) (T : Subgroup U → Λ → ExtTask κ U) (hT : ∀ N l, (T N l).K ≤ N) :
    ∃ N : Ordinal.{u} → Subgroup U, IsContinuousChain (succ θ).ord N ∧
      (∀ α < (succ θ).ord, #(N α) = θ) ∧
      IsCompleteGroup (chainUnion (succ θ).ord N) ∧
      #(chainUnion (succ θ).ord N) = succ θ ∧
      AbBound κ (chainUnion (succ θ).ord N) ∧
      ∀ α < (succ θ).ord, ∀ l, (T (N α) l).SolvedIn (chainUnion (succ θ).ord N) := by
  classical
  have hsθ : ℵ₀ ≤ succ θ := hθ'.le.trans (le_succ θ)
  have hlim : IsSuccLimit (succ θ).ord := isSuccLimit_ord hsθ
  -- bookkeeping
  obtain ⟨a, ha, ha'⟩ : ∃ a : Ordinal.{u} → Ordinal.{u} × (Λ ⊕ θ.out), (∀ σ, (a σ).1 ≤ σ) ∧
      ∀ α < (succ θ).ord, ∀ r : Λ ⊕ θ.out, ∀ β < (succ θ).ord,
        ∃ σ, β ≤ σ ∧ σ < (succ θ).ord ∧ a σ = (α, r) := by
    have : Nonempty (Λ ⊕ θ.out) := by
      have : Nonempty θ.out := by
        rw [← mk_ne_zero_iff, mk_out]
        exact (aleph0_pos.trans hθ').ne'
      exact ⟨Sum.inr this.some⟩
    refine exists_bookkeeping hθ'.le ?_
    rw [mk_sum, lift_id, lift_id, mk_out]
    exact (add_le_add hΛ (le_succ θ)).trans (add_eq_self hsθ).le
  have henum : ∀ (α : Ordinal.{u}) (N : Subgroup U), ∃ t : θ.out → Ordinal.{u} × (Fin 5 → U),
      α < (succ θ).ord → #N ≤ θ → ∀ γ ≤ α, ∀ w : Fin 5 → U, (∀ i, w i ∈ N) → ∃ k, t k = (γ, w) := by
    intro α N
    by_cases h : α < (succ θ).ord ∧ #N ≤ θ
    · obtain ⟨t, ht⟩ := exists_enum hθ'.le h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨fun _ => (0, fun _ => 1), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose t ht using henum
  -- the chain
  obtain ⟨N₀, hN₀, hN₀c, hN₀ab, hN₀Z⟩ := exists_first hκ hθ' amb
  obtain ⟨N, B, z, hN0, hc, hs⟩ := exists_chain hκ hκθ amb (D := Fin 5 → U) le_rfl hN₀ hN₀c hN₀ab
    (𝓑 := ∅) (fun B hB => absurd hB (Set.notMem_empty B)) (by simp)
    (fun σ N B z => StageReq T a t σ N B z)
    (fun σ N B z N' B' z' h hreq => hreq.congr ha h)
    (fun σ _ N B z hc hs hfam hfamc => exists_stage hκ hκθ hθ' amb T hT ha t hc hs hfam hfamc)
  have hs' : ∀ σ < (succ θ).ord, StageReq T a t σ N B z := fun σ hσ => hs σ (hlim.succ_lt hσ)
  have hchain : IsContinuousChain (succ θ).ord N := isContinuousChain_of_chainAt hc
  set M := chainUnion (succ θ).ord N with hM
  have hmem : ∀ {x : U}, x ∈ M ↔ ∃ α < (succ θ).ord, x ∈ N α :=
    mem_chainUnion hlim.bot_lt.ne' hchain.mono
  have hle : ∀ {α}, α < (succ θ).ord → N α ≤ M := fun hα => le_chainUnion hα
  have hcof : (succ θ).ord.cof = succ θ := cof_ord_succ hθ'.le
  -- the cardinality of the union
  have hMc : #M = succ θ := by
    refine le_antisymm (mk_chainUnion_le hsθ (card_ord _).le fun α hα =>
      (hc α hα).card_eq.le.trans (le_succ θ)) ?_
    by_contra hlt
    obtain ⟨α, hα, hMα⟩ := exists_subset_of_card_lt_cof hchain.mono hlim (X := (M : Set U)) subset_rfl
      (by rw [hcof]; exact not_le.1 hlt)
    obtain ⟨c, hcN, hcf⟩ := (hs' α hα).free
    exact hcf.notMem (hMα (hle (hlim.succ_lt hα) hcN))
  -- the centralizers of the protected subgroups
  have hprot : ∀ σ < (succ θ).ord, ∀ x ∈ M, (∀ b ∈ B σ, x * b = b * x) → x ∈ N σ := by
    intro σ hσ x hx hxB
    obtain ⟨β, hβ, hxβ⟩ := hmem.1 hx
    rcases le_or_gt β σ with h | h
    · exact hchain.mono β σ h hσ hxβ
    · refine ((hc β hβ).adm σ h).transporter (B σ) (mem_protectedFam_right le_rfl) x hxβ fun b hb => ?_
      rw [mul_assoc, ← hxB b hb, inv_mul_cancel_left]
      exact (hc σ hσ).le hb
  refine ⟨N, hchain, fun α hα => (hc α hα).card_eq, ?_, hMc, ?_, ?_⟩
  · -- completeness
    refine completeness_criterion hθ hchain (fun α hα => (hc α hα).card_eq) ?_ ?_ ?_
    · -- the centers are trivial
      intro α hα
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨τ, rfl⟩ | hl
      · rw [hN0]
        exact hN₀Z
      · rw [eq_bot_iff]
        intro x hx
        rw [Subgroup.mem_bot, ← Subtype.coe_inj]
        exact (hs' τ ((lt_succ τ).trans hα)).center x x.2 fun y hy =>
          congrArg Subtype.val (Subgroup.mem_center_iff.1 hx ⟨y, hy⟩).symm
      · rw [eq_bot_iff]
        intro x hx
        obtain ⟨β, hβ, hxβ⟩ := (hc α hα).continuous hl x x.2
        rw [Subgroup.mem_bot, ← Subtype.coe_inj]
        have hβ' : succ β < α := hl.succ_lt hβ
        refine (hs' β (hβ.trans hα)).center x (hchain.mono β _ (le_succ β) (hβ'.trans hα) hxβ)
          fun y hy => ?_
        exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hx
          ⟨y, hchain.mono _ α hβ'.le hα hy⟩).symm
    · -- the relation `≤ₜᵣ`
      intro β α hβα hα
      have hadm := (hc α hα).adm β hβα
      exact ⟨hadm.le, fun x hx h => hadm.transporter (N β) (mem_protectedFam_left le_rfl) x hx h⟩
    · -- the non-inner automorphisms
      rintro γ hγ hγcof f hf ⟨F, hF⟩
      have hrig := (hs' γ hγ).rigid hγcof
      have hγ' : succ γ < (succ θ).ord := hlim.succ_lt hγ
      let zM : Fin 5 → M := fun i => ⟨z (succ γ) i, hle hγ' (hrig.1 i)⟩
      let w : Fin 5 → U := fun i => (F (zM i) : U)
      -- a stage containing all the elements `w i`
      obtain ⟨α, hα, hwα⟩ : ∃ α < (succ θ).ord, Set.range w ⊆ N α := by
        refine exists_subset_of_card_lt_cof hchain.mono hlim ?_ ?_
        · rintro _ ⟨i, rfl⟩
          exact (F (zM i)).2
        · rw [hcof]
          exact (mk_lt_aleph0_iff.2 (Set.finite_range w)).trans_le hsθ
      set α' := max α γ with hα'
      have hα'lt : α' < (succ θ).ord := max_lt hα hγ
      obtain ⟨k, hk⟩ := ht α' (N α') hα'lt (hc α' hα'lt).card_eq.le γ (le_max_right _ _) w
        fun i => hchain.mono α α' (le_max_left _ _) hα'lt (hwα ⟨i, rfl⟩)
      obtain ⟨σ, hσγ, hσ, haσ⟩ := ha' α' hα'lt (Sum.inr k) (succ γ) hγ'
      have hγσ : γ < σ := (lt_succ γ).trans_le hσγ
      have hkill := (hs' σ hσ).kill k (by rw [haσ]) γ w (by rw [haσ]; exact hk) hγσ hγcof
      have hσ' : succ σ < (succ θ).ord := hlim.succ_lt hσ
      obtain ⟨A, z', hz'P, hz'N, hz'A, hAB, hcen⟩ := hkill f hf fun i => by
        -- `f` maps the centralizer of `z i` to the centralizer of `w i`
        ext y
        obtain ⟨x, rfl⟩ := f.surjective y
        have h1 : f x ∈ (centralizerIn (N γ) (z (succ γ) i)).map f.toMonoidHom ↔
            x ∈ centralizerIn (N γ) (z (succ γ) i) :=
          ⟨fun ⟨x', hx', h⟩ => by rwa [← f.injective h], fun h => ⟨x, h, rfl⟩⟩
        rw [h1]
        simp only [centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
        have h2 : ((F ⟨x, hle hγ x.2⟩ : M) : U) = f x := hF x ⟨x, hle hγ x.2⟩ rfl
        rw [← h2]
        change _ ↔ ((F ⟨x, hle hγ x.2⟩ * F (zM i) : M) : U) = ((F (zM i) * F ⟨x, hle hγ x.2⟩ : M) : U)
        rw [Subtype.coe_inj, ← map_mul, ← map_mul, F.injective.eq_iff, ← Subtype.coe_inj]
        rfl
      refine ⟨A, z', hle hσ' hz'P, hz'N, hz'A, fun x hx hxA => hcen x ?_ hxA⟩
      exact hprot (succ σ) hσ' x hx fun b hb => hxA b (hAB ▸ hb)
  · -- the abelian subgroups
    exact limit_abBound hκ hlim hchain (fun α hα => (hc α hα).abBound)
      fun α β hαβ hβ C hC hcomm hsm x hx hxC =>
        ((hc β hβ).adm α hαβ).centralizer C hC hcomm hsm x hx hxC
  · -- the extension problems
    intro α hα l
    obtain ⟨σ, -, hσ, haσ⟩ := ha' α hα (Sum.inl l) 0 hlim.bot_lt
    obtain ⟨j, hj, hjK, hjP⟩ : (T (N α) l).SolvedIn (N (succ σ)) := by
      have := (hs' σ hσ).task l (by rw [haσ])
      rwa [haσ] at this
    exact ⟨j, hj, hjK, hjP.trans (hle (hlim.succ_lt hσ))⟩

end ECGroups
