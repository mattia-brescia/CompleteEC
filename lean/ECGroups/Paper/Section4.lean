/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Construction.Steps

/-!
# Section 4 of the paper: separating non-inner automorphisms
-/

open Cardinal Function

universe u v

namespace ECGroups

/-- The observation after Definition 4.1: if `H` has the `χ`-free extension property and `K ≤ H` has
cardinality less than `χ`, then the elements of `H` which are free over `K` generate `H`. -/
theorem def_FR_remark {U : Type u} [Group U] (χ : Cardinal.{u}) (H K : Subgroup U)
    (hH : FreeExtensionProperty χ H) (hK : K ≤ H) (hKc : #K < χ) :
    Subgroup.closure {c : U | c ∈ H ∧ FreeOver K c} = H :=
  hH.closure_eq hK hKc

/-- In `A ∗ F(c, d)` the element `c` is free over `A`, and `d` is free over `⟨A, c⟩`. -/
private theorem freeOver_coprod_freeGroup (A : Type u) [Group A] :
    letI K := (Monoid.Coprod.inl : A →* Monoid.Coprod A (FreeGroup (Fin 2))).range
    FreeOver K (Monoid.Coprod.inr (FreeGroup.of 0)) ∧
      FreeOver (K ⊔ Subgroup.zpowers (Monoid.Coprod.inr (FreeGroup.of 0)))
        (Monoid.Coprod.inr (FreeGroup.of 1)) := by
  have hι : Injective (Monoid.Coprod.inl : A →* Monoid.Coprod A (FreeGroup (Fin 2))) :=
    Monoid.Coprod.inl_injective
  let e := (MonoidHom.ofInjective hι).coprodCongr (MulEquiv.refl (FreeGroup (Fin 2)))
  have he : Monoid.Coprod.lift (Subgroup.subtype _) (FreeGroup.lift
      ![Monoid.Coprod.inr (FreeGroup.of 0), Monoid.Coprod.inr (FreeGroup.of 1)]) = e.symm.toMonoidHom :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun k => (MonoidHom.apply_ofInjective_symm hι k).symm)
      (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [e])
  exact injective_lift_pair_iff.1 (he ▸ e.symm.injective)

/-- **Lemma 4.2** (`lem:pair-normal-form`). Let `A` be a group and let `G = A ∗ F(c, d)`. Suppose that
`u ∈ (A ∗ ⟨c⟩) \ A` and `v ∈ (A ∗ ⟨d⟩) \ A` satisfy `u v ∈ A ∗ ⟨c d⟩` and `v u ∈ A ∗ ⟨d c⟩`. Then there exist
`p, q ∈ A` such that `u = p c q` and `v = q⁻¹ d p⁻¹`. -/
theorem lem_pair_normal_form (A : Type u) [Group A]
    (ι : A →* Monoid.Coprod A (FreeGroup (Fin 2))) (hι : ι = Monoid.Coprod.inl)
    (c d : Monoid.Coprod A (FreeGroup (Fin 2)))
    (hc : c = Monoid.Coprod.inr (FreeGroup.of 0)) (hd : d = Monoid.Coprod.inr (FreeGroup.of 1))
    (u v : Monoid.Coprod A (FreeGroup (Fin 2)))
    (hu : u ∈ ι.range ⊔ Subgroup.zpowers c) (huA : u ∉ ι.range)
    (hv : v ∈ ι.range ⊔ Subgroup.zpowers d) (hvA : v ∉ ι.range)
    (huv : u * v ∈ ι.range ⊔ Subgroup.zpowers (c * d))
    (hvu : v * u ∈ ι.range ⊔ Subgroup.zpowers (d * c)) :
    ∃ p q : A, u = ι p * c * ι q ∧ v = (ι q)⁻¹ * d * (ι p)⁻¹ := by
  subst hι hc hd
  obtain ⟨hc, hd⟩ := freeOver_coprod_freeGroup A
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hu', hv'⟩ := pair_normal_form hc hd hu huA hv hvA huv hvu
  exact ⟨p, q, hu', hv'⟩

section

variable {U : Type u} [Group U]

/-- **Lemma 4.3** (`lem:generic-escape`). Let `χ > ℵ₀` and let `H ≤ G` be such that `H ≤ₜᵣ G` and `H` has the
`χ`-free extension property. Let `f ∈ Aut(H)` be non-inner, let `A ≤ K ≤ H` with `|K| < χ`, and let `g ∈ G`.
Then there is an element `c ∈ H` of infinite order such that `⟨K, c⟩ = K ∗ ⟨c⟩` and
`g⁻¹ f(c) g ∉ A ∗ ⟨c⟩`. -/
theorem lem_generic_escape (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (htr : H ≤ₜᵣ G)
    (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) (A K : Subgroup U)
    (hAK : A ≤ K) (hKH : K ≤ H) (hK : #K < χ) (g : U) (hg : g ∈ G) :
    ∃ c : H, FreeOver K (c : U) ∧ g⁻¹ * (f c : U) * g ∉ A ⊔ Subgroup.zpowers (c : U) :=
  generic_escape hχ htr hH f hf hAK hKH hK hg

/-- **Lemma 4.4** (`lem:separation`). Let `χ > ℵ₀` and let `H ≤ G` be groups of cardinality `χ`.
Assume that `H ≤ₜᵣ G` and that `H` has the `χ`-free extension property. Let `f ∈ Aut(H)` be non-inner, and let
`(B j)` be a family of at most `χ` subgroups of `G`, each of cardinality `χ`. Then there is a subgroup
`A ≤ H`, free of rank `χ`, such that (i) `C_G(f(A)) ⊆ H`; (ii) `g⁻¹ f(A) g ≰ A` for every `g ∈ G`;
(iii) `g⁻¹ (B j) g ≰ A` for every `j` and every `g ∈ G`. -/
theorem lem_separation (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (hG : #G = χ)
    (htr : H ≤ₜᵣ G) (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) {J : Type u}
    (hJ : #J ≤ χ) (B : J → Subgroup U) (_hB : ∀ j, B j ≤ G) (hBc : ∀ j, #(B j) = χ) :
    ∃ A : Subgroup H, IsFreeOfRank A χ ∧
      G ⊓ Subgroup.centralizer (autImage f A) ≤ H ∧
      (∀ g ∈ G, ¬ ∀ a ∈ autImage f A, g⁻¹ * a * g ∈ A.map H.subtype) ∧
      ∀ j, ∀ g ∈ G, ¬ ∀ b ∈ B j, g⁻¹ * b * g ∈ A.map H.subtype := by
  obtain ⟨A, hA, hcen, hAA, hBA⟩ := separation hχ hG htr hH f hf hJ B hBc
  exact ⟨A, hA, fun x hx => hcen x hx.1 fun a ha => (hx.2 a ha).symm, hAA, hBA⟩

/-- **Lemma 4.6** (`lem:rigid-family`). Let `χ > ℵ₀` and let `H ≤ G` be groups of cardinality `χ`,
where `H` has the `χ`-free extension property. Let `(B j)` be a family of at most `χ` subgroups of `G`, each
of cardinality `χ`. Then there exist five free subgroups `D₁, …, D₅` of `H` such that `(B j) ^ g ≰ D i` for
all `j`, `g ∈ G` and `i`, and the only automorphism `f` of `H` satisfying `f(D i) = D i` for every `i` is the
identity. -/
theorem lem_rigid_family (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (hG : #G = χ)
    (_hHG : H ≤ G) (hH : FreeExtensionProperty χ H) {J : Type u} (hJ : #J ≤ χ) (B : J → Subgroup U)
    (_hB : ∀ j, B j ≤ G) (hBc : ∀ j, #(B j) = χ) :
    ∃ D : Fin 5 → Subgroup H, (∀ i, IsFreeGroup (D i)) ∧
      (∀ i j, ∀ g ∈ G, ¬ ∀ b ∈ B j, g⁻¹ * b * g ∈ (D i).map H.subtype) ∧
      ∀ f : MulAut H, (∀ i, (D i).map f.toMonoidHom = D i) → f = 1 :=
  rigid_family hχ hG hH hJ B hBc

end

section Transport

variable {G P U : Type u} [Group G] [Group P] [Group U]

/-- Smallness is invariant under embeddings. -/
private theorem isSmallIn_map_iff {f : G →* U} (hf : Injective f) {X : Set G} {K : Subgroup G} :
    IsSmallIn (f '' X) (K.map f) ↔ IsSmallIn X K := by
  constructor <;> rintro ⟨Q, hQK, hQ, hX⟩
  · have hQf : (Q.comap f).map f = Q := Subgroup.map_comap_eq_self (hQK.trans (K.map_le_range f))
    refine ⟨Q.comap f, (Subgroup.map_le_map_iff_of_injective hf).1 (hQf.trans_le hQK), ?_,
      Set.image_subset_iff.1 hX⟩
    exact (isMulFG_congr ((Q.comap f).equivMapOfInjective f hf)).2 (hQf.symm ▸ hQ)
  · exact ⟨Q.map f, Subgroup.map_mono hQK, inferInstance, Set.image_mono hX⟩

/-- The abelian subgroups of `f(G)` are countable if and only if the same is true for `G`. -/
private theorem abBound_range_iff {f : G →* U} (hf : Injective f) :
    AbBound ℵ₀ f.range ↔ ∀ D : Subgroup G, IsMulCommutative D → Countable D := by
  refine ⟨fun h D _ => ?_, fun h D hD hcomm => ?_⟩
  · have hD := h (D.map f) (D.map_le_range f) fun x hx y hy => (D.map f).le_centralizer hy x hx
    exact mk_le_aleph0_iff.1 ((mk_congr (D.equivMapOfInjective f hf).toEquiv).trans_le hD)
  · have : IsMulCommutative D :=
      Subgroup.le_centralizer_iff_isMulCommutative.1 fun y hy x hx => hcomm x hx y hy
    have := h (D.comap f) (Subgroup.comap_injective_isMulCommutative D hf)
    rw [← Subgroup.map_comap_eq_self hD]
    exact mk_le_aleph0_iff.2 (((D.comap f).equivMapOfInjective f hf).toEquiv.countable_iff.1 this)

/-- An element of `G` whose image centralizes the image of `C` centralizes `C`. -/
private theorem mem_centralizer_of_map {f : G →* U} (hf : Injective f) {C : Set G} {g : G}
    (hg : f g ∈ Subgroup.centralizer (f '' C)) : g ∈ Subgroup.centralizer C := fun c hc =>
  hf (by simpa using hg (f c) ⟨c, hc, rfl⟩)

/-- Let `e : G → P` and `f : P → U` be embeddings such that the image of `P` in `U` is an admissible extension
of the image of `G`. Then `P`, as an extension of `e(G)`, has the properties listed in Propositions 4.5
and 4.7. -/
private theorem embedding_of_adm {e : G →* P} (he : Injective e) {f : P →* U} (hf : Injective f)
    {𝓑 : Set (Subgroup U)} (h : Adm ℵ₀ 𝓑 (f.comp e).range f.range) :
    e.range ≤ₛₘ ⊤ ∧
      ((∀ D : Subgroup G, IsMulCommutative D → Countable D) →
        ∀ D : Subgroup P, IsMulCommutative D → Countable D) ∧
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
        Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e) ∧
      ∀ B : Subgroup G, B.map (f.comp e) ∈ 𝓑 →
        (∀ x : P, (∀ b ∈ B, x⁻¹ * e b * x ∈ e.range) → x ∈ e.range) ∧
        (B ≤ₜᵣ ⊤ → B.map e ≤ₜᵣ ⊤) ∧
        ∀ R : Subgroup G, Subgroup.centralizer B ≤ R → Subgroup.centralizer (B.map e) ≤ R.map e := by
  have hfe : Injective (f.comp e) := hf.comp he
  have hmem : ∀ x : P, f x ∈ (f.comp e).range → x ∈ e.range := fun x ⟨g, hg⟩ => ⟨g, hf hg⟩
  refine ⟨⟨le_top, fun X hX hs => ?_⟩, fun hG => ?_, fun C hcomm hC => ?_, fun B hB => ?_⟩
  · rw [← MonoidHom.map_range, MonoidHom.range_eq_map f] at h
    exact (isSmallIn_map_iff hf).1 (kSmall_aleph0_iff.1 (h.small _ (Set.image_mono hX)
      (kSmall_aleph0_iff.2 ((isSmallIn_map_iff hf).2 hs))))
  · exact (abBound_range_iff hf).1 (h.abBound ((abBound_range_iff hfe).2 hG))
  · refine le_antisymm (fun x hx => ?_) (Subgroup.map_centralizer_le_centralizer_image C e)
    obtain ⟨g, rfl⟩ : x ∈ e.range := by
      refine hmem x (h.centralizer (f.comp e '' C) ?_ ?_ ?_ (f x) ⟨x, rfl⟩ ?_)
      · rintro _ ⟨c, -, rfl⟩
        exact ⟨c, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
        rw [← map_mul, hcomm c hc d hd, map_mul]
      · rwa [kSmall_aleph0_iff, MonoidHom.range_eq_map, isSmallIn_map_iff hfe]
      · rintro _ ⟨c, hc, rfl⟩
        simpa using (congrArg f (hx (e c) ⟨c, hc, rfl⟩)).symm
    exact ⟨g, mem_centralizer_of_map he hx, rfl⟩
  · have htr : ∀ x : P, (∀ b ∈ B, x⁻¹ * e b * x ∈ e.range) → x ∈ e.range := by
      refine fun x hx => hmem x (h.transporter _ hB (f x) ⟨x, rfl⟩ ?_)
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨g, hg⟩ := hx b hb
      exact ⟨g, by simp [hg]⟩
    refine ⟨htr, fun hBG => ⟨le_top, fun x _ hx => ?_⟩, fun R hR x hx => ?_⟩
    · obtain ⟨g, rfl⟩ := htr x fun b hb => B.map_le_range e (hx (e b) ⟨b, hb, rfl⟩)
      refine ⟨g, hBG.2 g trivial fun b hb => ?_, rfl⟩
      exact (Subgroup.mem_map_iff_mem he).1 (by simpa using hx (e b) ⟨b, hb, rfl⟩)
    · obtain ⟨g, rfl⟩ := htr x fun b hb => ⟨b, by
        rw [mul_assoc, hx (e b) ⟨b, hb, rfl⟩, inv_mul_cancel_left]⟩
      exact ⟨g, hR (mem_centralizer_of_map he hx), rfl⟩

end Transport

/-- **Proposition 4.5** (`prop:automorphism-extension`). Let `χ > ℵ₀` and let `H ≤ G` be groups of
cardinality `χ`. Assume that `H ≤ₜᵣ G` and that `H` has the `χ`-free extension property. Let `f ∈ Aut(H)` be
non-inner, and let `(B j)` be a family of at most `χ` subgroups of `G`, each of cardinality `χ`. Then there
are a free subgroup `A ≤ H` of rank `χ`, an element `z` of infinite order and an extension
`P = G *_A (A × ⟨z⟩)` such that: (i) `G ≤ₛₘ P`; (ii) every abelian subgroup of `P` is countable, provided the
same is true in `G`; (iii) `C_P(f(A)) ⊆ H`; (iv) for every `j`: (a) if `B j ≤ₜᵣ G`, then `B j ≤ₜᵣ P`; (b) if
`C_G(B j) ⊆ R ≤ G`, then `C_P(B j) ⊆ R`; (v) if `C ⊆ G` is abelian and non-small in `G`, then
`C_P(C) = C_G(C)`. -/
theorem prop_automorphism_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G]
    (hG : #G = χ) (H : Subgroup G) (htr : H ≤ₜᵣ ⊤) (hH : FreeExtensionProperty χ H) (f : MulAut H)
    (hf : ¬ IsInner f) {J : Type u} (hJ : #J ≤ χ) (B : J → Subgroup G) (hBc : ∀ j, #(B j) = χ) :
    ∃ A : Subgroup H, IsFreeOfRank A χ ∧
      ∃ (P : Type u) (_ : Group P) (e : G →* P) (z : P), Injective e ∧
        IsCentralizerExtension e.range ((A.map H.subtype).map e) z ∧
        e.range ⊔ Subgroup.zpowers z = ⊤ ∧
        e.range ≤ₛₘ ⊤ ∧
        ((∀ D : Subgroup G, IsMulCommutative D → Countable D) →
          ∀ D : Subgroup P, IsMulCommutative D → Countable D) ∧
        Subgroup.centralizer ((autImage f A).map e) ≤ H.map e ∧
        (∀ j, (B j ≤ₜᵣ ⊤ → (B j).map e ≤ₜᵣ ⊤) ∧
          ∀ R : Subgroup G, Subgroup.centralizer (B j) ≤ R →
            Subgroup.centralizer ((B j).map e) ≤ R.map e) ∧
        ∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
          Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e := by
  obtain ⟨A, hA, hcenA, hAA, hBA⟩ := separation (G := (⊤ : Subgroup G)) hχ
    ((mk_congr Subgroup.topEquiv.toEquiv).trans hG) htr hH f hf hJ B hBc
  obtain ⟨P, _, e, z, he, hz, htop⟩ := exists_isCentralizerExtension G (A.map H.subtype)
  have hfree : IsFreeGroup ((A.map H.subtype).map e) :=
    isFreeOfRank_isFreeGroup (isFreeOfRank_of_equiv ((A.equivMapOfInjective _ H.subtype_injective).trans
      ((A.map H.subtype).equivMapOfInjective e he)) hA)
  have key : ∀ B : Subgroup G, (∀ g ∈ (⊤ : Subgroup G), ¬ ∀ b ∈ B, g⁻¹ * b * g ∈ A.map H.subtype) →
      B.map e ≤ e.range ∧ ∀ g ∈ e.range, ¬ ∀ b ∈ B.map e, g⁻¹ * b * g ∈ (A.map H.subtype).map e := by
    refine fun B hB => ⟨B.map_le_range e, ?_⟩
    rintro _ ⟨g, rfl⟩ h
    exact hB g trivial fun b hb => (Subgroup.mem_map_iff_mem he).1 (by simpa using h (e b) ⟨b, hb, rfl⟩)
  have hadm : Adm ℵ₀ {B | B ≤ e.range ∧ ∀ g ∈ e.range, ¬ ∀ b ∈ B, g⁻¹ * b * g ∈ (A.map H.subtype).map e}
      e.range ⊤ := by
    rw [← htop]
    exact Adm.of_isCentralizerExtension le_rfl hz hfree fun B hB => hB
  obtain ⟨hsm, hab, hcen, hB⟩ := embedding_of_adm he (f := MonoidHom.id P) injective_id
    (by rwa [MonoidHom.id_comp, MonoidHom.range_eq_top (f := MonoidHom.id P).2 surjective_id])
  exact ⟨A, hA, P, inferInstance, e, z, he, hz, htop, hsm, hab,
    (hB _ (key _ hAA)).2.2 H fun x hx => hcenA x trivial fun a ha => (hx a ha).symm,
    fun j => (hB _ (key _ (hBA j))).2, hcen⟩

/-- The assertion at the beginning of Section 4, deduced from Proposition 4.5: under the hypotheses of this
proposition, `G` has an extension `P` such that the non-inner automorphism `f` of `H` does not extend to an
automorphism of `P`. -/
theorem exists_extension_not_extends (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (htr : H ≤ₜᵣ ⊤) (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) :
    ∃ (P : Type u) (_ : Group P) (e : G →* P), Injective e ∧
      ∀ F : MulAut P, ¬ ∀ h : H, F (e h) = e (f h) := by
  obtain ⟨A, -, P, _, e, z, he, hz, -, -, -, hcen, -, -⟩ :=
    prop_automorphism_extension χ hχ G hG H htr hH f hf (J := PEmpty.{u + 1}) (by simp)
      (fun j => j.elim) fun j => j.elim
  refine ⟨P, inferInstance, e, he, fun F hF => hz.notMem ?_⟩
  -- `F z` centralizes `f(A)`, and hence belongs to `H`
  have hFz : F z ∈ Subgroup.centralizer ((autImage f A).map e : Set P) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    have h := congrArg F (hz.comm (e a) ⟨a, ⟨a, ha, rfl⟩, rfl⟩)
    rw [map_mul, map_mul, hF] at h
    exact h.symm
  obtain ⟨h, hh, hFz⟩ := hcen hFz
  refine ⟨_, F.injective (a₁ := e (f.symm ⟨h, hh⟩ : H)) ?_⟩
  rw [hF, MulEquiv.apply_symm_apply]
  exact hFz

/-- The free extension property is invariant under embeddings. -/
private theorem freeExtensionProperty_map {G U : Type u} [Group G] [Group U] {χ : Cardinal.{u}}
    {H : Subgroup G} (hH : FreeExtensionProperty χ H) {j : G →* U} (hj : Injective j) :
    FreeExtensionProperty χ (H.map j) := by
  refine ⟨(mk_congr (H.equivMapOfInjective j hj).toEquiv).symm.trans hH.card_eq, fun X hX hXc => ?_⟩
  have hXj : j '' (j ⁻¹' X) = X :=
    Set.image_preimage_eq_of_subset fun x hx => H.map_le_range j (hX hx)
  have hXH : j ⁻¹' X ⊆ H := fun x hx => (Subgroup.mem_map_iff_mem hj).1 (hX hx)
  have hfree : ∀ c, FreeOver (Subgroup.closure X) (j c) ↔ FreeOver (Subgroup.closure (j ⁻¹' X)) c := by
    intro c
    rw [← FreeOver.map_iff hj, MonoidHom.map_closure, hXj]
  have himage : {c : U | c ∈ H.map j ∧ FreeOver (Subgroup.closure X) c} =
      j '' {c : G | c ∈ H ∧ FreeOver (Subgroup.closure (j ⁻¹' X)) c} := by
    ext c
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      exact ⟨c, ⟨hc, (hfree c).1 h⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, (hfree c).2 h⟩
  rw [himage, mk_image_eq hj]
  exact hH.card_freeOver _ hXH ((mk_preimage_of_injective j X hj).trans_lt hXc)

/-- If `f(S) = S`, then the automorphism of `H'` which corresponds to `f` under an isomorphism `φ : H → H'`
leaves `T = φ(S)` invariant. -/
private theorem map_mulAutCongr {H H' : Type u} [Group H] [Group H'] (φ : H ≃* H') {f : MulAut H}
    {S : Subgroup H} (hS : S.map f.toMonoidHom = S) {T : Subgroup H'} (hT : ∀ h, φ h ∈ T ↔ h ∈ S) :
    T.map (MulAut.congr φ f).toMonoidHom = T := by
  have hTS : T = S.map φ.toMonoidHom := by
    ext x
    obtain ⟨h, rfl⟩ := φ.surjective x
    exact (hT h).trans (Subgroup.mem_map_iff_mem φ.injective).symm
  have hφ : (MulAut.congr φ f).toMonoidHom.comp φ.toMonoidHom = φ.toMonoidHom.comp f.toMonoidHom := by
    ext h
    simp
  rw [hTS, Subgroup.map_map, hφ, ← Subgroup.map_map, hS]

/-- **Proposition 4.7** (`prop:rigid-extension`). Let `χ > ℵ₀` and let `H ≤ G` be groups of
cardinality `χ`, where `H` has the `χ`-free extension property. Let `(B j)` be a family of at most `χ`
subgroups of `G`, each of cardinality `χ`. Then there is a group `E ≥ G` of cardinality `χ` containing five
elements `z₁, …, z₅` such that the only automorphism `f` of `H` satisfying `f(C_H(z i)) = C_H(z i)` for every
`i` is the identity. Moreover: (i) `G ≤ₛₘ E`; (ii) every abelian subgroup of `E` is countable, provided the
same is true in `G`; (iii) if `C ⊆ G` is abelian and non-small in `G`, then `C_E(C) = C_G(C)`; (iv) if
`x ∈ E` and `(B j) ^ x ≤ G` for some `j`, then `x ∈ G`. In particular, if `B j ≤ₜᵣ G`, then `B j ≤ₜᵣ E`, and
if `C_G(B j) ⊆ R ≤ G`, then `C_E(B j) ⊆ R`. -/
theorem prop_rigid_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (hH : FreeExtensionProperty χ H) {J : Type u} (hJ : #J ≤ χ)
    (B : J → Subgroup G) (hBc : ∀ j, #(B j) = χ) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E) (z : Fin 5 → E), Injective e ∧ #E = χ ∧
      (∀ f : MulAut H,
        (∀ i, ((Subgroup.centralizer {z i}).comap (e.comp H.subtype)).map f.toMonoidHom =
          (Subgroup.centralizer {z i}).comap (e.comp H.subtype)) → f = 1) ∧
      e.range ≤ₛₘ ⊤ ∧
      ((∀ D : Subgroup G, IsMulCommutative D → Countable D) →
        ∀ D : Subgroup E, IsMulCommutative D → Countable D) ∧
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
        Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e) ∧
      (∀ x : E, ∀ j, (∀ b ∈ B j, x⁻¹ * e b * x ∈ e.range) → x ∈ e.range) ∧
      ∀ j, (B j ≤ₜᵣ ⊤ → (B j).map e ≤ₜᵣ ⊤) ∧
        ∀ R : Subgroup G, Subgroup.centralizer (B j) ≤ R →
          Subgroup.centralizer ((B j).map e) ≤ R.map e := by
  obtain ⟨U, _, ⟨amb⟩⟩ := exists_ambient χ hχ.le
  obtain ⟨i, hi, higood⟩ := amb.exists_embedding hχ.le G hG.le
  have hic : #i.range = χ := (mk_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans hG
  obtain ⟨P, z, -, hPc, hadm, hz, hfix⟩ := amb.exists_rigid le_rfl hχ higood hic (H.map_le_range i)
    (freeExtensionProperty_map hH hi) (𝓑 := Set.range fun k => (B k).map i) (mk_range_le.trans hJ) <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨(B k).map_le_range i,
        (mk_congr ((B k).equivMapOfInjective i hi).toEquiv).symm.trans (hBc k)⟩
  obtain ⟨e, rfl⟩ : ∃ e : G →* P, P.subtype.comp e = i :=
    ⟨i.codRestrict P fun g => hadm.le ⟨g, rfl⟩, rfl⟩
  have he : Injective e := Injective.of_comp (f := P.subtype) hi
  obtain ⟨hsm, hab, hcen, hB⟩ := embedding_of_adm he P.subtype_injective (by rwa [P.range_subtype])
  have hB' := fun k => hB (B k) ⟨k, rfl⟩
  refine ⟨P, inferInstance, e, fun k => ⟨z k, hz k⟩, he, hPc, fun f hf => ?_, hsm, hab, hcen,
    fun x k => (hB' k).1 x, fun k => (hB' k).2⟩
  let φ := H.equivMapOfInjective _ hi
  refine (MulEquiv.map_eq_one_iff (MulAut.congr φ)).1 (hfix _ fun k => map_mulAutCongr φ (hf k) fun h => ?_)
  simp [centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    Subtype.ext_iff, φ]

/-! ### The five elements determine the automorphisms -/

/-- Let `E` be an overgroup of `G ≥ H` and let `z i` be elements of `E` such that the identity is the only
automorphism of `H` which leaves invariant all the centralizers `C_H(z i)`. Then two automorphisms of an
overgroup `W` of `E` which leave `H` invariant and coincide on the elements `z i` coincide on `H`. -/
theorem eq_on_of_rigid {G E : Type u} {W : Type v} [Group G] [Group E] [Group W] {ι : Type*} {H : Subgroup G}
    {e : G →* E} (he : Injective e) {z : ι → E}
    (hz : ∀ f : MulAut H,
      (∀ i, ((Subgroup.centralizer {z i}).comap (e.comp H.subtype)).map f.toMonoidHom =
        (Subgroup.centralizer {z i}).comap (e.comp H.subtype)) → f = 1)
    {j : E →* W} (hj : Injective j) {F F' : MulAut W}
    (hF : (H.map (j.comp e)).map F.toMonoidHom = H.map (j.comp e))
    (hF' : (H.map (j.comp e)).map F'.toMonoidHom = H.map (j.comp e))
    (hFF' : ∀ i, F (j (z i)) = F' (j (z i))) : ∀ h ∈ H, F (j (e h)) = F' (j (e h)) := by
  -- the automorphism `F'⁻¹ F` leaves `H` invariant and fixes the elements `z i`
  set D : MulAut W := F'⁻¹ * F with hD
  have hDz : ∀ i, D (j (z i)) = j (z i) := fun i => by
    rw [hD, MulAut.mul_apply, hFF' i, MulAut.inv_apply_self]
  have hDH : (H.map (j.comp e)).map D.toMonoidHom = H.map (j.comp e) := by
    have h1 : D.toMonoidHom = (F'⁻¹ : MulAut W).toMonoidHom.comp F.toMonoidHom := rfl
    have h2 : (F'⁻¹ : MulAut W).toMonoidHom.comp F'.toMonoidHom = MonoidHom.id W := by
      ext x
      exact MulAut.inv_apply_self W F' x
    rw [h1, ← Subgroup.map_map, hF, ← hF', Subgroup.map_map, h2, Subgroup.map_id, hF']
  -- it induces an automorphism `f` of `H`
  let ε : H ≃* H.map (j.comp e) := H.equivMapOfInjective _ (hj.comp he)
  have hε : ∀ h : H, (ε h : W) = j (e h) := fun h => rfl
  let D' : H.map (j.comp e) ≃* H.map (j.comp e) :=
    (D.subgroupMap (H.map (j.comp e))).trans (MulEquiv.subgroupCongr hDH)
  have hD' : ∀ x, (D' x : W) = D x := fun x => rfl
  let f : MulAut H := (ε.trans D').trans ε.symm
  have hf : ∀ h : H, j (e (f h)) = D (j (e h)) := fun h => by
    rw [← hε, ← hε, ← hD']
    exact congrArg Subtype.val (ε.apply_symm_apply _)
  have hf1 : f = 1 := by
    refine hz f fun i => ?_
    have key : ∀ h : H, f h ∈ (Subgroup.centralizer {z i}).comap (e.comp H.subtype) ↔
        h ∈ (Subgroup.centralizer {z i}).comap (e.comp H.subtype) := fun h => by
      simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, MonoidHom.comp_apply,
        Subgroup.coe_subtype]
      rw [← commute_map_iff hj, ← commute_map_iff hj (x := e h), hf]
      conv_lhs => rw [← hDz i]
      exact commute_map_iff D.injective
    ext h
    obtain ⟨h', rfl⟩ := f.surjective h
    rw [key]
    exact ⟨fun ⟨x, hx, hxh⟩ => by rwa [← f.injective hxh], fun h => ⟨h', h, rfl⟩⟩
  intro h hh
  have h1 := hf ⟨h, hh⟩
  rw [hf1] at h1
  have h2 : F' (D (j (e h))) = F (j (e h)) := by
    rw [hD, MulAut.mul_apply, MulAut.apply_inv_self]
  rw [← h2, ← h1]
  rfl

/-- **The five elements** of the abstract and of the introduction. Let `H ≤ G` be groups of cardinality `χ >
ℵ₀`, where `H` has the `χ`-free extension property. Then there is a group `E ≥ G` of cardinality `χ`
containing five elements `z₁, …, z₅` such that, in every overgroup `W` of `E`, two automorphisms which leave
`H` invariant and coincide on `z₁, …, z₅` coincide on `H`. -/
theorem rigid_extension_determines (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (hH : FreeExtensionProperty χ H) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E) (z : Fin 5 → E), Injective e ∧ #E = χ ∧
      ∀ (W : Type v) [Group W] (j : E →* W), Injective j → ∀ F F' : MulAut W,
        (H.map (j.comp e)).map F.toMonoidHom = H.map (j.comp e) →
        (H.map (j.comp e)).map F'.toMonoidHom = H.map (j.comp e) →
        (∀ i, F (j (z i)) = F' (j (z i))) → ∀ h ∈ H, F (j (e h)) = F' (j (e h)) := by
  obtain ⟨E, _, e, z, he, hE, hz, -⟩ := prop_rigid_extension χ hχ G hG H hH (J := PEmpty.{u + 1})
    (by simp) (fun j => j.elim) fun j => j.elim
  exact ⟨E, inferInstance, e, z, he, hE, fun W _ j hj F F' hF hF' h => eq_on_of_rigid he hz hj hF hF' h⟩

end ECGroups
