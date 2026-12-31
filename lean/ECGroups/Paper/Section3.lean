/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Amalgam.Presentation
import ECGroups.Construction.ECExtension

/-!
# Section 3 of the paper: preservation under amalgamated products

In the statements on amalgamated products, `G`, `L` and `K` are subgroups of a group `U` with
`⟨G, L⟩ = G *_K L`.
-/

open Cardinal Function Monoid Order

universe u

namespace ECGroups

section

variable {U : Type u} [Group U] {G L K A : Subgroup U} {z : U}

/-- The bound on the cardinality of abelian subgroups, in terms of the class `IsMulCommutative`. -/
private theorem abBound_iff_le {τ : Cardinal.{u}} :
    AbBound τ G ↔ ∀ D : Subgroup U, D ≤ G → IsMulCommutative D → #D ≤ τ :=
  forall₂_congr fun D _ => imp_congr_left
    ⟨fun h => Subgroup.le_centralizer_iff_isMulCommutative.1 fun _ hy _ hx => h _ hx _ hy,
      fun _ x hx _ hy => D.le_centralizer hy x hx⟩

/-- The abelian subgroups of `G` are countable. -/
private theorem abBound_aleph0_iff_le :
    AbBound ℵ₀ G ↔ ∀ D : Subgroup U, D ≤ G → IsMulCommutative D → Countable D := by
  simp_rw [abBound_iff_le, mk_le_aleph0_iff]

/-- **Lemma 3.1** (`lem:first-edge`). Let `P = G *_K L` and let `X ⊆ G`. If `x ∈ P \ G` and `x⁻¹ X x ⊆ G`,
then `X ⊆ g⁻¹ K g` for some `g ∈ G`. -/
theorem lem_first_edge (h : IsAmalgam G L K) (X : Set U) (hX : X ⊆ G) (x : U) (hx : x ∈ G ⊔ L)
    (hxG : x ∉ G) (hconj : ∀ y ∈ X, x⁻¹ * y * x ∈ G) :
    ∃ g ∈ G, ∀ y ∈ X, ∃ k ∈ K, y = g⁻¹ * k * g := by
  obtain ⟨g, hg, hgX⟩ := h.first_edge hX hx hxG hconj
  exact ⟨g, hg, fun y hy => ⟨g * y * g⁻¹, hgX y hy, by group⟩⟩

/-- **Lemma 3.2** (`lem:abelian-amalgam`). Let `τ` be an infinite cardinal and let `P = G *_K L`. If every
abelian subgroup of `G` and of `L` has cardinality at most `τ`, then every abelian subgroup of `P` has
cardinality at most `τ`. -/
theorem lem_abelian_amalgam (τ : Cardinal.{u}) (hτ : ℵ₀ ≤ τ) (h : IsAmalgam G L K)
    (hG : ∀ D : Subgroup U, D ≤ G → IsMulCommutative D → #D ≤ τ)
    (hL : ∀ D : Subgroup U, D ≤ L → IsMulCommutative D → #D ≤ τ) :
    ∀ D : Subgroup U, D ≤ G ⊔ L → IsMulCommutative D → #D ≤ τ :=
  abBound_iff_le.1 (h.abBound hτ (abBound_iff_le.2 hG) (abBound_iff_le.2 hL))

/-- **Proposition 3.3** (`prop:finite-amalgam`). Let `P = G *_K L`, where `K` and `L` are finitely generated.
Then (i) `G ≤ₛₘ P`; (ii) if `B ≤ G` is uncountable, `x ∈ P` and `B ^ x ≤ G`, then `x ∈ G`; (iii) if `C ⊆ G` is
non-small in `G`, then `C_P(C) ⊆ G`; (iv) if every abelian subgroup of `G` is countable, then every abelian
subgroup of `P` is countable. -/
theorem prop_finite_amalgam (h : IsAmalgam G L K) (hK : K.FG) (hL : L.FG) :
    G ≤ₛₘ G ⊔ L ∧
    (∀ B : Subgroup U, B ≤ G → ¬ Countable B → ∀ x ∈ G ⊔ L, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (∀ C : Set U, C ⊆ G → ¬ IsSmallIn C G → ∀ x ∈ G ⊔ L, (∀ c ∈ C, x * c = c * x) → x ∈ G) ∧
    ((∀ D : Subgroup U, D ≤ G → IsMulCommutative D → Countable D) →
      ∀ D : Subgroup U, D ≤ G ⊔ L → IsMulCommutative D → Countable D) := by
  have hK' : KGen ℵ₀ K := kGen_aleph0_iff.2 hK
  have hL' : KGen ℵ₀ L := kGen_aleph0_iff.2 hL
  refine ⟨⟨le_sup_left, fun X hX hs => ?_⟩, fun B hB hBc x hx hconj => ?_, fun C hC hCs x hx hcomm => ?_,
    fun hG => ?_⟩
  · exact kSmall_aleph0_iff.1 (h.kSmall le_rfl hK' hX (kSmall_aleph0_iff.2 hs))
  · rw [← mk_le_aleph0_iff, not_le] at hBc
    exact h.mem_of_card_lt hB ((hK'.card_le le_rfl).trans_lt hBc) hx hconj
  · by_contra hxG
    obtain ⟨g, hg, hgC⟩ := h.first_edge hC hx hxG fun c hc => by
      rw [mul_assoc, ← hcomm c hc, inv_mul_cancel_left]
      exact hC hc
    exact hCs (kSmall_aleph0_iff.1 (KSmall.of_conj hK' h.le_left hg hgC))
  · exact abBound_aleph0_iff_le.1 (h.abBound le_rfl (abBound_aleph0_iff_le.2 hG)
      (abBound_of_card_le (hL'.card_le le_rfl)))

/-- **Proposition 3.4** (`prop:small-amalgam`). Let `P = G *_K L`. If `B ≤ G` has cardinality greater than
`|K|`, every `x ∈ P` such that `B ^ x ≤ G` belongs to `G`. In particular: (i) if `B ≤ₜᵣ G`, then `B ≤ₜᵣ P`;
(ii) if `C_G(B) ⊆ R ≤ G`, then `C_P(B) ⊆ R`. -/
theorem prop_small_amalgam (h : IsAmalgam G L K) (B : Subgroup U) (hB : B ≤ G) (hcard : #K < #B) :
    (∀ x ∈ G ⊔ L, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (B ≤ₜᵣ G → B ≤ₜᵣ G ⊔ L) ∧
    ∀ R : Subgroup U, R ≤ G → G ⊓ Subgroup.centralizer B ≤ R →
      (G ⊔ L) ⊓ Subgroup.centralizer B ≤ R := by
  have key : ∀ x ∈ G ⊔ L, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G := fun x hx =>
    h.mem_of_card_lt hB hcard hx
  refine ⟨key, fun hBG => ⟨hB.trans le_sup_left, fun x hx hconj => ?_⟩, fun R _ hR x hx => ?_⟩
  · exact hBG.2 x (key x hx fun b hb => hB (hconj b hb)) hconj
  · refine hR ⟨key x hx.1 fun b hb => ?_, hx.2⟩
    rw [mul_assoc, hx.2 b hb, inv_mul_cancel_left]
    exact hB hb

/-- The equality `G *_A (A × ⟨z⟩) = ⟨G, z | [z, a] = 1 for all a ∈ A⟩`, which precedes Proposition 3.5. If
`A ≤ G`, the subgroup `⟨G, z⟩` of `U` is a centralizer extension of `G` over `A` if and only if the normal
closure of the commutators `[t, a] = t⁻¹ a⁻¹ t a` with `a ∈ A` is the kernel of the homomorphism
`G ∗ ⟨t⟩ → U`, where `⟨t⟩` is an infinite cyclic group, which is the identity on `G` and maps `t` to `z`. -/
theorem centralizerExtension_presentation (hAG : A ≤ G) :
    IsCentralizerExtension G A z ↔
      (Coprod.lift G.subtype (zpowersHom U z)).ker = Subgroup.normalClosure
        {x | ∃ a : G, (a : U) ∈ A ∧
          x = (Coprod.inr (.ofAdd 1))⁻¹ * (Coprod.inl a)⁻¹ * Coprod.inr (.ofAdd 1) * Coprod.inl a} :=
  isCentralizerExtension_iff_ker_eq hAG

/-- **Proposition 3.5** (`prop:centralizer-extension`). Let `A ≤ G` be a free group and let
`P = G *_A (A × ⟨z⟩)` be a centralizer extension of `G` over `A`. Then (i) `G ≤ₛₘ P`; (ii) if `B ≤ G` is not
contained in `g⁻¹ A g` for any `g ∈ G`, then every `x ∈ P` such that `B ^ x ≤ G` belongs to `G`; (iii) if
`C ⊆ G` is abelian and non-small in `G`, then `C_P(C) ⊆ G`; (iv) if every abelian subgroup of `G` is
countable, then every abelian subgroup of `P` is countable. -/
theorem prop_centralizer_extension (h : IsCentralizerExtension G A z) (hA : IsFreeGroup A) :
    G ≤ₛₘ G ⊔ Subgroup.zpowers z ∧
    (∀ B : Subgroup U, B ≤ G → (∀ g ∈ G, ¬ ∀ b ∈ B, ∃ a ∈ A, b = g⁻¹ * a * g) →
      ∀ x ∈ G ⊔ Subgroup.zpowers z, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (∀ C : Set U, C ⊆ G → (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C G →
      ∀ x ∈ G ⊔ Subgroup.zpowers z, (∀ c ∈ C, x * c = c * x) → x ∈ G) ∧
    ((∀ D : Subgroup U, D ≤ G → IsMulCommutative D → Countable D) →
      ∀ D : Subgroup U, D ≤ G ⊔ Subgroup.zpowers z → IsMulCommutative D → Countable D) := by
  have hadm : Adm ℵ₀ ∅ G (G ⊔ Subgroup.zpowers z) :=
    Adm.of_isCentralizerExtension le_rfl h hA fun _ hB => absurd hB (Set.notMem_empty _)
  refine ⟨⟨le_sup_left, fun X hX hs => ?_⟩, fun B hB hBA x hx hconj => ?_, fun C hC hcomm hCs => ?_,
    fun hG => ?_⟩
  · exact kSmall_aleph0_iff.1 (hadm.small X hX (kSmall_aleph0_iff.2 hs))
  · by_contra hxG
    obtain ⟨g, hg, hgB⟩ := h.first_edge hB hx hxG hconj
    exact hBA g hg fun b hb => ⟨g * b * g⁻¹, hgB b hb, by group⟩
  · exact hadm.centralizer C hC hcomm (kSmall_aleph0_iff.not.2 hCs)
  · exact abBound_aleph0_iff_le.1 (hadm.abBound (abBound_aleph0_iff_le.2 hG))

/-- **Lemma 3.6** (`lem:limit-abelian`). Let `δ` be a limit ordinal and let `(G α)_{α < δ}` be a continuous
increasing chain. Assume that (i) every abelian subgroup of every `G α` is countable; (ii) if `C ⊆ G α` is
abelian and non-small in `G α`, then `C_{G β}(C) ⊆ G α` for every `β` with `α < β < δ`. Then every abelian
subgroup of the union is countable. -/
theorem lem_limit_abelian (δ : Ordinal.{u}) (hδ : IsSuccLimit δ) (G : Ordinal.{u} → Subgroup U)
    (hG : IsContinuousChain δ G)
    (hab : ∀ α < δ, ∀ D : Subgroup U, D ≤ G α → IsMulCommutative D → Countable D)
    (hcen : ∀ α β, α < β → β < δ → ∀ C : Set U, C ⊆ G α → (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) →
      ¬ IsSmallIn C (G α) → ∀ x ∈ G β, (∀ c ∈ C, x * c = c * x) → x ∈ G α) :
    ∀ D : Subgroup U, D ≤ chainUnion δ G → IsMulCommutative D → Countable D :=
  abBound_aleph0_iff_le.1 (limit_abBound le_rfl hδ hG (fun α hα => abBound_aleph0_iff_le.2 (hab α hα))
    fun α β hαβ hβ C hC hcomm hCs =>
      hcen α β hαβ hβ C hC hcomm (kSmall_aleph0_iff.not.1 hCs))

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
of the image of `G`. Then `P`, as an extension of `e(G)`, has the properties of `E` listed in Lemma 3.7. -/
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

/-- **Lemma 3.7** (`lem:ec-extension`). Let `χ > ℵ₀` and let `G` be a group of cardinality `χ` whose abelian
subgroups are countable. Let `(H i)` and `(B j)` be families of subgroups of `G` of cardinality
`χ`. Assume that `H i ≤ₜᵣ G` for every `i` and that `C_G(B j) ⊆ R j ≤ G` for every `j`. Then there is an
existentially closed group `E ≥ G` of cardinality `χ`, with `|E \ G| = χ`, such that (i) `G ≤ₛₘ E`;
(ii) `H i ≤ₜᵣ E` for every `i`; (iii) `C_E(B j) ⊆ R j` for every `j`; (iv) every abelian subgroup of `E` is
countable; (v) if `C ⊆ G` is abelian and non-small in `G`, then `C_E(C) = C_G(C)`. Moreover, `E` contains a
subgroup of the form `G ∗ F`, where `F` is a free group of rank `χ`. -/
theorem lem_ec_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (hab : ∀ D : Subgroup G, IsMulCommutative D → Countable D) {I J : Type u}
    (H : I → Subgroup G) (B R : J → Subgroup G) (hHc : ∀ i, #(H i) = χ) (hBc : ∀ j, #(B j) = χ)
    (hH : ∀ i, H i ≤ₜᵣ ⊤) (hR : ∀ j, Subgroup.centralizer (B j) ≤ R j) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E), Injective e ∧ IsExistentiallyClosed E ∧ #E = χ ∧
      #((e.range : Set E)ᶜ : Set E) = χ ∧
      e.range ≤ₛₘ ⊤ ∧
      (∀ i, (H i).map e ≤ₜᵣ ⊤) ∧
      (∀ j, Subgroup.centralizer ((B j).map e) ≤ (R j).map e) ∧
      (∀ D : Subgroup E, IsMulCommutative D → Countable D) ∧
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
        Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e) ∧
      ∃ F : Subgroup E, IsFreeOfRank F χ ∧ IsAmalgam e.range F ⊥ := by
  obtain ⟨U, _, ⟨amb⟩⟩ := exists_ambient χ hχ.le
  obtain ⟨j, hj, hjgood⟩ := amb.exists_embedding hχ.le G hG.le
  have hjc : #j.range = χ := (mk_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hG
  obtain ⟨E, -, hEc, hE, -, hadm, F, hFE, hF, hGF⟩ :=
    amb.exists_ecExtension hχ hjgood hjc ((abBound_range_iff hj).2 hab)
      (𝓑 := {B | B ≤ j.range ∧ #B = χ}) fun B hB => hB
  have hmem : ∀ B : Subgroup G, #B = χ → B.map j ∈ {B | B ≤ j.range ∧ #B = χ} := fun B hB =>
    ⟨B.map_le_range j, (mk_congr (B.equivMapOfInjective j hj).toEquiv).symm.trans hB⟩
  obtain ⟨e, rfl⟩ : ∃ e : G →* E, E.subtype.comp e = j :=
    ⟨j.codRestrict E fun g => hadm.le ⟨g, rfl⟩, rfl⟩
  have he : Injective e := Injective.of_comp (f := E.subtype) hj
  obtain ⟨hsm, habE, hcen, hB⟩ := embedding_of_adm he E.subtype_injective
    (by rwa [E.range_subtype])
  have hF' : IsFreeOfRank (F.subgroupOf E) χ :=
    isFreeOfRank_of_equiv (Subgroup.subgroupOfEquivOfLe hFE).symm hF
  have hGF' : IsAmalgam e.range (F.subgroupOf E) ⊥ := by
    rw [← IsAmalgam.map_iff E.subtype_injective, MonoidHom.map_range, Subgroup.map_bot,
      Subgroup.map_subgroupOf_eq_of_le hFE]
    exact hGF
  refine ⟨E, inferInstance, e, he, hE, hEc, ?_, hsm, fun i => (hB _ (hmem _ (hHc i))).2.1 (hH i),
    fun k => (hB _ (hmem _ (hBc k))).2.2 _ (hR k), habE hab, hcen, F.subgroupOf E, hF', hGF'⟩
  have hsub : (F.subgroupOf E : Set E) ⊆ {1} ∪ (e.range : Set E)ᶜ := fun x hx => by
    by_cases hxe : x ∈ e.range
    · exact Or.inl (Subgroup.mem_bot.1 (hGF'.inf_eq.le ⟨hxe, hx⟩))
    · exact Or.inr hxe
  refine le_antisymm ((mk_set_le _).trans hEc.le) (not_lt.1 fun hlt => ?_)
  refine ((mk_le_mk_of_subset hsub).trans (mk_union_le _ _)).not_gt ?_
  rw [(isFreeOfRank_mk hχ.le hF' : #((F.subgroupOf E : Subgroup E) : Set E) = χ)]
  exact add_lt_of_lt hχ.le (by simpa using one_lt_aleph0.trans hχ) hlt

end ECGroups
