/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups
import Tests.Amalgam
import Tests.CompleteGroups
import Tests.ExistentiallyClosed
import Tests.Relations

/-!
# Lemma 3.7 of the paper, stated literally

The lemma says that a group `G` of cardinality `χ > ℵ₀` whose abelian subgroups are countable is contained in
an existentially closed group `E` of the same cardinality, which preserves the properties of `G` needed in the
constructions of the paper. In the library it is `lem_ec_extension` (`ECGroups/Paper/Section3.lean`), from
which `lem_ec_extension_literal` is deduced here. The statement is written by means of these notions:

* `LiteralEC E`, defined in `Tests/ExistentiallyClosed.lean`: the group `E` is existentially closed, in terms
  of finite systems of equations and inequations;
* `LiteralSmall X`, `LiteralSmLE e` and `LiteralTrLE B`, defined in `Tests/Relations.lean`: the set `X` is
  small in the group which contains it; `G ≤ₛₘ E`, where `e` is the embedding of `G` in `E`; and `B ≤ₜᵣ G`,
  where `B` is a subgroup of `G`;
* `LiteralAbelian D`, defined in `Tests/CompleteGroups.lean`: the subgroup `D` is abelian.

Notation. The overgroup `E` of `G` is given by an injective homomorphism `e : G →* E`; then `B.map e` is the
image in `E` of the subgroup `B` of `G`. The free product of `G` and of the free group on the set `X` is
`G ∗ FreeGroup X`, in which `G` is embedded by `Monoid.Coprod.inl`. The cardinality of `X` is `#X`.
-/

open Cardinal Function
open scoped Monoid.Coprod

universe u v w

namespace ECGroups.Tests

/-- **Lemma 3.7.** Let `χ > ℵ₀` and let `G` be a group of cardinality `χ` whose abelian subgroups are
countable. Let `(H i)` and `(B j)` be families of subgroups of `G` of cardinality `χ`, such that `H i ≤ₜᵣ G`
for every `i`, and let `(R j)` be subgroups of `G` such that `C_G(B j) ⊆ R j` for every `j`. Then `G` has an
existentially closed overgroup `E` of cardinality `χ`, with `|E \ G| = χ`, such that the following hold.
* (i) `G ≤ₛₘ E`.
* (ii) `H i ≤ₜᵣ E` for every `i`.
* (iii) `C_E(B j) ⊆ R j` for every `j`.
* (iv) Every abelian subgroup of `E` is countable.
* (v) If `C ⊆ G` is abelian and non-small in `G`, then `C_E(C) = C_G(C)`.

Moreover, `E` contains a subgroup of the form `G ∗ F`, where `F` is a free group of rank `χ`: the embedding
of `G` in `E` extends to an injective homomorphism from `G ∗ F` to `E`. -/
theorem lem_ec_extension_literal (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (hab : ∀ D : Subgroup G, LiteralAbelian D → #D ≤ ℵ₀)
    (I J : Type u) (H : I → Subgroup G) (B R : J → Subgroup G)
    (hHc : ∀ i, #(H i) = χ) (hBc : ∀ j, #(B j) = χ) (hH : ∀ i, LiteralTrLE (H i))
    (hR : ∀ j, ∀ g : G, (∀ b ∈ B j, g * b = b * g) → g ∈ R j) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E), Injective e ∧ LiteralEC.{u, v, w} E ∧ #E = χ ∧
      #{x : E | ∀ g : G, x ≠ e g} = χ ∧
      -- (i)
      LiteralSmLE e ∧
      -- (ii)
      (∀ i, LiteralTrLE ((H i).map e)) ∧
      -- (iii)
      (∀ j, ∀ x : E, (∀ b ∈ B j, x * e b = e b * x) → x ∈ (R j).map e) ∧
      -- (iv)
      (∀ D : Subgroup E, LiteralAbelian D → #D ≤ ℵ₀) ∧
      -- (v)
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ LiteralSmall C →
        ∀ x : E, (∀ c ∈ C, x * e c = e c * x) ↔ ∃ g : G, (∀ c ∈ C, g * c = c * g) ∧ e g = x) ∧
      -- the last assertion
      ∃ (X : Type u) (φ : G ∗ FreeGroup X →* E), #X = χ ∧ Injective φ ∧
        ∀ g : G, φ (Monoid.Coprod.inl g) = e g := by
  obtain ⟨E, _, e, he, hE, hEc, hEG, h₁, h₂, h₃, h₄, h₅, F, ⟨X, hX, ⟨b⟩⟩, hF⟩ :=
    lem_ec_extension χ hχ G hG
      (fun D hD => mk_le_aleph0_iff.1 (hab D ((isMulCommutative_iff_literalAbelian D).1 hD))) H B R hHc hBc
      (fun i => trLE_top_iff_literalTrLE.2 (hH i)) fun j g hg => hR j g fun b hb => (hg b hb).symm
  refine ⟨E, inferInstance, e, he, isExistentiallyClosed_iff_literalEC.1 hE, hEc, ?_,
    (range_smLE_top_iff_literalSmLE he).1 h₁, fun i => trLE_top_iff_literalTrLE.1 (h₂ i), fun j x hx =>
    h₃ j ?_, fun D hD => mk_le_aleph0_iff.2 (h₄ D ((isMulCommutative_iff_literalAbelian D).2 hD)),
    fun C hC hCs x => ?_, X, (Monoid.Coprod.lift e.range.subtype F.subtype).comp
      (MulEquiv.coprodCongr (MonoidHom.ofInjective he) b.repr.symm).toMonoidHom, hX, ?_, fun g => ?_⟩
  · have h : {x : E | ∀ g : G, x ≠ e g} = (e.range : Set E)ᶜ := by
      ext x
      simp [eq_comm]
    rw [h, hEG]
  · rintro _ ⟨b, hb, rfl⟩
    exact (hx b hb).symm
  · simpa [Subgroup.mem_centralizer_iff, eq_comm] using
      SetLike.ext_iff.1 (h₅ C hC (isSmallIn_top_iff_literalSmall.not.2 hCs)) x
  · exact (isAmalgam_bot_iff.1 hF).comp (MulEquiv.injective _)
  · simp only [MonoidHom.comp_apply]
    rfl

end ECGroups.Tests
