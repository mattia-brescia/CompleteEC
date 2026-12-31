/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Amalgam.Exists
import ECGroups.Amalgam.FirstEdge

/-!
# Ambient groups

The transfinite constructions of the paper produce chains of groups.  In order to avoid direct limits, here
the members of the chains are subgroups of a fixed group `U`, in which every extension of groups of
cardinality at most `θ` can be realized over a given subgroup.  The group `U` is the group of all
permutations of a set `Ω` of cardinality `θ⁺`, and the subgroups considered are those acting semiregularly
on `Ω`.  If `G` is such a subgroup with `|G| ≤ θ` and `G ≤ H`, where `|H| ≤ θ`, then `Ω` and `H × Ω` are
isomorphic `G`-sets, since they are free with the same number of orbits; hence `H` acts semiregularly on `Ω`
in such a way that the action of `G` is the given one.
-/

open Cardinal Function

universe u

namespace ECGroups

/-! ### Free actions

The actions of a group `G` on a set `α` are given by homomorphisms `ρ : G →* Equiv.Perm α`. -/

/-- If `G` acts freely on `α`, then `α` is isomorphic to `G × Q`, where `Q` is the set of the orbits and
`G` acts by left multiplication on the first factor. -/
private theorem exists_equiv_prod_orbits {G α : Type u} [Group G] (ρ : G →* Equiv.Perm α)
    (hρ : ∀ g x, ρ g x = x → g = 1) :
    ∃ (Q : Type u) (f : G × Q ≃ α), ∀ g h q, f (g * h, q) = ρ g (f (h, q)) := by
  let s : Setoid α :=
    { r := fun x y => ∃ g, ρ g x = y
      iseqv :=
        ⟨fun x => ⟨1, by simp⟩, fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by simp [← hg]⟩,
          fun {x y z} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by simp [hg, hh]⟩⟩ }
  have hinj : Injective fun p : G × Quotient s => ρ p.1 p.2.out := by
    rintro ⟨g, q⟩ ⟨h, r⟩ hgh
    have hgh' : ρ g q.out = ρ h r.out := hgh
    have hqr : q = r := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq r]
      exact Quotient.sound ⟨h⁻¹ * g, by simp [hgh']⟩
    subst hqr
    have hg : h⁻¹ * g = 1 := hρ _ q.out (by simp [hgh'])
    rw [inv_mul_eq_one.1 hg]
  have hsurj : Surjective fun p : G × Quotient s => ρ p.1 p.2.out := by
    intro x
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    exact ⟨(g, Quotient.mk s x), hg⟩
  exact ⟨Quotient s, Equiv.ofBijective _ ⟨hinj, hsurj⟩,
    fun g h q => DFunLike.congr_fun (map_mul ρ g h) q.out⟩

/-- If a set of cardinality `θ⁺` is in bijection with `G × Q`, where `|G| ≤ θ`, then `|Q| = θ⁺`. -/
private theorem mk_eq_succ_of_equiv_prod {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {G Q α : Type u} [Nonempty G]
    (f : G × Q ≃ α) (hG : #G ≤ θ) (hα : #α = Order.succ θ) : #Q = Order.succ θ := by
  have h : #G * #Q = Order.succ θ := by rw [mul_def, mk_congr f, hα]
  refine le_antisymm ?_ (Order.succ_le_of_lt (lt_of_not_ge fun hQ => ?_))
  · obtain ⟨g⟩ := ‹Nonempty G›
    rw [← hα]
    exact mk_le_of_injective (f := fun q => f (g, q)) fun q r hqr => (Prod.ext_iff.1 (f.injective hqr)).2
  · refine (Order.lt_succ θ).not_ge ?_
    rw [← h, ← mul_eq_self hθ]
    exact mul_le_mul' hG hQ

/-- Two free actions of a group `G`, where `|G| ≤ θ`, on sets of cardinality `θ⁺` are isomorphic. -/
private theorem exists_equivariant_equiv {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {G α β : Type u} [Group G]
    (hG : #G ≤ θ) (hα : #α = Order.succ θ) (hβ : #β = Order.succ θ) {ρ : G →* Equiv.Perm α}
    {σ : G →* Equiv.Perm β} (hρ : ∀ g x, ρ g x = x → g = 1) (hσ : ∀ g x, σ g x = x → g = 1) :
    ∃ e : α ≃ β, ∀ g x, e (ρ g x) = σ g (e x) := by
  obtain ⟨Q, f, hf⟩ := exists_equiv_prod_orbits ρ hρ
  obtain ⟨R, f', hf'⟩ := exists_equiv_prod_orbits σ hσ
  have hQR : #Q = #R :=
    (mk_eq_succ_of_equiv_prod hθ f hG hα).trans (mk_eq_succ_of_equiv_prod hθ f' hG hβ).symm
  obtain ⟨q⟩ := Cardinal.eq.1 hQR
  refine ⟨f.symm.trans (((Equiv.refl G).prodCongr q).trans f'), fun g x => ?_⟩
  obtain ⟨⟨h, r⟩, rfl⟩ := f.surjective x
  simp [← hf, ← hf']

/-- The action of `H` on `H × Ω` by left multiplication on the first factor. -/
private def leftMulHom (H Ω : Type u) [Group H] : H →* Equiv.Perm (H × Ω) where
  toFun h := (Equiv.mulLeft h).prodCongr (Equiv.refl Ω)
  map_one' := by ext <;> simp
  map_mul' h k := by ext <;> simp [mul_assoc]

private theorem leftMulHom_apply {H Ω : Type u} [Group H] (h : H) (p : H × Ω) :
    leftMulHom H Ω h p = (h * p.1, p.2) := rfl

/-- The action of `H` on `H × Ω` is free. -/
private theorem eq_one_of_leftMulHom {H Ω : Type u} [Group H] {h : H} {p : H × Ω}
    (hp : leftMulHom H Ω h p = p) : h = 1 := by
  simpa [leftMulHom_apply, Prod.ext_iff] using hp

/-! ### Existence of ambient groups -/

/-- For every infinite cardinal `θ` there is an ambient group for the groups of cardinality at most `θ`. -/
theorem exists_ambient (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) :
    ∃ (U : Type u) (_ : Group U), Nonempty (Ambient θ U) := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Type u, #Ω = Order.succ θ := ⟨(Order.succ θ).out, mk_out _⟩
  have hΩ0 : Nonempty Ω := mk_ne_zero_iff.1 (hΩ ▸ (Order.bot_lt_succ θ).ne')
  refine ⟨Equiv.Perm Ω, inferInstance, ⟨{g | g = 1 ∨ ∀ x, g x ≠ x}, Or.inl rfl, ?_⟩⟩
  intro G hG hGθ H _ i hi hHθ
  have hHΩ : #(H × Ω) = Order.succ θ := by
    rw [← mul_def, hΩ]
    exact mul_eq_right (hθ.trans (Order.le_succ θ)) (hHθ.trans (Order.le_succ θ)) (mk_ne_zero H)
  -- an isomorphism of `G`-sets between `Ω` and `H × Ω`
  obtain ⟨e, he⟩ := exists_equivariant_equiv hθ hGθ hΩ hHΩ (ρ := G.subtype)
    (σ := (leftMulHom H Ω).comp i)
    (fun g x hgx => Subtype.ext ((hG g.2).resolve_right fun h => h x hgx))
    (fun g x hgx => hi ((eq_one_of_leftMulHom hgx).trans (map_one i).symm))
  -- the action of `H` on `Ω` obtained from the action on `H × Ω`
  let j : H →* Equiv.Perm Ω := e.symm.permCongrHom.toMonoidHom.comp (leftMulHom H Ω)
  have hj (h : H) (x : Ω) : j h x = e.symm (leftMulHom H Ω h (e x)) := rfl
  have hj1 {h : H} {x : Ω} (hx : j h x = x) : h = 1 := by
    rw [hj, Equiv.symm_apply_eq] at hx
    exact eq_one_of_leftMulHom hx
  refine ⟨j, (injective_iff_map_eq_one j).2 fun h hh => ?_, fun g => Equiv.ext fun x => ?_, ?_⟩
  · obtain ⟨x⟩ := hΩ0
    exact hj1 (x := x) (by rw [hh, Equiv.Perm.one_apply])
  · rw [hj, Equiv.symm_apply_eq]
    exact (he g x).symm
  · rintro _ ⟨h, rfl⟩
    by_cases hh : h = 1
    · exact Or.inl (by rw [hh, map_one])
    · exact Or.inr fun x hx => hh (hj1 hx)

/-! ### Embeddings of `A × ℤ` and centralizer extensions -/

/-- The image of `A × ℤ` under a homomorphism is generated by the images of `A` and of a generator of `ℤ`. -/
private theorem range_eq_sup_zpowers {A V : Type u} [Group A] [Group V] (b : A × Multiplicative ℤ →* V) :
    b.range = (b.comp (MonoidHom.inl A (Multiplicative ℤ))).range ⊔
      Subgroup.zpowers (b (1, Multiplicative.ofAdd 1)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨a, n⟩, rfl⟩
    have h : (a, n) = (a, 1) * (1, Multiplicative.ofAdd 1) ^ n.toAdd := by
      ext <;> simp [← ofAdd_zsmul]
    rw [h, map_mul, map_zpow]
    exact Subgroup.mul_mem_sup ⟨a, rfl⟩ (Subgroup.zpow_mem_zpowers _ _)
  · rintro _ ⟨a, rfl⟩
    exact ⟨(a, 1), rfl⟩
  · exact Subgroup.zpowers_le.2 ⟨_, rfl⟩

/-- Let `b` be an embedding of `A × ℤ` in `V`. If the subgroup generated by `G` and by the image of `b` is
their amalgamated product over `b(A)`, then the image of a generator of `ℤ` gives a centralizer extension of
`G` over `b(A)`. -/
private theorem isCentralizerExtension_of_isAmalgam {A V : Type u} [Group A] [Group V] {G : Subgroup V}
    {b : A × Multiplicative ℤ →* V} (hb : Injective b)
    (h : IsAmalgam G b.range (b.comp (MonoidHom.inl A (Multiplicative ℤ))).range) :
    IsCentralizerExtension G (b.comp (MonoidHom.inl A (Multiplicative ℤ))).range
      (b (1, Multiplicative.ofAdd 1)) := by
  refine ⟨?_, ?_, range_eq_sup_zpowers b ▸ h⟩
  · rintro _ ⟨a, rfl⟩
    rw [MonoidHom.comp_apply, ← map_mul, ← map_mul]
    simp
  · rintro n ⟨a, ha⟩
    rw [MonoidHom.comp_apply, ← map_zpow] at ha
    have h : 1 = Multiplicative.ofAdd (1 : ℤ) ^ n := (Prod.ext_iff.1 (hb ha)).2
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
    exact ofAdd_eq_one.1 h.symm

/-! ### Extensions realized in an ambient group -/

namespace Ambient

variable {U : Type u} [Group U] {θ : Cardinal.{u}} (amb : Ambient θ U) {G H K A : Subgroup U}

theorem Good.mono {amb : Ambient θ U} (h : amb.Good H) (hGH : G ≤ H) : amb.Good G :=
  fun _ hx => h (hGH hx)

theorem good_bot : amb.Good ⊥ := by
  intro x hx
  rw [Subgroup.mem_bot.1 hx]
  exact amb.one_mem

/-- The union of a chain of good subgroups is good. -/
theorem good_chainUnion {δ : Ordinal.{u}} {F : Ordinal.{u} → Subgroup U}
    (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) (h : ∀ α < δ, amb.Good (F α)) :
    amb.Good (chainUnion δ F) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [chainUnion, iSup_of_empty]
    exact amb.good_bot
  · intro x hx
    obtain ⟨α, hα, hxα⟩ := (mem_chainUnion hδ hF).1 hx
    exact h α hα hxα

/-- Realization of amalgamated products in the ambient group. -/
theorem exists_isAmalgam (hθ : ℵ₀ ≤ θ) (hG : amb.Good G) (hGc : #G ≤ θ) (hKG : K ≤ G)
    {L : Type u} [Group L] {i : K →* L} (hi : Injective i) (hL : #L ≤ θ) :
    ∃ j : L →* U, Injective j ∧ (∀ k : K, j (i k) = k) ∧ IsAmalgam G j.range K ∧
      amb.Good (G ⊔ j.range) := by
  -- the amalgamated product `P` of `G` and `L`, and an embedding `J` of `P` in `U` over `G`
  obtain ⟨P, _, a, b, ha, hb, hab, hP, htop⟩ :=
    ECGroups.exists_isAmalgam (Subgroup.inclusion_injective hKG) hi
  obtain ⟨J, hJ, hJa, hJgood⟩ := amb.extend G hG hGc P a ha (card_le_of_range_sup_range hθ htop hGc hL)
  have hGr : a.range.map J = G := by
    rw [MonoidHom.map_range, show J.comp a = G.subtype from MonoidHom.ext hJa, Subgroup.range_subtype]
  have hKr : (a.comp (Subgroup.inclusion hKG)).range.map J = K := by
    rw [MonoidHom.map_range, show J.comp (a.comp (Subgroup.inclusion hKG)) = K.subtype from
      MonoidHom.ext fun k => hJa _, Subgroup.range_subtype]
  have hJP : IsAmalgam G (J.comp b).range K := by
    have h := (IsAmalgam.map_iff hJ).2 hP
    rwa [hGr, hKr, MonoidHom.map_range] at h
  refine ⟨J.comp b, hJ.comp hb, fun k => ?_, hJP, ?_⟩
  · rw [MonoidHom.comp_apply, ← hab, hJa, Subgroup.coe_inclusion]
  · have hle : G ⊔ (J.comp b).range ≤ J.range := by
      refine sup_le (fun g hg => ⟨a ⟨g, hg⟩, hJa _⟩) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨b x, rfl⟩
    exact fun x hx => hJgood (hle hx)

/-- Realization of centralizer extensions in the ambient group. -/
theorem exists_isCentralizerExtension (hθ : ℵ₀ ≤ θ) (hG : amb.Good G) (hGc : #G ≤ θ) (hA : A ≤ G) :
    ∃ z : U, IsCentralizerExtension G A z ∧ amb.Good (G ⊔ Subgroup.zpowers z) := by
  have hL : #(A × Multiplicative ℤ) ≤ θ := by
    rw [mk_prod, mk_multiplicative, mk_int, lift_aleph0, lift_uzero, ← mul_eq_self hθ]
    exact mul_le_mul' ((mk_le_of_le hA).trans hGc) hθ
  obtain ⟨j, hj, hjA, hP, hgood⟩ := amb.exists_isAmalgam hθ hG hGc hA
    (i := MonoidHom.inl A (Multiplicative ℤ)) (fun a b h => (Prod.ext_iff.1 h).1) hL
  have hAr : (j.comp (MonoidHom.inl A (Multiplicative ℤ))).range = A := by
    rw [show j.comp (MonoidHom.inl A (Multiplicative ℤ)) = A.subtype from MonoidHom.ext hjA,
      Subgroup.range_subtype]
  refine ⟨j (1, Multiplicative.ofAdd 1), ?_, hgood.mono (sup_le_sup_left ?_ G)⟩
  · have h := isCentralizerExtension_of_isAmalgam (G := G) hj (by rwa [hAr])
    rwa [hAr] at h
  · exact Subgroup.zpowers_le.2 ⟨_, rfl⟩

/-- Realization of the free product with an infinite cyclic group in the ambient group. -/
theorem exists_freeOver (hθ : ℵ₀ ≤ θ) (hG : amb.Good G) (hGc : #G ≤ θ) :
    ∃ t : U, FreeOver G t ∧ amb.Good (G ⊔ Subgroup.zpowers t) := by
  obtain ⟨z, hz, hgood⟩ := amb.exists_isCentralizerExtension hθ hG hGc (bot_le : ⊥ ≤ G)
  refine ⟨z, freeOver_iff.2 ⟨fun n hn => hz.eq_zero_of_zpow_mem n (Subgroup.mem_bot.2 hn), ?_⟩, hgood⟩
  simpa using hz.isAmalgam

/-- Every group of cardinality at most `θ` embeds in the ambient group. -/
theorem exists_embedding (hθ : ℵ₀ ≤ θ) (L : Type u) [Group L] (hL : #L ≤ θ) :
    ∃ j : L →* U, Injective j ∧ amb.Good j.range := by
  obtain ⟨j, hj, -, hgood⟩ := amb.extend ⊥ amb.good_bot
    ((mk_le_one_iff_set_subsingleton.2 Set.subsingleton_singleton).trans (one_le_aleph0.trans hθ))
    L 1 (injective_of_subsingleton _) hL
  exact ⟨j, hj, hgood⟩

end Ambient

/-- Every abstract group has a centralizer extension over each of its subgroups. -/
theorem exists_isCentralizerExtension (G : Type u) [Group G] (A : Subgroup G) :
    ∃ (P : Type u) (_ : Group P) (i : G →* P) (z : P), Injective i ∧
      IsCentralizerExtension i.range (A.map i) z ∧ i.range ⊔ Subgroup.zpowers z = ⊤ := by
  obtain ⟨P, _, a, b, ha, hb, hab, hP, htop⟩ :=
    exists_isAmalgam (i := A.subtype) (j := MonoidHom.inl A (Multiplicative ℤ)) A.subtype_injective
      (fun a b h => (Prod.ext_iff.1 h).1)
  have hA : (a.comp A.subtype).range = A.map a := by
    rw [← MonoidHom.map_range, Subgroup.range_subtype]
  have hA' : (b.comp (MonoidHom.inl A (Multiplicative ℤ))).range = A.map a := by
    rw [← hA]
    exact congrArg MonoidHom.range (MonoidHom.ext fun k => (hab k).symm)
  rw [hA, ← hA'] at hP
  refine ⟨P, inferInstance, a, b (1, Multiplicative.ofAdd 1), ha,
    hA' ▸ isCentralizerExtension_of_isAmalgam hb hP, ?_⟩
  rw [← htop, range_eq_sup_zpowers b, hA', ← sup_assoc, sup_eq_left.2 (Subgroup.map_le_range a A)]

end ECGroups
