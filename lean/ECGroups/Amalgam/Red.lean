/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Internal

/-!
# Reduced expressions in amalgamated products

The predicate `Red G L K b c n x` replaces the Bass--Serre tree of `G *_K L` in this development: the
integer `n` plays the role of a distance.  The main result is `isAmalgam_iff`, the normal form theorem:
`⟨G, L⟩ = G *_K L` if and only if no reduced expression represents an element of `K`.
-/

open Cardinal Function

universe u v

namespace ECGroups

variable {U : Type u} [Group U] {G L K : Subgroup U} {b b' c c' d d' : Bool} {m n l : ℕ} {x y k : U}

@[simp] theorem side_true : side G L true = G := rfl
@[simp] theorem side_false : side G L false = L := rfl

theorem side_le_sup (b : Bool) : side G L b ≤ G ⊔ L := by
  cases b
  · exact le_sup_right
  · exact le_sup_left

namespace Red

theorem pos (h : Red G L K b c n x) : 0 < n := by
  cases h <;> exact Nat.succ_pos _

theorem mem_sup (h : Red G L K b c n x) : x ∈ G ⊔ L := by
  induction h with
  | single hx _ => exact side_le_sup _ hx
  | cons hx _ _ ih => exact mul_mem (side_le_sup _ hx) ih

/-- Two reduced expressions can be concatenated if the last factor of the first one and the first factor of
the second one are on different sides. -/
theorem mul (hx : Red G L K b c m x) (hy : Red G L K (!c) d n y) :
    Red G L K b d (m + n) (x * y) := by
  induction hx with
  | single hx hxK => rw [add_comm]; exact cons hx hxK hy
  | cons hx hxK _ ih => rw [mul_assoc, add_right_comm]; exact cons hx hxK (ih hy)

theorem inv (h : Red G L K b c n x) : Red G L K c b n x⁻¹ := by
  induction h with
  | single hx hxK => exact single (inv_mem hx) (mt inv_mem_iff.1 hxK)
  | cons hx hxK _ ih =>
    rw [mul_inv_rev]
    refine ih.mul ?_
    rw [Bool.not_not]
    exact single (inv_mem hx) (mt inv_mem_iff.1 hxK)

/-- Factors in `K` can be absorbed on the left. -/
theorem mul_left (hG : K ≤ G) (hL : K ≤ L) (hk : k ∈ K) (h : Red G L K b c n x) :
    Red G L K b c n (k * x) := by
  cases h with
  | single hx hxK =>
    exact single (mul_mem (le_side hG hL _ hk) hx) (mt (K.mul_mem_cancel_left hk).1 hxK)
  | cons hx hxK hy =>
    rw [← mul_assoc]
    exact cons (mul_mem (le_side hG hL _ hk) hx) (mt (K.mul_mem_cancel_left hk).1 hxK) hy

/-- Factors in `K` can be absorbed on the right. -/
theorem mul_right (hG : K ≤ G) (hL : K ≤ L) (hk : k ∈ K) (h : Red G L K b c n x) :
    Red G L K b c n (x * k) := by
  simpa using (h.inv.mul_left hG hL (inv_mem hk)).inv

theorem eq_iff_odd (h : Red G L K b c n x) : b = c ↔ Odd n := by
  induction h with
  | single _ _ => simp
  | @cons b c n _ _ _ _ _ ih =>
    rw [Nat.odd_add_one, ← ih]
    cases b <;> cases c <;> simp

theorem one_iff : Red G L K b c 1 x ↔ b = c ∧ x ∈ side G L b ∧ x ∉ K := by
  constructor
  · intro h
    cases h with
    | single hx hxK => exact ⟨rfl, hx, hxK⟩
    | cons _ _ hy => exact absurd hy.pos (lt_irrefl 0)
  · rintro ⟨rfl, hx, hxK⟩
    exact single hx hxK

theorem exists_cons (h : Red G L K b c (n + 2) x) :
    ∃ y ∈ side G L b, y ∉ K ∧ ∃ z, Red G L K (!b) c (n + 1) z ∧ x = y * z := by
  cases h with
  | cons hx hxK hy => exact ⟨_, hx, hxK, _, hy, rfl⟩

theorem exists_snoc (h : Red G L K b c (n + 2) x) :
    ∃ y ∈ side G L c, y ∉ K ∧ ∃ z, Red G L K b (!c) (n + 1) z ∧ x = z * y := by
  obtain ⟨y, hy, hyK, z, hz, e⟩ := h.inv.exists_cons
  refine ⟨y⁻¹, inv_mem hy, mt inv_mem_iff.1 hyK, z⁻¹, hz.inv, ?_⟩
  rw [← mul_inv_rev, ← e, inv_inv]

/-- A homomorphism which maps `G \ K` to `G' \ K'` and `L \ K` to `L' \ K'` preserves reduced expressions. -/
private theorem map_of_forall {V : Type v} [Group V] {G' L' K' : Subgroup V} (f : U →* V)
    (hf : ∀ b, ∀ x ∈ side G L b, x ∉ K → f x ∈ side G' L' b ∧ f x ∉ K') (h : Red G L K b c n x) :
    Red G' L' K' b c n (f x) := by
  induction h with
  | single hx hxK => exact single (hf _ _ hx hxK).1 (hf _ _ hx hxK).2
  | cons hx hxK _ ih => rw [map_mul]; exact cons (hf _ _ hx hxK).1 (hf _ _ hx hxK).2 ih

private theorem swap_aux (h : Red L G K b c n x) : Red G L K (!b) (!c) n x := by
  have key : ∀ b, side L G b = side G L (!b) := by rintro (_ | _) <;> rfl
  induction h with
  | single hx hxK => exact single (key _ ▸ hx) hxK
  | cons hx hxK _ ih => exact cons (key _ ▸ hx) hxK ih

/-- Exchanging `G` and `L`. -/
theorem swap_iff : Red L G K b c n x ↔ Red G L K (!b) (!c) n x :=
  ⟨swap_aux, fun h => by simpa using swap_aux h⟩

/-- The product of an element of `G` or `L` and of a reduced expression of length `n` belongs to `K` or
has a reduced expression of length at most `n + 1`. -/
private theorem side_mul_le (hG : K ≤ G) (hL : K ≤ L) (hx : x ∈ side G L d) (hy : Red G L K b c n y) :
    x * y ∈ K ∨ ∃ d d' l, l ≤ n + 1 ∧ Red G L K d d' l (x * y) := by
  by_cases hxK : x ∈ K
  · exact .inr ⟨b, c, n, n.le_succ, hy.mul_left hG hL hxK⟩
  obtain rfl | hdb := eq_or_ne b d
  · cases hy with
    | @single _ y hy _ =>
      by_cases hxy : x * y ∈ K
      · exact .inl hxy
      · exact .inr ⟨b, b, 1, by simp, single (mul_mem hx hy) hxy⟩
    | @cons _ _ n y z hy _ hz =>
      rw [← mul_assoc]
      by_cases hxy : x * y ∈ K
      · exact .inr ⟨!b, c, n, by omega, hz.mul_left hG hL hxy⟩
      · exact .inr ⟨b, c, n + 1, by omega, cons (mul_mem hx hy) hxy hz⟩
  · obtain rfl : b = !d := Bool.eq_not.2 hdb
    exact .inr ⟨d, c, n + 1, le_rfl, cons hx hxK hy⟩

/-- A product of two reduced expressions is in `K` or has a reduced expression whose length is at most
the sum of the lengths. -/
theorem mul_le (hG : K ≤ G) (hL : K ≤ L) (hx : Red G L K b c m x) (hy : Red G L K b' c' n y) :
    x * y ∈ K ∨ ∃ d d' l, l ≤ m + n ∧ Red G L K d d' l (x * y) := by
  induction hx with
  | single hx hxK => rw [add_comm]; exact side_mul_le hG hL hx hy
  | @cons b _ m x x' hx hxK _ ih =>
    rw [mul_assoc]
    obtain h | ⟨d, d', l, hl, h⟩ := ih
    · refine .inr ⟨b, b, 1, by omega, single (mul_mem hx (le_side hG hL _ h)) ?_⟩
      exact mt (K.mul_mem_cancel_right h).1 hxK
    · obtain h | ⟨e, e', l', hl', h⟩ := side_mul_le hG hL hx h
      · exact .inl h
      · exact .inr ⟨e, e', l', by omega, h⟩

theorem map {V : Type v} [Group V] {f : U →* V} (hf : Injective f) (h : Red G L K b c n x) :
    Red (G.map f) (L.map f) (K.map f) b c n (f x) := by
  refine h.map_of_forall f fun b x hx hxK => ⟨?_, mt (Subgroup.mem_map_iff_mem hf).1 hxK⟩
  cases b <;> exact Subgroup.mem_map_of_mem f hx

end Red

/-- Every element of `⟨G, L⟩` belongs to `K` or has a reduced expression. -/
theorem exists_red (hG : K ≤ G) (hL : K ≤ L) (hx : x ∈ G ⊔ L) :
    x ∈ K ∨ ∃ b c n, Red G L K b c n x := by
  have key : ∀ b, ∀ x ∈ side G L b, ∀ y, (y ∈ K ∨ ∃ b c n, Red G L K b c n y) →
      x * y ∈ K ∨ ∃ b c n, Red G L K b c n (x * y) := by
    rintro b x hx y (hy | ⟨b', c, n, hy⟩)
    · by_cases hxK : x ∈ K
      · exact .inl (mul_mem hxK hy)
      · exact .inr ⟨b, b, 1, (Red.single hx hxK).mul_right hG hL hy⟩
    · obtain h | ⟨d, d', l, _, h⟩ := Red.side_mul_le hG hL hx hy
      exacts [.inl h, .inr ⟨d, d', l, h⟩]
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact .inl (one_mem K)
  | mul_left x hx y _ ih => exact hx.elim (fun h => key true x h y ih) fun h => key false x h y ih
  | inv_mul_cancel x hx y _ ih =>
    exact hx.elim (fun h => key true _ (inv_mem h) y ih) fun h => key false _ (inv_mem h) y ih

section NormalForm

open Monoid Monoid.PushoutI

/-- The inclusions of `K` in `G` (for `true`) and in `L` (for `false`). -/
private abbrev incl (hG : K ≤ G) (hL : K ≤ L) (b : Bool) : K →* side G L b :=
  Subgroup.inclusion (le_side hG hL b)

private theorem amalgamHom_of (hG : K ≤ G) (hL : K ≤ L) (g : side G L b) :
    amalgamHom hG hL (of (φ := incl hG hL) b g) = g :=
  lift_of (φ := incl hG hL) _ _ _ g

private theorem amalgamHom_base (hG : K ≤ G) (hL : K ≤ L) (g : K) :
    amalgamHom hG hL (base (incl hG hL) g) = g :=
  lift_base (φ := incl hG hL) _ _ _ g

/-- A reduced expression gives a nonempty reduced word of `Monoid.CoprodI`, with the same value in `U`. -/
private theorem exists_word (hG : K ≤ G) (hL : K ≤ L) (h : Red G L K b c n x) :
    ∃ w : CoprodI.Word fun b => side G L b, Reduced (incl hG hL) w ∧ w.fstIdx = some b ∧
      amalgamHom hG hL (ofCoprodI w.prod) = x := by
  have key : ∀ {b x} (hx : x ∈ side G L b), x ∉ K → ⟨x, hx⟩ ∉ (incl hG hL b).range := by
    rintro b x hx hxK ⟨k, hk⟩
    obtain rfl : (k : U) = x := congrArg Subtype.val hk
    exact hxK k.2
  have hne : ∀ {b x} (hx : x ∈ side G L b), x ∉ K → (⟨x, hx⟩ : side G L b) ≠ 1 := by
    rintro b x hx hxK e
    obtain rfl : x = 1 := congrArg Subtype.val e
    exact hxK (one_mem K)
  induction h with
  | @single b x hx hxK =>
    refine ⟨CoprodI.Word.cons ⟨x, hx⟩ .empty (by simp [CoprodI.Word.fstIdx]) (hne hx hxK), ?_, ?_, ?_⟩
    · intro g hg
      obtain rfl : g = ⟨b, ⟨x, hx⟩⟩ := by simpa using hg
      exact key hx hxK
    · simp
    · simp [amalgamHom_of]
  | @cons b _ _ x _ hx hxK _ ih =>
    obtain ⟨w, hw, hb, hwx⟩ := ih
    refine ⟨CoprodI.Word.cons ⟨x, hx⟩ w (by simp [hb]) (hne hx hxK), ?_, ?_, ?_⟩
    · intro g hg
      obtain rfl | hg : g = ⟨b, ⟨x, hx⟩⟩ ∨ g ∈ w.toList := by simpa using hg
      exacts [key hx hxK, hw g hg]
    · simp
    · simp [amalgamHom_of, hwx]

/-- The amalgamated product is generated by the images of the two factors. -/
private theorem mem_range_sup_range (hG : K ≤ G) (hL : K ≤ L) (p : PushoutI (incl hG hL)) :
    p ∈ (of (φ := incl hG hL) true).range ⊔ (of (φ := incl hG hL) false).range := by
  induction p using PushoutI.induction_on with
  | of b g =>
    cases b
    exacts [Subgroup.mem_sup_right ⟨g, rfl⟩, Subgroup.mem_sup_left ⟨g, rfl⟩]
  | base k =>
    rw [← of_apply_eq_base (incl hG hL) true]
    exact Subgroup.mem_sup_left ⟨_, rfl⟩
  | mul x y hx hy => exact mul_mem hx hy

/-- The normal form theorem for amalgamated products. -/
theorem isAmalgam_iff :
    IsAmalgam G L K ↔ K ≤ G ∧ K ≤ L ∧ ∀ b c n x, Red G L K b c n x → x ∉ K := by
  constructor
  · rintro ⟨hG, hL, hinj⟩
    refine ⟨hG, hL, fun b c n x hx hxK => ?_⟩
    obtain ⟨w, hw, hb, hwx⟩ := exists_word hG hL hx
    have hbase : base (incl hG hL) ⟨x, hxK⟩ = ofCoprodI w.prod :=
      hinj (by rw [hwx, amalgamHom_base])
    have := hw.eq_empty_of_mem_range (fun b => Subgroup.inclusion_injective _) ⟨_, hbase⟩
    simp [this, CoprodI.Word.fstIdx] at hb
  · rintro ⟨hG, hL, h⟩
    refine ⟨hG, hL, (injective_iff_map_eq_one _).2 fun p hp => ?_⟩
    have hbase : ∀ b, (base (incl hG hL)).range ≤ (of (φ := incl hG hL) b).range := by
      rintro b _ ⟨k, rfl⟩
      exact ⟨_, of_apply_eq_base _ b k⟩
    obtain ⟨k, rfl⟩ | ⟨b, c, n, hr⟩ := exists_red (hbase true) (hbase false) (mem_range_sup_range hG hL p)
    · rw [amalgamHom_base] at hp
      rw [show k = 1 from Subtype.ext hp, map_one]
    · refine absurd (hp ▸ one_mem K) (h b c n _ (hr.map_of_forall (amalgamHom hG hL) ?_))
      intro b q hq hqK
      obtain ⟨g, rfl⟩ : q ∈ (of (φ := incl hG hL) b).range := by cases b <;> exact hq
      rw [amalgamHom_of]
      exact ⟨g.2, fun hg => hqK ⟨⟨g, hg⟩, (of_apply_eq_base (incl hG hL) b _).symm⟩⟩

end NormalForm

namespace IsAmalgam

theorem notMem_of_red (h : IsAmalgam G L K) (hx : Red G L K b c n x) : x ∉ K :=
  (isAmalgam_iff.1 h).2.2 b c n x hx

theorem symm (h : IsAmalgam G L K) : IsAmalgam L G K :=
  isAmalgam_iff.2 ⟨h.le_right, h.le_left, fun _ _ _ _ hx => h.notMem_of_red (Red.swap_iff.1 hx)⟩

/-- The first side of a reduced expression is determined by the element. -/
private theorem fst_unique (h : IsAmalgam G L K) (hx : Red G L K b c m x) (hx' : Red G L K b' c' n x) :
    b = b' := by
  by_contra hb
  obtain rfl : b' = !b := Bool.eq_not.2 (Ne.symm hb)
  exact h.notMem_of_red (hx.inv.mul hx') (by simp)

/-- An element of `G` or `L` has no reduced expression of length greater than `1`. -/
private theorem length_eq_one (h : IsAmalgam G L K) (hx : x ∈ side G L d) (hx' : Red G L K b c n x) :
    n = 1 := by
  have hxK := h.notMem_of_red hx'
  obtain rfl : d = b := h.fst_unique (.single hx hxK) hx'
  cases hx' with
  | single _ _ => rfl
  | @cons _ _ _ y z hy _ hz =>
    have hz₁ : z ∈ side G L d := by simpa using mul_mem (inv_mem hy) hx
    exact absurd (h.fst_unique (.single hz₁ (h.notMem_of_red hz)) hz) (Bool.self_ne_not d)

/-- If `y z = y' z'`, where `y, y'` are the first factors and `z, z'` are the remaining parts of two reduced
expressions, then `y'⁻¹ y ∈ K`. -/
private theorem head_mem (h : IsAmalgam G L K) {y y' z z' : U} (hy : y ∈ side G L b)
    (hy' : y' ∈ side G L b) (hz : Red G L K (!b) c m z) (hz' : Red G L K (!b) c' n z')
    (e : y * z = y' * z') : y'⁻¹ * y ∈ K := by
  by_contra hK
  have hz₁ : Red G L K b c (m + 1) z' := by
    rw [show z' = y'⁻¹ * y * z by rw [mul_assoc, e, inv_mul_cancel_left]]
    exact .cons (mul_mem (inv_mem hy') hy) hK hz
  exact Bool.self_ne_not b (h.fst_unique hz₁ hz')

/-- In an amalgamated product the two factors intersect in the amalgamated subgroup. -/
theorem inf_eq (h : IsAmalgam G L K) : G ⊓ L = K := by
  refine le_antisymm (fun x hx => ?_) (le_inf h.le_left h.le_right)
  by_contra hK
  have h₁ : Red G L K true true 1 x := .single hx.1 hK
  have h₂ : Red G L K false false 1 x := .single hx.2 hK
  exact Bool.noConfusion (h.fst_unique h₁ h₂)

/-- The length of a reduced expression is determined by the element. -/
private theorem length_unique (h : IsAmalgam G L K) (hx : Red G L K b c m x)
    (hx' : Red G L K b' c' n x) : m = n := by
  induction hx generalizing b' n with
  | single hx _ => exact (h.length_eq_one hx hx').symm
  | @cons b _ m y z hy hyK hz ih =>
    have hx := Red.cons hy hyK hz
    obtain rfl : b = b' := h.fst_unique hx hx'
    generalize e : y * z = x at hx hx'
    cases hx' with
    | single hx' _ => exact h.length_eq_one hx' hx
    | @cons _ _ n y' z' hy' _ hz' =>
      have hk := h.head_mem hy' hy hz' hz e.symm
      refine congrArg (· + 1) (ih (b' := !b) ?_)
      rw [show z = y⁻¹ * y' * z' by rw [mul_assoc, ← e, inv_mul_cancel_left]]
      exact hz'.mul_left h.le_left h.le_right hk

/-- The sides and the length of a reduced expression are determined by the element. -/
theorem red_unique (h : IsAmalgam G L K) (hx : Red G L K b c m x) (hx' : Red G L K b' c' n x) :
    b = b' ∧ c = c' ∧ m = n :=
  ⟨h.fst_unique hx hx', h.fst_unique hx.inv hx'.inv, h.length_unique hx hx'⟩

/-- An element of `⟨G, L⟩ \ K` belongs to a factor if and only if its reduced expressions have length `1`. -/
theorem mem_side_iff (h : IsAmalgam G L K) (hx : Red G L K b c n x) :
    x ∈ side G L d ↔ n = 1 ∧ b = d := by
  constructor
  · exact fun hd => ⟨h.length_eq_one hd hx, h.fst_unique hx (.single hd (h.notMem_of_red hx))⟩
  · rintro ⟨rfl, rfl⟩
    exact (Red.one_iff.1 hx).2.1

/-- If two reduced expressions represent the same element, then their initial segments of the same length
differ by an element of `K`. -/
theorem prefix_mem (h : IsAmalgam G L K) {s t p q : U}
    (hs : Red G L K b c n s) (hp : Red G L K (!c) d m p)
    (ht : Red G L K b' c' n t) (hq : Red G L K (!c') d' l q) (heq : s * p = t * q) :
    t⁻¹ * s ∈ K := by
  obtain rfl : b = b' := h.fst_unique (hs.mul hp) (heq ▸ ht.mul hq)
  induction hs generalizing t with
  | single hs _ =>
    obtain ⟨rfl, ht, _⟩ := Red.one_iff.1 ht
    exact h.head_mem hs ht hp hq heq
  | @cons b c n x s hx _ hs ih =>
    cases ht with
    | single _ _ => exact absurd hs.pos (lt_irrefl 0)
    | @cons _ _ _ y t hy _ ht =>
      rw [mul_assoc, mul_assoc] at heq
      have hk := h.head_mem hx hy (hs.mul hp) (ht.mul hq) heq
      have hk' : (y⁻¹ * x)⁻¹ ∈ K := inv_mem hk
      have := ih hp (t := (y⁻¹ * x)⁻¹ * t) (mul_left_cancel (a := x) (by rw [heq]; group))
        (ht.mul_left h.le_left h.le_right hk')
      simpa [mul_assoc] using this

/-- A reduced expression with respect to `G₀`, `L₀`, `G₀ ∩ K` is reduced with respect to `G`, `L`, `K`. -/
private theorem red_of_le {G₀ L₀ : Subgroup U} (hG : G₀ ≤ G) (hL : L₀ ≤ L) (hK : G₀ ⊓ K = L₀ ⊓ K)
    (hx : Red G₀ L₀ (G₀ ⊓ K) b c n x) : Red G L K b c n x := by
  refine hx.map_of_forall (MonoidHom.id U) ?_
  rintro (_ | _) x hx hxK
  · exact ⟨hL hx, fun h => hxK (hK ▸ ⟨hx, h⟩)⟩
  · exact ⟨hG hx, fun h => hxK ⟨hx, h⟩⟩

/-- Subgroups `G₀ ≤ G` and `L₀ ≤ L` with `G₀ ∩ K = L₀ ∩ K` generate their amalgamated product. -/
theorem of_le (h : IsAmalgam G L K) {G₀ L₀ : Subgroup U} (hG : G₀ ≤ G) (hL : L₀ ≤ L)
    (hK : G₀ ⊓ K = L₀ ⊓ K) : IsAmalgam G₀ L₀ (G₀ ⊓ K) :=
  isAmalgam_iff.2 ⟨inf_le_left, hK ▸ inf_le_left, fun _ _ _ _ hx hxK =>
    h.notMem_of_red (red_of_le hG hL hK hx) hxK.2⟩

/-- With the notation of `of_le`, we have `⟨G₀, L₀⟩ ∩ G = G₀`. -/
theorem sup_inf_left (h : IsAmalgam G L K) {G₀ L₀ : Subgroup U} (hG : G₀ ≤ G) (hL : L₀ ≤ L)
    (hK : G₀ ⊓ K = L₀ ⊓ K) : (G₀ ⊔ L₀) ⊓ G = G₀ := by
  refine le_antisymm ?_ (le_inf le_sup_left hG)
  rintro x ⟨hx, hxG⟩
  obtain hx | ⟨b, c, n, hx⟩ := exists_red (K := G₀ ⊓ K) inf_le_left (hK ▸ inf_le_left) hx
  · exact hx.1
  · obtain ⟨rfl, rfl⟩ := (h.mem_side_iff (d := true) (red_of_le hG hL hK hx)).1 hxG
    exact (Red.one_iff.1 hx).2.1

/-- Amalgamated products are preserved and reflected by injective homomorphisms. -/
theorem map_iff {V : Type v} [Group V] {f : U →* V} (hf : Injective f) :
    IsAmalgam (G.map f) (L.map f) (K.map f) ↔ IsAmalgam G L K := by
  have key : ∀ {b c n y}, Red (G.map f) (L.map f) (K.map f) b c n y → ∃ x, f x = y ∧ Red G L K b c n x := by
    have hs : ∀ b, side (G.map f) (L.map f) b = (side G L b).map f := by rintro (_ | _) <;> rfl
    intro b c n y hy
    induction hy with
    | single hy hyK =>
      obtain ⟨x, hx, rfl⟩ := hs _ ▸ hy
      exact ⟨x, rfl, .single hx fun h => hyK (Subgroup.mem_map_of_mem f h)⟩
    | cons hy hyK _ ih =>
      obtain ⟨x, hx, rfl⟩ := hs _ ▸ hy
      obtain ⟨z, rfl, hz⟩ := ih
      exact ⟨x * z, map_mul f x z, .cons hx (fun h => hyK (Subgroup.mem_map_of_mem f h)) hz⟩
  simp only [isAmalgam_iff, Subgroup.map_le_map_iff_of_injective hf]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h b c n x hx hxK => ?_, ?_⟩
  · exact h b c n _ (hx.map hf) (Subgroup.mem_map_of_mem f hxK)
  · rintro h b c n y hy hyK
    obtain ⟨x, rfl, hx⟩ := key hy
    exact h b c n x hx ((Subgroup.mem_map_iff_mem hf).1 hyK)

open Monoid Monoid.PushoutI in
/-- The universal property of the amalgamated product. -/
theorem exists_hom (h : IsAmalgam G L K) {V : Type v} [Group V] (φ : G →* V) (ψ : L →* V)
    (hφψ : ∀ (k : U) (hG : k ∈ G) (hL : k ∈ L), φ ⟨k, hG⟩ = ψ ⟨k, hL⟩) :
    ∃ Φ : (G ⊔ L : Subgroup U) →* V, (∀ g : (G ⊔ L : Subgroup U), ∀ hg : (g : U) ∈ G, Φ g = φ ⟨g, hg⟩) ∧
      ∀ g : (G ⊔ L : Subgroup U), ∀ hg : (g : U) ∈ L, Φ g = ψ ⟨g, hg⟩ := by
  have hof : ∀ b (g : side G L b), amalgamHom h.le_left h.le_right (of b g) = g :=
    fun b g => amalgamHom_of h.le_left h.le_right g
  have hle : G ⊔ L ≤ (amalgamHom h.le_left h.le_right).range :=
    sup_le (fun g hg => ⟨_, hof true ⟨g, hg⟩⟩) fun g hg => ⟨_, hof false ⟨g, hg⟩⟩
  let e := MonoidHom.ofInjective h.injective
  have key : ∀ (g : (G ⊔ L : Subgroup U)) p, amalgamHom h.le_left h.le_right p = g →
      e.symm (Subgroup.inclusion hle g) = p :=
    fun g p hp => e.symm_apply_eq.2 (Subtype.ext hp.symm)
  let Ψ : PushoutI (incl h.le_left h.le_right) →* V :=
    PushoutI.lift (fun | true => φ | false => ψ) (φ.comp (Subgroup.inclusion h.le_left)) (by
      rintro (_ | _)
      · ext k
        exact (hφψ k (h.le_left k.2) (h.le_right k.2)).symm
      · rfl)
  refine ⟨Ψ.comp (e.symm.toMonoidHom.comp (Subgroup.inclusion hle)), fun g hg => ?_, fun g hg => ?_⟩
  · exact (congrArg Ψ (key g _ (hof true ⟨g, hg⟩))).trans (lift_of _ _ _ _)
  · exact (congrArg Ψ (key g _ (hof false ⟨g, hg⟩))).trans (lift_of _ _ _ _)

end IsAmalgam

end ECGroups
