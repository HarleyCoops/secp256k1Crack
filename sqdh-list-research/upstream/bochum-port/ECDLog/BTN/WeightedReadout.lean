import ECDLog.BTN.Multigraph
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/-!
# Local weighted readout on the unchanged Boolean tensor network

Visible bits are assigned to incident vertices. Their dual-number weights
therefore preserve every vertex's original locality and the graph itself.
Parsimony identifies the resulting contraction with a sum over witness words.
This module proves finite algebra, not a contraction algorithm or runtime.
-/

namespace ECDLog

open scoped BigOperators
open scoped Classical

/-- Ring-valued local entries on exactly the graph of an existing BTN. -/
structure WeightedOn (N : BTN) (A : Type*) where
  entry : N.V → (N.E → Bool) → A
  entry_congr : ∀ v x y, (∀ e ∈ N.inc v, x e = y e) → entry v x = entry v y

noncomputable def WeightedOn.contract {N : BTN} {A : Type*} [CommSemiring A]
    (T : WeightedOn N A) : A :=
  ∑ x : N.E → Bool, ∏ v : N.V, T.entry v x

namespace BTN

variable {N : BTN} {B : ℕ} (ι : Fin B ↪ N.E)

/-- Each visible edge has one chosen incident owner. -/
structure BitOwners where
  vertex : Fin B → N.V
  incident : ∀ j, ι j ∈ N.inc (vertex j)

theorem exists_incident_of_multigraph (hm : N.IsMultigraph) (e : N.E) :
    ∃ v, e ∈ N.inc v := by
  have hp : 0 < (N.endpoints e).card := by
    change 0 < N.endpointCount e
    rw [hm e]
    decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
  exact ⟨v, N.mem_endpoints.mp hv⟩

noncomputable def BitOwners.ofMultigraph (hm : N.IsMultigraph) : BitOwners ι where
  vertex j := (exists_incident_of_multigraph hm (ι j)).choose
  incident j := (exists_incident_of_multigraph hm (ι j)).choose_spec

variable {R : Type*} [CommSemiring R]

/-- The dual-number tag `1 + r ε`, written by its two coordinates. -/
def readoutTag (r : R) : DualNumber R := (1, r)

@[simp] theorem readoutTag_fst (r : R) : (readoutTag r).fst = 1 := rfl
@[simp] theorem readoutTag_snd (r : R) : (readoutTag r).snd = r := rfl
@[simp] theorem readoutTag_zero : readoutTag (0 : R) = 1 := rfl

theorem readoutTag_eq (r : R) :
    readoutTag r = 1 + algebraMap R (DualNumber R) r * DualNumber.eps := by
  ext <;> simp [readoutTag, TrivSqZeroExt.algebraMap_eq_inl]

theorem readoutTag_mul (r s : R) :
    readoutTag r * readoutTag s = readoutTag (r + s) := by
  apply TrivSqZeroExt.ext
  · change (1 : R) * 1 = 1
    simp
  · change 1 * s + r * 1 = r + s
    simp [add_comm]

theorem prod_readoutTag {I : Type*} (s : Finset I) (f : I → R) :
    (∏ i ∈ s, readoutTag (f i)) = readoutTag (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      readoutTag_mul]

noncomputable def localReadout (O : BitOwners ι) (v : N.V) (x : N.E → Bool) : R := by
  classical
  exact ∑ j : Fin B, if O.vertex j = v then
    (((x (ι j)).toNat * 2 ^ j.val : ℕ) : R) else 0

theorem localReadout_congr (O : BitOwners ι) (v : N.V) (x y : N.E → Bool)
    (he : ∀ e ∈ N.inc v, x e = y e) : localReadout ι O v x = (localReadout ι O v y : R) := by
  classical
  unfold localReadout
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : O.vertex j = v
  · rw [ite_eq_left hj, ite_eq_left hj, he (ι j) (hj ▸ O.incident j)]
  · simp [hj]

theorem sum_localReadout (O : BitOwners ι) (x : N.E → Bool) :
    (∑ v : N.V, localReadout ι O v x) = (ofBits (x ∘ ι) : R) := by
  classical
  unfold localReadout
  rw [Finset.sum_comm]
  simp [ofBits]

/-- The local tag is exactly the product of the owned bit tags. -/
theorem localReadout_eq_product (O : BitOwners ι) (v : N.V) (x : N.E → Bool) :
    readoutTag (localReadout ι O v x : R) =
      ∏ j : Fin B, if O.vertex j = v then
        readoutTag ((((x (ι j)).toNat * 2 ^ j.val : ℕ) : R)) else 1 := by
  classical
  rw [localReadout, ← prod_readoutTag]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

noncomputable def weightedEntry (O : BitOwners ι) (v : N.V) (x : N.E → Bool) : DualNumber R := by
  classical
  exact if N.pred v x then readoutTag (localReadout ι O v x) else 0

theorem weightedEntry_congr (O : BitOwners ι) (v : N.V) (x y : N.E → Bool)
    (he : ∀ e ∈ N.inc v, x e = y e) : weightedEntry ι O v x = (weightedEntry ι O v y : DualNumber R) := by
  classical
  have hp : N.pred v x ↔ N.pred v y :=
    ⟨N.pred_congr v x y he, N.pred_congr v y x (fun e he' ↦ (he e he').symm)⟩
  unfold weightedEntry
  rw [hp, localReadout_congr ι O v x y he]

/-- The graph is retained literally: only its local entries are changed. -/
noncomputable def weightedReadout (O : BitOwners ι) : WeightedOn N (DualNumber R) where
  entry := weightedEntry ι O
  entry_congr := weightedEntry_congr ι O

theorem weighted_vertex_product (O : BitOwners ι) (x : N.E → Bool) :
    (∏ v : N.V, weightedEntry ι O v x : DualNumber R) =
      if N.Sat x then readoutTag (ofBits (x ∘ ι) : R) else 0 := by
  classical
  by_cases hx : N.Sat x
  · rw [ite_eq_left hx]
    have he : (∏ v : N.V, weightedEntry ι O v x : DualNumber R) =
        ∏ v : N.V, readoutTag (localReadout ι O v x : R) := by
      apply Finset.prod_congr rfl
      intro v _
      simp [weightedEntry, hx v]
    rw [he, prod_readoutTag, sum_localReadout]
  · have hn : ∃ v, ¬N.pred v x := not_forall.mp hx
    obtain ⟨v, hv⟩ := hn
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [weightedEntry, hv])

noncomputable def languageWords (L : Set (Fin B → Bool)) : Finset (Fin B → Bool) :=
  L.toFinite.toFinset

@[simp] theorem mem_languageWords (L : Set (Fin B → Bool)) (w : Fin B → Bool) :
    w ∈ languageWords L ↔ w ∈ L := by simp [languageWords]

@[simp] theorem card_languageWords (L : Set (Fin B → Bool)) :
    (languageWords L).card = L.ncard := (Set.ncard_eq_toFinset_card L).symm

/-- Actual contraction equals the witness-word sum, by parsimony. -/
theorem weighted_contract_eq_words (O : BitOwners ι) {L : Set (Fin B → Bool)}
    (h : N.EncodesParsimoniously ι L) :
    (weightedReadout ι O : WeightedOn N (DualNumber R)).contract =
      ∑ w ∈ languageWords L, readoutTag (ofBits w : R) := by
  classical
  unfold WeightedOn.contract weightedReadout
  simp only [weighted_vertex_product]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun x _ ↦ x ∘ ι)
  · intro x hx
    exact (mem_languageWords L _).2 (h.comp_mem (Finset.mem_filter.mp hx).2)
  · intro x hx y hy he
    exact h.injOn (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he
  · intro w hw
    obtain ⟨x, hx, he⟩ := h.exists_sat ((mem_languageWords L w).1 hw)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, he⟩
  · intro x hx
    rfl

theorem weighted_contract_fst (O : BitOwners ι) {L : Set (Fin B → Bool)}
    (h : N.EncodesParsimoniously ι L) :
    ((weightedReadout ι O : WeightedOn N (DualNumber R)).contract).fst = (L.ncard : R) := by
  classical
  rw [weighted_contract_eq_words ι O h, TrivSqZeroExt.fst_sum]
  simp

theorem weighted_contract_snd (O : BitOwners ι) {L : Set (Fin B → Bool)}
    (h : N.EncodesParsimoniously ι L) :
    ((weightedReadout ι O : WeightedOn N (DualNumber R)).contract).snd =
      ((∑ w ∈ languageWords L, ofBits w : ℕ) : R) := by
  classical
  rw [weighted_contract_eq_words ι O h, TrivSqZeroExt.snd_sum]
  simp

theorem language_ncard_le (L : Set (Fin B → Bool)) : L.ncard ≤ 2 ^ B := by
  have h := Set.ncard_le_ncard L.subset_univ
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] using h

private theorem readout_modulus_bound (B : ℕ) : 2 ^ B < 2 ^ (B + 1) := by
  have h : 0 < 2 ^ B := by positivity
  rw [pow_succ]
  omega

/-- The precision required for an exact count and a singleton word. -/
abbrev ReadoutCoefficients (B : ℕ) := ZMod (2 ^ (B + 1))

noncomputable def modularReadout (O : BitOwners ι) : DualNumber (ReadoutCoefficients B) :=
  (weightedReadout ι O : WeightedOn N (DualNumber (ReadoutCoefficients B))).contract

/-- The constant coefficient never wraps, even for a rejected large fiber. -/
theorem modularReadout_count (O : BitOwners ι) {L : Set (Fin B → Bool)}
    (h : N.EncodesParsimoniously ι L) :
    (modularReadout ι O).fst.val = L.ncard := by
  unfold modularReadout
  rw [weighted_contract_fst ι O h]
  exact ZMod.val_natCast_of_lt ((language_ncard_le L).trans_lt (readout_modulus_bound B))

/-- On a singleton fiber, the first coefficient is the exact witness word. -/
theorem modularReadout_singleton (O : BitOwners ι) (w : Fin B → Bool)
    (h : N.EncodesParsimoniously ι ({w} : Set (Fin B → Bool))) :
    (modularReadout ι O).snd.val = ofBits w := by
  unfold modularReadout
  rw [weighted_contract_snd ι O h]
  have hw : languageWords ({w} : Set (Fin B → Bool)) = {w} := by
    ext v
    simp
  rw [hw, Finset.sum_singleton]
  exact ZMod.val_natCast_of_lt ((ofBits_lt_two_pow w).trans (readout_modulus_bound B))

/-- Counting one and decoding the first coefficient returns an actual word
of the language represented by this very network. -/
theorem modularReadout_decode_mem (O : BitOwners ι) {L : Set (Fin B → Bool)}
    (h : N.EncodesParsimoniously ι L)
    (hc : (modularReadout ι O).fst.val = 1) :
    toBits B (modularReadout ι O).snd.val ∈ L := by
  have hcard : L.ncard = 1 := (modularReadout_count ι O h).symm.trans hc
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
  subst L
  rw [modularReadout_singleton ι O w h, toBits_ofBits]
  exact Set.mem_singleton w

end BTN
end ECDLog
