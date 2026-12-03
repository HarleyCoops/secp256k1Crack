import ECDLog.EC.PointAdd
import ECDLog.Master.DecompNetwork

/-!
# Parsimonious elliptic-curve decomposition

Uses the actual Bochum point-addition and affine-hash encodings. This
lightweight module avoids importing the full master-algorithm development.
The numbered point representation is identical to the one in
Master/EllipticCurve.lean, under a separate namespace to avoid conflicts.

Local extension of commit de03d4b7e49c94086d2132d87af71a3fbb7b528d.
The accompanying DecompNetwork.lean strengthening is required.
-/

namespace ECDLog.EC.BoundedDecomposition

open Master

def ptIdxEquiv (b : ℕ) : PtIdx b ≃ Fin (2 * b + 1) :=
  ((Equiv.sumCongr finOneEquiv.symm finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

def pointIfaceEquiv (b : ℕ) : Fin 3 × Fin (2 * b + 1) ≃ Fin 3 × PtIdx b :=
  (Equiv.refl _).prodCongr (ptIdxEquiv b).symm

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))

def pointWord (b : ℕ) (P : Points W) : Fin (2 * b + 1) → Bool :=
  pointBits W b P ∘ (ptIdxEquiv b).symm

theorem pointWord_injective {b : ℕ} (hp : p ≤ 2 ^ b) :
    Function.Injective (pointWord W b) :=
  fun P Q h ↦ pointBits_injective W hp <| funext fun k ↦ by
    simpa [pointWord] using congrFun h (ptIdxEquiv b k)

theorem groupOpLang_pointWord (b : ℕ) :
    groupOpLang (pointWord W b) = {w | w ∘ (pointIfaceEquiv b).symm ∈ addLang W b} := by
  ext w
  simp only [groupOpLang, addLang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, rfl⟩
    exact ⟨A, B, funext fun ⟨t, k⟩ ↦ by simp [pointWord, pointsBits, pointIfaceEquiv]⟩
  · rintro ⟨A, B, hw⟩
    refine ⟨A, B, funext fun ⟨t, i⟩ ↦ ?_⟩
    simpa [pointWord, pointsBits, pointIfaceEquiv] using congrFun hw (t, (ptIdxEquiv b).symm i)

/-- Reindexing the actual point-addition encoding preserves parsimony. -/
theorem groupOpLang_pointWord_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ (p b : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsShortNF]
      [W.IsElliptic], 3 < p → p < 2 ^ b →
      HasParsimoniousEncoding (groupOpLang (pointWord W b)) (C * (b + 1))
        (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC⟩ := ECDLog.EC.addLang_hasParsimoniousEncoding
  refine ⟨C, fun p b _ W _ _ hp hpb ↦ ?_⟩
  rw [groupOpLang_pointWord]
  exact (hC p b W hp hpb).comap (pointIfaceEquiv b)

/-- A parsimonious multigraph encoding of the actual EC decomposition with slot-dependent thresholds
language, with the original composition's edge and degree formulas. -/
theorem slotDecompLang_hasParsimoniousMultigraphEncoding :
    ∃ C : ℝ, ∀ (p b m h : ℕ) [Fact p.Prime]
      (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
      [Fact (ModulusFits (2 * b + 1) h)],
      3 < p → p < 2 ^ b → ∀ (σ : Seed m h) (τ : Fin m → ℕ) (R : Points W),
      HasParsimoniousMultigraphEncoding (Master.slotDecompLang (pointWord W b) σ τ R)
        (m * (2 * b + 1) + (m + 1) * (2 * b + 1) +
          9 * (6 * (2 * b + 1) + m * (C * (b + 1) + factorBaseEdges (2 * b + 1))))
        (max (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) (factorBaseDegree (2 * b + 1) : ℝ)) := by
  obtain ⟨C, hC⟩ := groupOpLang_pointWord_hasParsimoniousEncoding
  refine ⟨C, fun p b m h _ W _ _ _ hp hpb σ τ R ↦ ?_⟩
  obtain ⟨Γ, hΓs, hΓδ⟩ := hC p b W hp hpb
  obtain ⟨N, hNmg, hNs, hNδ⟩ :=
    Master.slotDecompLang_hasParsimoniousMultigraphEncoding
      (pointWord W b) (pointWord_injective W hpb.le) Γ σ τ R
  refine ⟨N, hNmg, hNs.trans ?_, hNδ.trans (max_le_max hΓδ le_rfl)⟩
  push_cast
  gcongr

/-- A parsimonious multigraph encoding of the actual EC slot-decomposition
language, with the original composition's edge and degree formulas. -/
theorem decompLang_hasParsimoniousMultigraphEncoding :
    ∃ C : ℝ, ∀ (p b m h : ℕ) [Fact p.Prime]
      (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
      [Fact (ModulusFits (2 * b + 1) h)],
      3 < p → p < 2 ^ b → ∀ (σ : Seed m h) (τ : ℕ) (R : Points W),
      HasParsimoniousMultigraphEncoding (Master.decompLang (pointWord W b) σ τ R)
        (m * (2 * b + 1) + (m + 1) * (2 * b + 1) +
          9 * (6 * (2 * b + 1) + m * (C * (b + 1) + factorBaseEdges (2 * b + 1))))
        (max (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) (factorBaseDegree (2 * b + 1) : ℝ)) := by
  obtain ⟨C, hC⟩ := slotDecompLang_hasParsimoniousMultigraphEncoding
  refine ⟨C, fun p b m h _ W _ _ _ hp hpb σ τ R ↦ ?_⟩
  exact hC p b m h W hp hpb σ (fun _ ↦ τ) R

end ECDLog.EC.BoundedDecomposition

