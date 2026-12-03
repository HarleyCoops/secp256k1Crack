import Mathlib

/-!
Square-labelled preprocessed walks. The online definitions receive only
the public input point, a hash/step function, and an endpoint lookup table.
The algebraic correctness is unconditional on the walk's distribution.
Coverage, explicit hash-family construction, and complexity are external.

A dictionary implementation is required for efficient endpoint lookup.
The candidate-set definition is a specification; a streaming implementation
reuses successive walk states rather than recomputing prefixes. No runtime
bound for Lean evaluation is claimed. The abstract lookup function below does
not assume square labels for arbitrary points: valid stored labels are constructed by labelledWalk from known seeds.
-/

namespace SqDH.PreprocessedWalks

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def pointStep (G : V) (h : V → K) (Y : V) : V :=
  Y + h Y • G

def labelledStep (G : V) (h : V → K) (YR : V × V) : V × V :=
  (pointStep G h YR.1, YR.2 + (2*h YR.1) • YR.1 + (h YR.1)^2 • G)

theorem labelledStep_correct (G : V) (h : V → K) (b : K) :
    labelledStep G h (b • G, (b^2) • G) =
      ((b+h (b • G)) • G, ((b+h (b • G))^2) • G) := by
  apply Prod.ext
  · simp [labelledStep, pointStep, add_smul]
  · change (b^2) • G + (2*h (b • G)) • (b • G) +
      (h (b • G))^2 • G = ((b+h (b • G))^2) • G
    rw [smul_smul, ← add_smul, ← add_smul]
    congr 1
    ring

def labelledWalk (G : V) (h : V → K) (b : K) (n : ℕ) : V × V :=
  (labelledStep G h)^[n] (b • G, (b^2) • G)

/-- All stored endpoints have actual square labels, without a square oracle. -/
theorem labelledWalk_correct (G : V) (h : V → K) (b : K) (n : ℕ) :
    ∃ c : K, labelledWalk G h b n = (c • G, (c^2) • G) := by
  induction n with
  | zero => exact ⟨b, rfl⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+h (c • G), ?_⟩
    rw [labelledWalk, Function.iterate_succ_apply']
    rw [show (labelledStep G h)^[n] (b • G, (b^2) • G) =
      (c • G, (c^2) • G) from hc]
    exact labelledStep_correct G h c

def onlineStep (G : V) (h : V → K) (Yd : V × K) : V × K :=
  (pointStep G h Yd.1, Yd.2 + h Yd.1)

def onlineWalk (G P : V) (h : V → K) (n : ℕ) : V × K :=
  (onlineStep G h)^[n] (P,0)

theorem onlineStep_invariant (G P : V) (h : V → K) (Y : V) (d : K)
    (invariant : Y = P + d • G) :
    (onlineStep G h (Y,d)).1 = P + (onlineStep G h (Y,d)).2 • G := by
  simp only [onlineStep, pointStep, add_smul]
  rw [invariant]
  abel

theorem onlineWalk_invariant (G P : V) (h : V → K) (n : ℕ) :
    (onlineWalk G P h n).1 = P + (onlineWalk G P h n).2 • G := by
  induction n with
  | zero => simp [onlineWalk]
  | succ n ih =>
    simp only [onlineWalk, Function.iterate_succ_apply']
    change (onlineStep G h (onlineWalk G P h n)).1 =
      P + (onlineStep G h (onlineWalk G P h n)).2 • G
    exact onlineStep_invariant G P h _ _ ih

def recover (G P R : V) (d : K) : V :=
  R - (2*d) • P - (d^2) • G

theorem recover_correct (G : V) (a d : K) :
    recover G (a • G) (((a+d)^2) • G) d = (a^2) • G := by
  simp only [recover, smul_smul, ← sub_smul]
  congr 1
  ring

def ValidTable (G : V) (lookup : V → Option V) : Prop :=
  ∀ Y R, lookup Y = some R → ∃ b : K, Y = b • G ∧ R = (b^2) • G

/-- A table constructed from labelled endpoints satisfies this pointwise
certificate. It is not a promise of lookup success on arbitrary inputs. -/
theorem validTable_of_labelledWalk
    (G : V) (h : V → K) (lookup : V → Option V)
    (stored : ∀ Y R, lookup Y = some R →
      ∃ b n, labelledWalk G h b n = (Y,R)) :
    ValidTable (K := K) G lookup := by
  intro Y R hit
  obtain ⟨b,n,hn⟩ := stored Y R hit
  obtain ⟨c,hc⟩ := labelledWalk_correct G h b n
  have eq := hn.symm.trans hc
  exact ⟨c, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

def outputAt (G P : V) (h : V → K) (lookup : V → Option V) (n : ℕ) :
    Option V :=
  (lookup (onlineWalk G P h n).1).map
    (fun R => recover G P R (onlineWalk G P h n).2)

theorem outputAt_correct
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (h : V → K) (lookup : V → Option V) (valid : ValidTable (K := K) G lookup)
    (a : K) (n : ℕ) (Q : V)
    (output : outputAt G (a • G) h lookup n = some Q) :
    Q = (a^2) • G := by
  unfold outputAt at output
  cases hit : lookup (onlineWalk G (a • G) h n).1 with
  | none => simp [hit] at output
  | some R =>
    have out : recover G (a • G) R (onlineWalk G (a • G) h n).2 = Q := by
      simpa [hit] using output
    obtain ⟨b,hb,hR⟩ := valid _ R hit
    have scalar : b = a + (onlineWalk G (a • G) h n).2 := by
      apply faithful
      change b • G = (a + (onlineWalk G (a • G) h n).2) • G
      rw [← hb, onlineWalk_invariant, add_smul]
    rw [← out, hR, scalar]
    exact recover_correct G a _

/-- A fixed-length online scan collects successful endpoint hits. All
successful outputs coincide, so this is a singleton list or the empty list. -/
noncomputable def candidateList
    (G P : V) (h : V → K) (lookup : V → Option V) (N : ℕ) : Finset V := by
  classical
  exact (Finset.range (N+1)).biUnion
    (fun n => (outputAt G P h lookup n).toFinset)

theorem candidateList_subset
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (h : V → K) (lookup : V → Option V) (valid : ValidTable (K := K) G lookup)
    (a : K) (N : ℕ) :
    candidateList G (a • G) h lookup N ⊆ {(a^2) • G} := by
  classical
  intro Q hQ
  obtain ⟨n,hn,hout⟩ := Finset.mem_biUnion.mp hQ
  have out : outputAt G (a • G) h lookup n = some Q := by
    simpa using hout
  exact Finset.mem_singleton.mpr (outputAt_correct G faithful h lookup valid a n Q out)

theorem candidateList_card_le_one
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (h : V → K) (lookup : V → Option V) (valid : ValidTable (K := K) G lookup)
    (a : K) (N : ℕ) :
    (candidateList G (a • G) h lookup N).card ≤ 1 := by
  classical
  exact (Finset.card_le_card (candidateList_subset G faithful h lookup valid a N)).trans
    (by simp)

/-- The extra square label does not change the underlying preprocessed walk. -/
theorem labelledWalk_point (G : V) (h : V → K) (b : K) (n : ℕ) :
    (labelledWalk G h b n).1 = (pointStep G h)^[n] (b • G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [labelledWalk, Function.iterate_succ_apply']
    change pointStep G h (labelledWalk G h b n).1 =
      pointStep G h ((pointStep G h)^[n] (b • G))
    rw [ih]

/-- Producing a point has exactly the same event as finding a table endpoint. -/
theorem outputAt_isSome
    (G P : V) (h : V → K) (lookup : V → Option V) (n : ℕ) :
    (outputAt G P h lookup n).isSome =
      (lookup (onlineWalk G P h n).1).isSome := by
  simp [outputAt]

end SqDH.PreprocessedWalks
#print axioms SqDH.PreprocessedWalks.outputAt_correct
#print axioms SqDH.PreprocessedWalks.candidateList_card_le_one
