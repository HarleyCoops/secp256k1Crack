import ECDLog.EC.ParsimoniousDecomp
import ECDLog.BTN.WeightedReadout

/-!
# Singleton readout from the actual elliptic-curve decomposition network

Only the interface is numbered differently. The original network graph is
retained, and the checked local weighted transformation returns its unique
ordered point tuple whenever the exact count coefficient is one.
The definitions use classical choices, like the source encodings. This is
mathematical correctness, not executable contraction or a runtime theorem.
-/

namespace ECDLog

open scoped BigOperators Classical

/-- Reindex the interface of a particular parsimonious encoding, retaining
its underlying graph literally. -/
def ParsimoniousEncoding.reindex {I J : Type} {L : Set (I → Bool)}
    (G : ParsimoniousEncoding I L) (e : J ≃ I) :
    ParsimoniousEncoding J {w | w ∘ e.symm ∈ L} := by
  have henc : G.net.Encodes (e.toEmbedding.trans G.ι) {w | w ∘ e.symm ∈ L} := ⟨fun w ↦ by
    rw [Set.mem_ofPred_eq, G.encodes.mem_iff]
    constructor
    · rintro ⟨x, hx, hxw⟩
      refine ⟨x, hx, funext fun j ↦ ?_⟩
      have he := congrFun hxw (e j)
      simpa using he
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, funext fun i ↦ by simp⟩⟩
  exact ⟨⟨G.net, _, henc⟩, ⟨henc, fun x hx y hy he ↦
    G.parsimonious.injOn hx hy (funext fun i ↦ by
      have hi := congrFun he (e.symm i)
      simpa using hi)⟩⟩

@[simp] theorem ParsimoniousEncoding.reindex_net {I J : Type} {L : Set (I → Bool)}
    (G : ParsimoniousEncoding I L) (e : J ≃ I) : (G.reindex e).net = G.net := rfl

namespace EC.SlotSingletonReadout

open Master BoundedDecomposition

variable {p b m h : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
    [Fact (ModulusFits (2 * b + 1) h)]
    (hp : 3 < p) (hpb : p < 2 ^ b)
    (σ : Seed m h) (τ : Fin m → ℕ) (R : Points W)

/-- The particular parsimonious EC network supplied by the checked
point-addition and affine-membership construction. -/
noncomputable def tupleNetwork :
    ParsimoniousEncoding (Fin m × Fin (2 * b + 1))
      (slotDecompLang (pointWord W b) σ τ R) :=
  (BoundedDecomposition.slotDecompLang_hasParsimoniousMultigraphEncoding.choose_spec
    p b m h W hp hpb σ τ R).choose

theorem tupleNetwork_isMultigraph :
    (tupleNetwork W hp hpb σ τ R).net.IsMultigraph :=
  (BoundedDecomposition.slotDecompLang_hasParsimoniousMultigraphEncoding.choose_spec
    p b m h W hp hpb σ τ R).choose_spec.1

def tupleIndexEquiv (m b : ℕ) :
    Fin (m * (2 * b + 1)) ≃ Fin m × Fin (2 * b + 1) := finProdFinEquiv.symm

def numberedLanguage : Set (Fin (m * (2 * b + 1)) → Bool) :=
  {w | w ∘ (tupleIndexEquiv m b).symm ∈ slotDecompLang (pointWord W b) σ τ R}

noncomputable def numberedNetwork :
    ParsimoniousEncoding (Fin (m * (2 * b + 1))) (numberedLanguage W σ τ R) :=
  (tupleNetwork W hp hpb σ τ R).reindex (tupleIndexEquiv m b)

/-- Numbering the interface changes neither the vertices nor the edges,
incidences or predicates of the original network. -/
theorem numberedNetwork_graph :
    (numberedNetwork W hp hpb σ τ R).net = (tupleNetwork W hp hpb σ τ R).net := rfl

noncomputable def owners : BTN.BitOwners (numberedNetwork W hp hpb σ τ R).ι :=
  BTN.BitOwners.ofMultigraph (numberedNetwork W hp hpb σ τ R).ι
    (tupleNetwork_isMultigraph W hp hpb σ τ R)

noncomputable def readout : DualNumber (BTN.ReadoutCoefficients (m * (2 * b + 1))) :=
  BTN.modularReadout (numberedNetwork W hp hpb σ τ R).ι (owners W hp hpb σ τ R)

noncomputable def decodedBits : Fin (m * (2 * b + 1)) → Bool :=
  toBits (m * (2 * b + 1)) (readout W hp hpb σ τ R).snd.val

/-- The actual weighted network counts ordered curve-point decompositions. -/
theorem readout_count :
    (readout W hp hpb σ τ R).fst.val = (slotDecompSet (pointWord W b) σ τ R).ncard := by
  have hc := BTN.modularReadout_count (numberedNetwork W hp hpb σ τ R).ι
    (owners W hp hpb σ τ R) (numberedNetwork W hp hpb σ τ R).parsimonious
  have hn := (numberedNetwork W hp hpb σ τ R).parsimonious.contract_eq_ncard
  have ht := Master.parsimoniousSlotDecomp_contract (pointWord W b)
    (pointWord_injective W hpb.le) σ τ R (tupleNetwork W hp hpb σ τ R)
  exact hc.trans (hn.symm.trans ht)

theorem decodedBits_mem (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    decodedBits W hp hpb σ τ R ∈ numberedLanguage W σ τ R :=
  BTN.modularReadout_decode_mem (numberedNetwork W hp hpb σ τ R).ι
    (owners W hp hpb σ τ R) (numberedNetwork W hp hpb σ τ R).parsimonious hc

/-- Decoding the first coefficient produces the bits of a valid tuple of
actual Mathlib curve points. -/
theorem decoded_tuple_exists (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    ∃ A ∈ slotDecompSet (pointWord W b) σ τ R,
      tupleBits (pointWord W b) A =
        decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm :=
  decodedBits_mem W hp hpb σ τ R hc

/-- The tuple determined by the decoded bits; existence and uniqueness are
proved from the network readout, without an additional decomposition oracle. -/
noncomputable def decodedTuple (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    Fin m → Points W :=
  (decoded_tuple_exists W hp hpb σ τ R hc).choose

theorem decodedTuple_mem (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    decodedTuple W hp hpb σ τ R hc ∈ slotDecompSet (pointWord W b) σ τ R :=
  (decoded_tuple_exists W hp hpb σ τ R hc).choose_spec.1

theorem decodedTuple_bits (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    tupleBits (pointWord W b) (decodedTuple W hp hpb σ τ R hc) =
      decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm :=
  (decoded_tuple_exists W hp hpb σ τ R hc).choose_spec.2

theorem decodedTuple_slot (hc : (readout W hp hpb σ τ R).fst.val = 1) (i : Fin m) :
    decodedTuple W hp hpb σ τ R hc i ∈ factorBase (pointWord W b) (σ i) (τ i) :=
  (decodedTuple_mem W hp hpb σ τ R hc).1 i

theorem decodedTuple_sum (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    (∑ i, decodedTuple W hp hpb σ τ R hc i) = R :=
  (decodedTuple_mem W hp hpb σ τ R hc).2

/-- Every valid ordered slot decomposition is the recovered tuple. -/
theorem decodedTuple_unique (hc : (readout W hp hpb σ τ R).fst.val = 1)
    (A : Fin m → Points W) (hA : A ∈ slotDecompSet (pointWord W b) σ τ R) :
    A = decodedTuple W hp hpb σ τ R hc := by
  have hn : (slotDecompSet (pointWord W b) σ τ R).ncard = 1 :=
    (readout_count W hp hpb σ τ R).symm.trans hc
  obtain ⟨A0, hset⟩ := Set.ncard_eq_one.mp hn
  have hd := decodedTuple_mem W hp hpb σ τ R hc
  rw [hset, Set.mem_singleton_iff] at hA hd
  exact hA.trans hd.symm

/-- End-to-end singleton specification: existence, actual slot memberships,
the target sum, the decoded bits and uniqueness of the tuple. -/
theorem singleton_readout_spec (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    ∃ A : Fin m → Points W,
      (∀ i, A i ∈ factorBase (pointWord W b) (σ i) (τ i)) ∧
      (∑ i, A i) = R ∧
      tupleBits (pointWord W b) A =
        decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm ∧
      ∀ A' ∈ slotDecompSet (pointWord W b) σ τ R, A' = A := by
  exact ⟨decodedTuple W hp hpb σ τ R hc,
    decodedTuple_slot W hp hpb σ τ R hc,
    decodedTuple_sum W hp hpb σ τ R hc,
    decodedTuple_bits W hp hpb σ τ R hc,
    decodedTuple_unique W hp hpb σ τ R hc⟩

end EC.SlotSingletonReadout

/-! The original uniform-threshold API is the constant-slot specialization. -/
namespace EC.SingletonReadout

open Master BoundedDecomposition

variable {p b m h : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
    [Fact (ModulusFits (2 * b + 1) h)]
    (hp : 3 < p) (hpb : p < 2 ^ b)
    (σ : Seed m h) (τ : ℕ) (R : Points W)

noncomputable def tupleNetwork :
    ParsimoniousEncoding (Fin m × Fin (2 * b + 1))
      (decompLang (pointWord W b) σ τ R) :=
  SlotSingletonReadout.tupleNetwork W hp hpb σ (fun _ ↦ τ) R

theorem tupleNetwork_isMultigraph :
    (tupleNetwork W hp hpb σ τ R).net.IsMultigraph :=
  SlotSingletonReadout.tupleNetwork_isMultigraph W hp hpb σ (fun _ ↦ τ) R

abbrev tupleIndexEquiv (m b : ℕ) :
    Fin (m * (2 * b + 1)) ≃ Fin m × Fin (2 * b + 1) :=
  SlotSingletonReadout.tupleIndexEquiv m b

def numberedLanguage : Set (Fin (m * (2 * b + 1)) → Bool) :=
  SlotSingletonReadout.numberedLanguage W σ (fun _ ↦ τ) R

noncomputable def numberedNetwork :
    ParsimoniousEncoding (Fin (m * (2 * b + 1))) (numberedLanguage W σ τ R) :=
  SlotSingletonReadout.numberedNetwork W hp hpb σ (fun _ ↦ τ) R

theorem numberedNetwork_graph :
    (numberedNetwork W hp hpb σ τ R).net = (tupleNetwork W hp hpb σ τ R).net :=
  SlotSingletonReadout.numberedNetwork_graph W hp hpb σ (fun _ ↦ τ) R

noncomputable def owners : BTN.BitOwners (numberedNetwork W hp hpb σ τ R).ι :=
  SlotSingletonReadout.owners W hp hpb σ (fun _ ↦ τ) R

noncomputable def readout : DualNumber (BTN.ReadoutCoefficients (m * (2 * b + 1))) :=
  SlotSingletonReadout.readout W hp hpb σ (fun _ ↦ τ) R

noncomputable def decodedBits : Fin (m * (2 * b + 1)) → Bool :=
  SlotSingletonReadout.decodedBits W hp hpb σ (fun _ ↦ τ) R

theorem readout_count :
    (readout W hp hpb σ τ R).fst.val = (decompSet (pointWord W b) σ τ R).ncard :=
  SlotSingletonReadout.readout_count W hp hpb σ (fun _ ↦ τ) R

theorem decodedBits_mem (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    decodedBits W hp hpb σ τ R ∈ numberedLanguage W σ τ R :=
  SlotSingletonReadout.decodedBits_mem W hp hpb σ (fun _ ↦ τ) R hc

theorem decoded_tuple_exists (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    ∃ A ∈ decompSet (pointWord W b) σ τ R,
      tupleBits (pointWord W b) A =
        decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm :=
  SlotSingletonReadout.decoded_tuple_exists W hp hpb σ (fun _ ↦ τ) R hc

noncomputable def decodedTuple (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    Fin m → Points W :=
  SlotSingletonReadout.decodedTuple W hp hpb σ (fun _ ↦ τ) R hc

theorem decodedTuple_mem (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    decodedTuple W hp hpb σ τ R hc ∈ decompSet (pointWord W b) σ τ R :=
  SlotSingletonReadout.decodedTuple_mem W hp hpb σ (fun _ ↦ τ) R hc

theorem decodedTuple_bits (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    tupleBits (pointWord W b) (decodedTuple W hp hpb σ τ R hc) =
      decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm :=
  SlotSingletonReadout.decodedTuple_bits W hp hpb σ (fun _ ↦ τ) R hc

theorem decodedTuple_slot (hc : (readout W hp hpb σ τ R).fst.val = 1) (i : Fin m) :
    decodedTuple W hp hpb σ τ R hc i ∈ factorBase (pointWord W b) (σ i) τ :=
  SlotSingletonReadout.decodedTuple_slot W hp hpb σ (fun _ ↦ τ) R hc i

theorem decodedTuple_sum (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    (∑ i, decodedTuple W hp hpb σ τ R hc i) = R :=
  SlotSingletonReadout.decodedTuple_sum W hp hpb σ (fun _ ↦ τ) R hc

theorem decodedTuple_unique (hc : (readout W hp hpb σ τ R).fst.val = 1)
    (A : Fin m → Points W) (hA : A ∈ decompSet (pointWord W b) σ τ R) :
    A = decodedTuple W hp hpb σ τ R hc :=
  SlotSingletonReadout.decodedTuple_unique W hp hpb σ (fun _ ↦ τ) R hc A hA

theorem singleton_readout_spec (hc : (readout W hp hpb σ τ R).fst.val = 1) :
    ∃ A : Fin m → Points W,
      (∀ i, A i ∈ factorBase (pointWord W b) (σ i) τ) ∧
      (∑ i, A i) = R ∧
      tupleBits (pointWord W b) A =
        decodedBits W hp hpb σ τ R ∘ (tupleIndexEquiv m b).symm ∧
      ∀ A' ∈ decompSet (pointWord W b) σ τ R, A' = A :=
  SlotSingletonReadout.singleton_readout_spec W hp hpb σ (fun _ ↦ τ) R hc

end EC.SingletonReadout

end ECDLog
