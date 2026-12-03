import Mathlib

/-!
# Probabilistic lists of square-Diffie--Hellman candidates

For a prime-order cyclic group, put K = ZMod q and let G generate the group.
The actual generator below takes only G, P, a public finite set T, and a fresh
uniform scalar r. It never receives the unknown discrete logarithm a.

The point-valued theorems prove that, when T contains neither zero nor opposite
pairs, the output has |T| distinct elements and succeeds for exactly 2*|T| values
of r, for every fixed input P = a • G. Thus its success probability is 2*|T|/q.
For T = {1,...,L}, 2*L < q suffices. The recurrence permits O(log q + L)
group operations; this complexity statement is not formalized.

The blinding section proves algebraic correctness and finite error counts.
The selection section proves that a point repeated across different lists is
uniquely recoverable if the target repeats and no wrong point repeats.

For a fresh, stateless generator with uniform-input success epsilon, independent
private affine masks give the following mathematical consequence:
N unblinded lists of size at most L yield the true square as the unique repeated
point with probability at least
  1 - (1-epsilon)^N - N*epsilon*(1-epsilon)^(N-1)
    - N*(N-1)*L^2/(q-1).
The iid probability calculation and union bound are not formalized here.
Shared setup requires a conditional guarantee or independently resampled setup.

None of these results supplies an efficient generator with substantial success.
The fixed-affine counting theorem does not bound arbitrary coordinate-dependent
elliptic-curve algorithms. The partial baby-step/giant-step lemmas only count
covered scalar values; they do not formalize an implementation.

Related primary literature defines list-square-DH explicitly:
Haitner and Segev, "Tighter Concrete Security for the Simplest OT" (2025),
https://cic.iacr.org/p/2/1/11/pdf, Section 3.
-/

open scoped BigOperators

namespace SqDHListGenerator

def pointCandidate
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (r t : K) : V :=
  (2*r) • P + (t^2-r^2) • G

theorem affine_square_candidate_iff
    {K : Type*} [Field K] (a r t : K) :
    a^2 = (2*r)*a+(t^2-r^2) ↔ a=r+t ∨ a=r-t := by
  have shift : a^2 = (2*r)*a+(t^2-r^2) ↔ (a-r)^2=t^2 := by
    constructor <;> intro h <;> linear_combination h
  rw [shift, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h

theorem group_candidate_iff
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (a r t : K) :
    pointCandidate G (a • G) r t = (a^2) • G ↔ a=r+t ∨ a=r-t := by
  unfold pointCandidate
  rw [smul_smul, ← add_smul, faithful.eq_iff, eq_comm]
  exact affine_square_candidate_iff a r t

theorem shifted_guess_coverage_card
    {K : Type*} [Field K] [DecidableEq K]
    (a : K) (T : Finset K)
    (noOpposites : ∀ s ∈ T, ∀ t ∈ T, s ≠ -t) :
    ((T.image fun t => a+t) ∪ (T.image fun t => a-t)).card = 2*T.card := by
  have disjoint : Disjoint (T.image fun t => a+t) (T.image fun t => a-t) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,heq⟩ := Finset.mem_image.mp hy
    apply noOpposites s hs t ht
    apply add_left_cancel (a := a)
    simpa [sub_eq_add_neg] using heq.symm
  rw [Finset.card_union_of_disjoint disjoint]
  rw [Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)]
  rw [Finset.card_image_of_injective _ (fun x y h => sub_right_injective h)]
  omega

/-- Uniform r succeeds on exactly 2*|T| of the field's values, for each fixed a. -/
theorem randomized_list_success_card
    {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (a : K) (T : Finset K)
    (noOpposites : ∀ s ∈ T, ∀ t ∈ T, s ≠ -t) :
    (Finset.univ.filter fun r : K =>
      ∃ t ∈ T, a^2 = (2*r)*a+(t^2-r^2)).card = 2*T.card := by
  have sets : (Finset.univ.filter fun r : K =>
      ∃ t ∈ T, a^2 = (2*r)*a+(t^2-r^2)) =
      (T.image fun t => a+t) ∪ (T.image fun t => a-t) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      affine_square_candidate_iff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨t,ht,h|h⟩
      · right
        exact ⟨t,ht,by linear_combination h⟩
      · left
        exact ⟨t,ht,by linear_combination h⟩
    · rintro (⟨t,ht,h⟩|⟨t,ht,h⟩)
      · exact ⟨t,ht,Or.inr (by linear_combination h)⟩
      · exact ⟨t,ht,Or.inl (by linear_combination h)⟩
  rw [sets]
  exact shifted_guess_coverage_card a T noOpposites

theorem consecutive_candidate_update
    {K : Type*} [Field K] (a r t : K) :
    (2*r)*a+((t+1)^2-r^2) =
      ((2*r)*a+(t^2-r^2))+(2*t+1) := by ring

theorem affine_candidate_list_card
    {K : Type*} [Field K] [DecidableEq K]
    (a r : K) (T : Finset K)
    (noOpposites : ∀ s ∈ T, ∀ t ∈ T, s ≠ -t) :
    (T.image fun t => (2*r)*a+(t^2-r^2)).card = T.card := by
  apply Finset.card_image_iff.mpr
  intro s hs t ht eq
  have squares : s^2=t^2 := by linear_combination eq
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp squares).resolve_right (noOpposites s hs t ht)

/-- This bounds fixed affine expressions, not arbitrary adaptive algorithms. -/
theorem affine_candidates_success_card_le
    {K I : Type*} [Field K] [DecidableEq K] [Fintype I]
    (S : Finset K) (u v : I → K) :
    (S.filter fun a => ∃ i, a^2=u i*a+v i).card ≤ 2*Fintype.card I := by
  classical
  let good (i : I) := S.filter fun a => a^2=u i*a+v i
  have small : ∀ i, (good i).card ≤ 2 := by
    intro i
    let p : Polynomial K := Polynomial.X^2 - Polynomial.C (u i)*Polynomial.X -
      Polynomial.C (v i)
    have deg : p.natDegree ≤ 2 := by
      dsimp [p]
      compute_degree!
    have nonzero : p ≠ 0 := by
      intro hz
      have hc := congrArg (fun q : Polynomial K => q.coeff 2) hz
      norm_num [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
    by_contra h
    apply nonzero
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (good i)
    · intro a ha
      have eq := (Finset.mem_filter.mp ha).2
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination eq
    · omega
  have union : (S.filter fun a => ∃ i, a^2=u i*a+v i) =
      Finset.univ.biUnion good := by
    ext a
    simp [good]
  rw [union]
  calc
    _ ≤ Finset.univ.card*2 :=
      Finset.card_biUnion_le_card_mul Finset.univ good 2 (fun i _ => small i)
    _ = _ := by simp [Nat.mul_comm]

theorem partial_bsgs_coverage (b g a : ℕ) (positive : 0 < b) :
    (∃ i < b, ∃ j < g, a=i+b*j) ↔ a<b*g := by
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    nlinarith
  · intro h
    refine ⟨a%b, Nat.mod_lt _ positive, a/b, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using h)
    · exact (Nat.mod_add_div a b).symm

theorem partial_bsgs_success_card (n b g : ℕ)
    (positive : 0 < b) (fits : b*g ≤ n) :
    (Finset.univ.filter fun a : Fin n =>
      ∃ i < b, ∃ j < g, a.val=i+b*j).card = b*g := by
  simp_rw [partial_bsgs_coverage b g _ positive]
  by_cases strict : b*g<n
  · let k : Fin n := ⟨b*g, strict⟩
    have same : (Finset.univ.filter fun a : Fin n => a.val<b*g) = Finset.Iio k := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [same, Fin.card_Iio]
  · have eq : b*g=n := by omega
    simp [eq]


noncomputable def candidateList
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (r : K) (T : Finset K) : Finset V := by
  classical
  exact T.image (pointCandidate G P r)

theorem point_candidate_update
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (r t : K) :
    pointCandidate G P r (t+1) =
      pointCandidate G P r t + (2*t+1) • G := by
  have hs : (t+1)^2-r^2 = (t^2-r^2)+(2*t+1) := by ring
  simp only [pointCandidate, hs, add_smul]
  abel

theorem point_list_card
    {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (a r : K) (T : Finset K)
    (noOpposites : ∀ s ∈ T, ∀ t ∈ T, s ≠ -t) :
    (candidateList G (a • G) r T).card = T.card := by
  classical
  unfold candidateList
  apply Finset.card_image_iff.mpr
  intro s hs t ht he
  have scalar : (2*r)*a+(s^2-r^2) = (2*r)*a+(t^2-r^2) := by
    apply faithful
    simpa only [add_smul, smul_smul, pointCandidate] using he
  have squares : s^2=t^2 := by linear_combination scalar
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp squares).resolve_right (noOpposites s hs t ht)

/-- This counts success of the actual point-valued generator, not a scalar oracle. -/
theorem point_list_success_card
    {K V : Type*} [Field K] [DecidableEq K] [Fintype K]
    [AddCommGroup V] [Module K V] [DecidableEq V]
    (G : V) (faithful : Function.Injective (fun c : K => c • G))
    (a : K) (T : Finset K)
    (noOpposites : ∀ s ∈ T, ∀ t ∈ T, s ≠ -t) :
    (Finset.univ.filter fun r : K =>
      (a^2) • G ∈ candidateList G (a • G) r T).card = 2*T.card := by
  have sets :
      (Finset.univ.filter fun r : K =>
        (a^2) • G ∈ candidateList G (a • G) r T) =
      (Finset.univ.filter fun r : K =>
        ∃ t ∈ T, a^2=(2*r)*a+(t^2-r^2)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      candidateList, Finset.mem_image, group_candidate_iff G faithful,
      affine_square_candidate_iff]
  rw [sets]
  exact randomized_list_success_card a T noOpposites

end SqDHListGenerator

namespace Semaev.ListSquareBlinding

/-- This bijection expresses independence of u and the blinded scalar. -/
def blindEquiv {K : Type*} [Field K] (a : K) :
    (Kˣ × K) ≃ (Kˣ × K) where
  toFun uv := (uv.1, (uv.1 : K)*a+uv.2)
  invFun uz := (uz.1, uz.2-(uz.1 : K)*a)
  left_inv := by rintro ⟨u,v⟩; simp
  right_inv := by rintro ⟨u,z⟩; simp

def unblind
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (G P Q : M) (u v : K) : M :=
  (u^2)⁻¹ • (Q-(2*u*v) • P-(v^2) • G)

theorem unblind_error
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (G Q : M) (a u v : K) (hu : u ≠ 0) :
    unblind G (a • G) Q u v-(a^2) • G =
      (u^2)⁻¹ • (Q-((u*a+v)^2) • G) := by
  have hs : (u^2)⁻¹*(u*a+v)^2 =
      (u^2)⁻¹*((2*u*v)*a)+(u^2)⁻¹*v^2+a^2 := by
    field_simp
    ring
  simp only [unblind, smul_sub, smul_smul, mul_assoc, hs, add_smul]
  abel

theorem unblind_correct
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (G : M) (a u v : K) (hu : u ≠ 0) :
    unblind G (a • G) (((u*a+v)^2) • G) u v = (a^2) • G := by
  have h := unblind_error G (((u*a+v)^2) • G) a u v hu
  simp only [sub_self, smul_zero, sub_eq_zero] at h
  exact h

theorem square_scale_fibre_card
    {K : Type*} [Field K] [DecidableEq K]
    (multipliers : Finset K) (c e : K) (hc : c ≠ 0) :
    (multipliers.filter (fun u => u^2*c=e)).card ≤ 2 := by
  let s := multipliers.filter (fun u => u^2*c=e)
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have hsub : s ⊆ {a,-a} := by
      intro u hu
      have ha' : a^2*c=e := (Finset.mem_filter.mp ha).2
      have hu' : u^2*c=e := (Finset.mem_filter.mp hu).2
      have hsq : u^2=a^2 := mul_right_cancel₀ hc (hu'.trans ha'.symm)
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h|h
      · simp [h]
      · simp [h]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hempty : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change s.card ≤ 2
    rw [hempty]
    simp

theorem square_scale_list_card
    {K : Type*} [Field K] [DecidableEq K]
    (multipliers errors : Finset K) (c : K) (hc : c ≠ 0) :
    (multipliers.filter (fun u => u^2*c ∈ errors)).card ≤ 2*errors.card := by
  have hsub : multipliers.filter (fun u => u^2*c ∈ errors) ⊆
      errors.biUnion (fun e => multipliers.filter (fun u => u^2*c=e)) := by
    intro u hu
    have h := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr
      ⟨u^2*c,h.2,Finset.mem_filter.mpr ⟨h.1,rfl⟩⟩
  calc
    _ ≤ (errors.biUnion
        (fun e => multipliers.filter (fun u => u^2*c=e))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ e ∈ errors, (multipliers.filter (fun u => u^2*c=e)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ errors, 2 :=
      Finset.sum_le_sum fun e _ => square_scale_fibre_card multipliers c e hc
    _ = _ := by simp [Nat.mul_comm]

theorem square_scale_intersection_card
    {K : Type*} [Field K] [DecidableEq K]
    (multipliers wrong errors : Finset K)
    (nonzero : ∀ c ∈ wrong, c ≠ 0) :
    (multipliers.filter (fun u => ∃ c ∈ wrong, u^2*c ∈ errors)).card ≤
      2*wrong.card*errors.card := by
  have hsub : multipliers.filter (fun u => ∃ c ∈ wrong, u^2*c ∈ errors) ⊆
      wrong.biUnion (fun c => multipliers.filter (fun u => u^2*c ∈ errors)) := by
    intro u hu
    obtain ⟨hum,c,hc,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hum,he⟩⟩
  calc
    _ ≤ (wrong.biUnion
        (fun c => multipliers.filter (fun u => u^2*c ∈ errors))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ c ∈ wrong,
        (multipliers.filter (fun u => u^2*c ∈ errors)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ wrong, 2*errors.card :=
      Finset.sum_le_sum fun c hc =>
        square_scale_list_card multipliers errors c (nonzero c hc)
    _ = _ := by simp; ring

/-- Sum over every blinded input; error lists may depend arbitrarily on that
input, but not on the independent private multiplier u. -/
theorem blinded_input_total_bad_count
    {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (multipliers wrong : Finset K) (errors : K → Finset K) (L : ℕ)
    (nonzero : ∀ c ∈ wrong, c ≠ 0)
    (size : ∀ z, (errors z).card ≤ L) :
    (∑ z : K, (multipliers.filter
      (fun u => ∃ c ∈ wrong, u^2*c ∈ errors z)).card) ≤
        2*wrong.card*L*Fintype.card K := by
  calc
    _ ≤ ∑ z : K, 2*wrong.card*(errors z).card :=
      Finset.sum_le_sum fun z _ =>
        square_scale_intersection_card multipliers wrong (errors z) nonzero
    _ ≤ ∑ _z : K, 2*wrong.card*L :=
      Finset.sum_le_sum fun z _ =>
        Nat.mul_le_mul_left (2*wrong.card) (size z)
    _ = _ := by simp [Nat.mul_comm]

end Semaev.ListSquareBlinding

namespace Semaev.ListSquareSelection

noncomputable def repeatedCandidates
    {I V : Type*} [Fintype I] (lists : I → Finset V) : Finset V := by
  classical
  exact (Finset.univ.biUnion lists).filter
    (fun x => ∃ i j, i ≠ j ∧ x ∈ lists i ∧ x ∈ lists j)

theorem repeated_eq_singleton
    {I V : Type*} [Fintype I]
    (lists : I → Finset V) (target : V)
    (twice : ∃ i j, i ≠ j ∧ target ∈ lists i ∧ target ∈ lists j)
    (noWrong : ∀ x, x ≠ target →
      ¬ ∃ i j, i ≠ j ∧ x ∈ lists i ∧ x ∈ lists j) :
    repeatedCandidates lists = {target} := by
  classical
  ext x
  constructor
  · intro hx
    have h := (Finset.mem_filter.mp hx).2
    have he : x=target := by
      by_contra hn
      exact noWrong x hn h
    simp [he]
  · intro hx
    have he : x=target := Finset.mem_singleton.mp hx
    subst x
    obtain ⟨i,j,hij,hi,hj⟩ := twice
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩,
      ⟨i,j,hij,hi,hj⟩⟩

end Semaev.ListSquareSelection
