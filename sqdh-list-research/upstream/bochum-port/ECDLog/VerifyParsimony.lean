import ECDLog.EC.SingletonReadout
import ECDLog.Master.SparseHashMoments

/-! Axiom audit for the local parsimonious network strengthening. -/

#print axioms ECDLog.Master.factorBaseLang_hasCompactParsimoniousEncoding
#print axioms ECDLog.Master.factorBaseLang_hasParsimoniousEncoding_factorBase
#print axioms ECDLog.Master.decompLang_hasParsimoniousEncoding
#print axioms ECDLog.Master.decompLang_hasParsimoniousMultigraphEncoding
#print axioms ECDLog.Master.tupleBits_injective
#print axioms ECDLog.Master.decompLang_ncard
#print axioms ECDLog.Master.parsimoniousDecomp_contract
#print axioms ECDLog.EC.BoundedDecomposition.pointWord_injective
#print axioms ECDLog.EC.BoundedDecomposition.groupOpLang_pointWord_hasParsimoniousEncoding
#print axioms ECDLog.EC.BoundedDecomposition.decompLang_hasParsimoniousMultigraphEncoding

#print axioms ECDLog.BTN.exists_incident_of_multigraph
#print axioms ECDLog.BTN.weightedEntry_congr
#print axioms ECDLog.BTN.weighted_vertex_product
#print axioms ECDLog.BTN.weighted_contract_eq_words
#print axioms ECDLog.BTN.weighted_contract_fst
#print axioms ECDLog.BTN.weighted_contract_snd
#print axioms ECDLog.BTN.modularReadout_count
#print axioms ECDLog.BTN.modularReadout_singleton
#print axioms ECDLog.BTN.modularReadout_decode_mem

#print axioms ECDLog.Master.slotDecompLang_ncard
#print axioms ECDLog.Master.parsimoniousSlotDecomp_contract
#print axioms ECDLog.Master.slotDecompLang_hasParsimoniousMultigraphEncoding
#print axioms ECDLog.EC.BoundedDecomposition.slotDecompLang_hasParsimoniousMultigraphEncoding
#print axioms ECDLog.EC.SlotSingletonReadout.numberedNetwork_graph
#print axioms ECDLog.EC.SlotSingletonReadout.readout_count
#print axioms ECDLog.EC.SlotSingletonReadout.singleton_readout_spec
#print axioms ECDLog.EC.SingletonReadout.singleton_readout_spec
#print axioms ECDLog.Master.SparseHashMoments.sum_centered_size_sq
#print axioms ECDLog.Master.SparseHashMoments.affine_factorBase_mean
#print axioms ECDLog.Master.SparseHashMoments.affine_factorBase_variance
#print axioms ECDLog.Master.SparseHashMoments.slot_factorBase_variance
#print axioms ECDLog.Master.SparseHashMoments.sum_slot_factorBase_variance_le
