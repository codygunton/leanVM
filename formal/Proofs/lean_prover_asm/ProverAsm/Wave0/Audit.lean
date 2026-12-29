import ProverAsm.Wave0.TlsPair
import ProverAsm.Wave0.Sections
import ProverAsm.Wave0.Aligned
import ProverAsm.Wave0.Compose
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # The axioms of P.03's results: an error if one uses more than Lean's three -/

open Lean Elab Command Wave0.LoadBind in
run_cmd do
  for n in [
      ``tlsPairCorrespondence_of_P02,
      ``tlsPairCorrespondence_of_contracts,
      ``tlsPairCorrespondence_noRuntime,
      ``tlsPairCorrespondence_hugeStack,
      ``relaxed_meets_access,
      ``parse_headers,
      ``fixedMapping_of_vma,
      ``binding_of_segment,
      ``rodata_loaded,
      ``rodata_model,
      ``relro_model,
      ``exists_model,
      ``loaderImage_of_words,
      ``gotSlots_of_loader,
      ``placeValue_aligned,
      ``static_aligned,
      ``sections_apart,
      ``imageSectionsApart,
      ``executePlaceValueAligned_zero,
      ``executeTableAligned_zero,
      ``P03_noRuntime,
      ``P03_of,
      ``executePlaceValueAligned_bias,
      ``executeTableAligned_bias,
      ``fixedMapping_sub,
      ``segment_of_binding,
      ``image_headers,
      ``rodata_placed_at,
      ``table_placed,
      ``section_noWrap,
      ``dlogTable_align_one,
      ``pair_next] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all (fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "{n}: {ax}"
