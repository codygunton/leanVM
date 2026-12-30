module

public import ProverAsm.Runtime.X64.LinkedAddrs
public import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Heavy

/-!
# `LinkOk proveImageAll` and merged constants

`run_layers` has three shuffle tables of the same 32 bytes, `.LCPI635_0`, `.LCPI636_0` and `.LCPI637_0`. A linker puts
equal mergeable constants at one address. Then `LinkOk proveImageAll`, a part of `LegalCall`, is false: its `groups`
clause asks that the tables of the commitment's sink and of `transform` are pairwise apart.
-/

namespace ProverAsm.Runtime.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

public section

/-- **`LinkOk proveImageAll` is false where the linker merged two shuffle tables.** -/
theorem linkOk_proveImageAll_not [Kraken.Labels] (he : addrOf ".LCPI635_0" = addrOf ".LCPI636_0") :
    ¬ LinkOk proveImageAll := by
  have h0 : 0 < layersShuffleBytes.length := by decide +kernel
  refine linkOk_not_of_same (g := (ProverAsm.Contract.Commit.Merkle.absorbTables ++ transformTables, _))
    (t := (".LCPI635_0", layersShuffleBytes)) (t' := (".LCPI636_0", layersShuffleBytes))
    (List.mem_append_right _ List.mem_cons_self) ?_ h0 h0 he
  refine .trans ?_ (List.sublist_append_right _ transformTables)
  refine .trans ?_ (List.sublist_append_left runLayersTables _)
  refine .trans ?_ (List.sublist_append_right twiddleTables _)
  exact .cons_cons _ (.cons_cons _ (List.nil_sublist _))

end

#guard_axioms linkOk_proveImageAll_not

end ProverAsm.Runtime.X64
