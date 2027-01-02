module

public import ProverAsm.Runtime.X64.LayoutShards
public import ProverAsm.Runtime.X64.LinkedFast
public import ProverAsm.Runtime.X64.TablesFast
public import ProverAsm.Runtime.X64.LoadedStops
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import ProverAsm.P02CertSrc.CodeMain
public import ProverAsm.P02CertSrc.HasCode
public import ProverAsm.P02CertSrc.LoadedNames
public import ProverAsm.Runtime.X64.LoadedBlock
public import ProverAsm.Runtime.X64.LinkedChecks
public import ProverAsm.Runtime.X64.CutTables
public import ProverAsm.P02CertSrc.NoAlias
public import ProverAsm.P02CertSrc.Entries
public import ProverAsm.P02CertSrc.TargetImage
public import ProverAsm.P02CertSrc.Statics
public import ProverAsm.P02CertSrc.Coverage
public import ProverAsm.P02CertSrc.PlacesApart
public import ProverAsm.P02CertSrc.PlacesOld
public import ProverAsm.P02CertSrc.LinkedPlacesImg
public import Bridge.ProverAsm.StatementX64.FunctionsMore
public import Bridge.ProverAsm.StatementX64.Rodata

/-!
# What the certificate says of a linked file

`LinkedFileFacts bs fs ts Xs` is the end statement of the certificate (`ProverAsm.P02Cert.End.linked_file`), for the layout of the prover that the lists `fs` (the functions),
`ts` (the cut tables) and `Xs` (the further sections) give. It is not the statement `P02` and does not replace it (see `ProverAsm.P02Cert.End` for what it leaves out).

For the bytes `bs`:

- `parse`: the bridge's parser accepts them, for a x86-64 file with a non-executable stack;
- `dynamic`: the file is `ET_DYN`, the loader binds it at once (`DT_BIND_NOW` or the flags), and it has an interpreter (`runsWithoutLoader = false`);
- `block`: the thread's block has `k` bytes (`PT_TLS`, rounded);
- `layout`, `stops`: the layout is the checker's (`structuralOkExt`, `proverLayoutOk`, the table of labels), and no other label is at the address of a stop entry;
- `linked`: the objects of the images are at their places (`linkedOk`: alignments, `TABLES` not at the address `0`, the read-only objects off the writable statics, vtables, GOT slots, thread-locals);
- `names`: each label of the layout is bound by the file (a symbol, a slot, a stub, an offset of a thread-local, or one of the nine `tls_index`es that the linker removed: `bindsAt`), the
  thread-locals have cells, and each label in an operand has an address (`namesOk`, no library);
- `first`: the file's first values that `FirstState` asks, the 16 bytes of each `tls_index`, and every object ends below `top` (`proverFirstOk`);
- `tables`: main's `verifyX64Elf` accepts the file with the layout's cut tables;
- `wholes`: each table of `proverRodata ++ proverRelroLocals` is WHOLE in the parsed file at the address of its label (main's `WholeTable`: read-only, all its bytes, no relocation writes them, aligned);
- `noalias`: `NoFileAlias`: no writable load segment of the file covers a file byte that a range in a non-writable load segment has (from the program headers);
- `functions`, `entries`: the layout's functions are the pinned ones (`proverFunctions ++ proverFunctionsMore`), and the two entry points are among them (`PinnedEntries`, the first part of main's `inventory_checked`, proved again in `Entries.lean` so that the certificate does not need the inventory's generated modules);
- `places`: `LinkedPlacesOf`, the four fields of the frozen `LinkedPlaces` on main's images (jump tables near, relocated tables placed, jump tables apart, statics off 0), in the host of the layout;
- `targets`: `imageOk` for `targetImage` (`TargetImage.lean`, from the held `P02M`): the 88 pointers, the 16 jump distances and the 3,016 plain bytes of the held relocated tables that no list of `proveImageAll` or `execOnly` has (for example `WHIR_QUERIES`, which `pcs::open` reads: its first pointer must lead to the counts 223, 56, 30). `ProverAsm.P02Cert.RefusedTargets` refuses each pointer (addend raised), each jump distance (one byte) and each plain table (one byte) changed once, and `WHIR_QUERIES` led to 112, 45, 27;
- `statics`: `staticsOk` (held `P02M`; the old checker\'s `x64StaticExtCheck`, `x64DataAlignCheck` and first bytes): each static of `proveImageAll` is off 0 in a writable segment off `PT_GNU_RELRO` and the dynamic section, the first bytes of the listed statics (`staticBytes`), the words the loader fills with an address (`staticWords`), the two symbols they name, and the guard key at a multiple of 8. `ProverAsm.P02Cert.Statics` refuses one changed first byte of each static with file bytes and one raised address word of each listed word;
- `covered`: every item of the held relocated tables, statics and tables that only a word names (`heldTables`, 175 tables) is reached by a test of `images`, `targets` or `statics` (`untiedNamed`), except those in `notTied` (none); and every function section has code (`hasCode`). Rodata is covered by `wholes`, which is for every table of the pinned lists. `ProverAsm.P02Cert.Coverage` refuses the held tables with the tests of `targetImage` taken away, with the statics' taken away, and with one plain byte of each table changed;
- `apart`: `PlacesApart` (held `placesApart`): the regions of the relocated words, the plain parts of such tables, the jump tables and the statics (`ownPlaces`), and the pinned read-only tables as the lists of `rawLists`, are apart: regions of different labels share no byte, and no pinned table has a byte of one of them (two pinned tables may share). `ProverAsm.P02Cert.PlacesApart` refuses the witness with its first interval moved up;
- `placesOld`: the four fields of the frozen `LinkedPlaces` (patch 1r4) on the held `proverRelro` (`pinnedRelro ++ pinnedTargets`) and `proverData` (`pinnedData`), for the layout's addresses, in numbers, with the OLD `tableAlign` (`tableAlignOld`, 8 for ten relocated tables);
- `header`: the first `PT_LOAD` maps the ELF header at the address 0 (`headerAtZero`), and every function is at a multiple of 16;
- `images`: each object of the two images (`proveImageAll`, `execOnly`) is in the file at the layout's address (`imageOk`);
- `code`: each section with an instruction is in the file: its range can be executed and not written, no relocation touches it, and main's `matchX64Program` accepts the bytes of each stretch
  between thread-local pairs, with the linker's 12 bytes at each pair (`SecCode`).

The tools that propose the literals (`objdump`, `readelf`, Lean's own parser) are no part of the statement: the kernel checks each literal.

**What it does not say, against the frozen `P02`** (the table of the gap page): (1) that the checker's own search returns this layout (`checkLinkedElfX64 … = .ok lay`): the layout is a given
literal, checked; (2) the rest of `inventory_checked` (the parsed lists and the symbolic executor); (3) any alias other than by a load segment: `noalias` says that no writable load segment has a file byte of a range in a non-writable one, not that nothing else maps or writes those bytes; (4) the library: `Cert.library` and `Cert.library_names` are
conditional on `LibAddrs`, a premise on the loader's addresses (and sizes, places, names, `abort` and `_Unwind_Resume` alone at theirs); they give the layout with the library, the imports at the entries' addresses, `stopsApart` and `namesOk` with it, and say nothing of what the library's functions do;
(5) the two entry calls are in `Cert.entry_calls`, beside this structure; (6) that the bytes are the shipped file: `bs = img S.C.t S.C.n`
is a premise, and the generator's hash check of `wave0.elf` is no theorem; (7) the machine's step at the linker's 12 bytes (`MovFs0`, a reading of the instruction), `__tls_get_addr`'s contract
and the thread pointer's word: premises of `SecCode.relaxed_refines`; (8) any process: it is a statement on a file; (9) the frozen text's `LinkedPlaces` (patch `LinkedPlaces-1r4`) is on `proverRelro`, `proverData` and `RelroItem`, which main does not have: `places` is its four fields on main's images (`LinkedPlacesOf`), with a table of `slots` bounded by its last relocated word;
(11) **symbol versions**: neither the old checker nor this statement reads `DT_VERSYM` or `DT_VERNEED`, so `sched_getaffinity@GLIBC_2.3.3` in place of `2.3.4` passes both; the file\'s imports are bound by name only; (12) what `targetImage`, `staticBytes` and `staticWords` do not reach of the held `proverRelro`, `proverData` and `proverStaticTargets` is not said by a kernel coverage check yet: that is `Cert.coverage`, which this commit does not have;
(10) the frozen `P02` itself is `FrozenP02.lean` (`Frozen.P02`, each name main lacks defined as in the drafts, file and line in its docstring); `Frozen.p02_of_facts` derives it from this structure, and every clause not proved is a hypothesis named `h_...`: `h_search`, `h_verify`, `h_ext`, `h_got`, `h_placed`, `h_places`, `h_tls`, `h_table664`, `h_scratch`, `h_labels`, `h_alias_code`, `h_alias_rodata`, `h_alias_relro`, `h_pair_ex`, `h_pair_bytes`. Proved there: `PinnedEntries`, `ET_DYN`, bind-now, `PT_INTERP`, `ExecutePlaceValueAligned`, `ExecuteTableAligned`, `EntryCall` for both entries, the two sites differ.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

structure LinkedFileFacts (bs : ByteArray) (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (k top : Nat) : Prop where
  parse : ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ f.ehdr.eMachine = EM_X86_64 ∧ f.hasNonExecStack = true
  dynamic : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → f.ehdr.eType = ET_DYN ∧ f.bindsNow = true ∧ f.runsWithoutLoader = false
  block : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → tlsBlock f = some k
  layout : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true ∧ proverLayoutOk (specOf fs ts) (layOf fs ts) Xs = true ∧
    ((layOf fs ts).labelTable (specOf fs ts)).all (fun e ↦ layoutAddr (specOf fs ts) (layOf fs ts) Xs e.1 == some e.2) = true
  stops : stopsApart (specOf fs ts) (layOf fs ts) Xs = true
  linked : linkedOk (dataSecs (specOf fs ts) (layOf fs ts) Xs) proveImageAll execOnly = true
  names : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f →
    namesOk f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) [] = true
  first : proverFirstOk (specOf fs ts) (layOf fs ts) Xs bs k k top = true
  tables : verifyX64Elf (specOf [] ts) bs (layOf [] ts) = .ok ()
  wholes : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ t ∈ ProverAsm.Statement.X64.proverRodata ++ ProverAsm.Statement.X64.proverRelroLocals,
    ∃ a, WholeTable ProverAsm.Statement.tableAlign f (t, a) ∧ layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1 = some a
  noalias : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → NoFileAlias f
  images : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f →
    imageOk f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) proveImageAll = true ∧ imageOk f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) execOnly = true
  code : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ Xs), hasCode s = true →
    SecCode f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) s
  functions : fs.map (·.1) = ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore
  entries : ProverAsm.Inventory.PinnedEntries
  places : ∃ hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true,
    ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    LinkedPlacesOf [proveImageAll, execOnly] ∧ ExecutePlaceValueAligned 0 ∧ ExecuteTableAligned 0
  interp : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∃ p ∈ f.phdrs, p.pType = PT_INTERP
  statics : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → staticsOk f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) = true
  targets : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → imageOk f (layoutAddr (specOf fs ts) (layOf fs ts) Xs) targetImage = true
  header : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → headerAtZero f = true ∧ ∀ a ∈ (layOf fs ts).codeAddrs, a % 16 = 0
  covered : untiedNamed = notTied ∧ (fs.map fnSec).all hasCode = true
  apart : PlacesApart (layoutAddr (specOf fs ts) (layOf fs ts) Xs)
  placesOld : PlacesNat (layoutAddr (specOf fs ts) (layOf fs ts) Xs) (pinnedRelro ++ pinnedTargets) pinnedData

end

end ProverAsm.P02CertSrc
