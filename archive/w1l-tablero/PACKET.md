# HELD proposal: compatible read-only tables in the x86-64 linked-file checker

Base: fork main `ee3ac64876b9`; the diff also applies to `4804e0cac0ca`, where these files are the same. No file of main is changed. `checker.diff` is the full change of present files.
Marks: **[L]** checked lemma, **[X]** execution, **[R]** reading.

## 1. Decision

Accept or refuse this text for `formal/Bridge/Elf/X64/BinaryBridge.lean` (trusted; +116 −11 lines):

- `X64ElfSpec.shareRodata : Bool := false`: the tables of `rodataSecs` may share bytes where they agree.
- `insertTable`: sorts the tables by address.
- `x64CutTables`: one pass in address order. A table's section ends where the next table starts, if the two hold the same bytes in the shared part. The rest of the longer one goes on. If one shared byte differs, the section is not cut, and the present check `flatSecsOk` refuses the overlap.
- `x64SharedTables`, `X64ElfLayout.rodataSections`: with the flag, the cut sections; without it, main's list.
- `rawSections` reads `rodataSections`. The other added lines are the two lemmas that main's label theorem needs.

Not changed: `structuralOk`, `verifyX64ElfBytes`, `verifyX64Elf`, layout discovery, `mkX64Host`, each present theorem statement, and the layout type.
Two proofs in `Proofs/elf` change (`Linear.lean`, `HostExt.lean`), not their statements.

**Why the flag is in the specification.** The held base `e584b425c5` has it in the layout (`rodataFold`). The layout is untrusted and universally quantified in the end statements. There, a layout could turn the rule on for the signature and VM specifications. Here it cannot.

**What stays refused.** A table that shares a byte with a function, a GOT slot or another section (`flatSecsOk`). A table in a writable segment (`isReadOnly`). A table with a relocation in it (`noRelasInRange`).

**Alignment.** The function alignment check stays. Main has no alignment check for tables, and this change adds none. The held `rodataAlign` is a different rule. [R]

Not in this proposal: the relaxed TLS pair, the extra functions, relocated tables, table discovery, strict segments.

## 2. "Compatible"

Agreed with PublishP08; the same name is in both packets: `NativeRustcX64.BinaryBridge.TablesAgree`, in `Proofs/elf/Elf/X64/SharedTables.lean` (not trusted):

    def TablesAgree (a : Nat) (bs : List UInt8) (a' : Nat) (bs' : List UInt8) : Prop :=
      ∀ x, a ≤ x → x < a + bs.length → a' ≤ x → x < a' + bs'.length → bs[x - a]? = bs'[x - a']?

The checker gives it from acceptance. The contract side gives it from `TablesAt`.

## 3. Theorems (`src/elf/Elf/X64/SharedTables.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`) [L]

- `structuralOkExt_table_byte`: the host has byte `i` of each table at the table's label plus `i`.
- `structuralOkExt_tablesAgree`: each two tables are compatible.
- `structuralOkExt_table_apart`: no byte of a table is in a function, a GOT slot or a further section.
- `verifyX64Elf_table_bytes`: an accepted file has each table's bytes at its address, not writable. (`table_bytes` of `w1l-linkprem` is the same fact; keep one.)
- `rodataSections_off`: with the flag off, main's sections.
- The host theorems are on `mkX64HostExt`. `structuralOkExt_nil` and `mkX64HostExt_nil_prog` bring them to `mkX64Host`.

Flag off is main's checker: `x/OffIsMain.lean` has a copy of main's text and proves `verifyX64Elf_eq`: the same result for each file and layout, with the same message.
`structuralOk_layout`, `verifyX64Elf_layout` and `structuralOkExt_layout` keep their statements, for both values of the flag.

**Flag on refuses nothing that main accepts** (`src/elf/Elf/X64/SharedTablesOn.lean`, same axioms) [L], for all layouts:

- `sortedSections_share`: if `structuralOk` passes with the flag off, the sections with the flag on are the same, in the same order. So the host's program and sizes are the same.
- `structuralOk_share`: then `structuralOk` passes with the flag on.
- `verifyX64Elf_share_eq`: then the verdict on each file is the same, with the same message. `verifyX64Elf_share`: an accepted file stays accepted.
- If `structuralOk` refuses with the flag off, the flag can only add acceptance: that is the rule itself.
- Tables of length zero, equal addresses and touching tables need no exception. `insertTable` and `insertByVaddr` both keep list order at an equal address, and a table that ends at or before the next one is not cut. No change of `checker.diff` was necessary.
- `checkLinkedElfX64`: discovery does not read the flag, so it finds the same layout. [R]

## 4. Negative examples (`SharedTablesTest.lean`, `decide +kernel`) [L]

- One byte that differs in the shared part: equal address, inside, across the end, longer, and after an inner table. All refused by `structuralOk`.
- A table over the function: at its start, at its last byte, and from before it. Refused.
- Tables in a writable segment. Refused.
- A GOT slot over a table, also in the part after an inner table. Refused.
- Each shared layout with the flag off. Refused.
- Accepted with the flag off and on: a zero-length table before another at its address, at its end, two at one address, touching tables.
- Accepted only with the flag: a zero-length table inside another, or after it in the list at its address.
- Accepted with the flag: equal, inside, across, longer, all together, and disjoint.

## 5. The image `wave0.elf` (`x/RunImage.lean`) [X]

**Execution, with the GOT target checks omitted. This is not a final acceptance of the image.**

Inputs: `wave0.elf` sha256 `f5710578…4aa8e`, `layout.json` sha256 `2c98ea36…1f91d6`, read only. 718 functions, 751 tables, 34 GOT slots.

| Execution, GOT target checks omitted | Flag off | Flag on |
|---|---|---|
| Tables and GOT slots alone, full `verifyX64Elf` | refused | **accepted** |
| One byte of a shared table changed, `structuralOk` | – | refused |
| `structuralOk`, all | false | **true** |
| The same, with the first byte of each of 175 relocated tables and statics as sections | – | true |
| Full `verifyX64Elf`, all | refused: sections | refused: `disallowed prefix byte 0x66` at `0x87864` |
| 657 functions without a relaxed pair, 40 at a time beside all tables | – | all accepted |
| Control: 75 pairs restored in memory, all 718 functions, 40 at a time | – | all accepted |

So the table rule removes this rejection. In `verifyX64Elf`, only the relaxed TLS pair is left.
Limits: `gotSyms` and `hiddenSyms` were empty and `allowExt` was true, so the RELRO targets of the GOT slots were not checked. The layout came from the held file, not from main's discovery. Main's discovery finds only tables that code names (`BinaryBridge.lean:474`); it was not run past the first refusal.

## 6. Consumers on main

No verdict changes: each specification below has the flag off (`x/SpecsOff.lean`, `rfl`, for the three trusted ones [L]) and `verifyX64Elf_eq` applies.

- Signatures: `Bridge/SphincsAsm/Statement/BinaryX64.lean:34,70,217`; `Bridge/XmssAsm/Statement/BinaryX64.lean:42,218`; `Proofs/lean_sig_asm/SphincsAsm/{X64.lean:192, Witness/X64.lean:33,154,157}`; `XmssAsm/{X64.lean:136, Witness/X64.lean:31,110,113}`.
- VM: `Bridge/VmAsm/Statement/BinaryX64.lean:28,96`; `Proofs/lean_vm_asm/VmAsm/{X64/Of.lean:317, Witness/X64.lean:26, Witness/X64/Layout.lean:24,443}`; `run/elf_witness.py:59-77`.
- Prover: `Proofs/lean_prover_asm/ProverAsm/{Witness/X64.lean:34,59,62, Runtime/LibcWitness/Host.lean:116,137,141}`. Import only: `Witness/SeqHost.lean:3`, `SegRun/Top/Merge/MemLinks.lean:3`.
- Tools: `lean_sig_asm/cli/{CheckLinkedElfX64.lean:94-100, CheckLinkedElfXmssX64.lean:94-100, FuzzDecoderX64.lean:72,160}`, `lean_sig_asm/run/check-witness-layout-x64.lean:15`, `lean_vm_asm/cli/CheckLinkedElfVmX64.lean:78-87`.
- `Proofs/elf`: `Linear.lean:249-289`, `HostExt.lean:230-234` (repaired in the diff); `Ud2Size.lean`, `BinaryTest.lean` (no change).
- `formal/check-all.sh:325` lists `checkLinkedElfX64_verify`; no change.
- AArch64 has its own checker (`Bridge/Elf/Arm/BinaryBridge.lean`); not touched. [R]

158 modules of main import `BinaryBridge` directly or through others and compile again at a landing.

## 7. Runs (mode: `--kernel`; no `heavy_decide` in these files, so no strict run)

- Run 8 (`run1.txt`): 6 of 8 green: the changed `BinaryBridge`, `Linear`, `HostExt`, `Ud2Size`, `BinaryTest`, `SharedTablesTest`. Red: my lemma file and the file above it.
- Runs 9 and 10 (`run2.txt`, `run3.txt`): the lemma file red.
- Run 11 (`run4.txt`): 4 of 4 green: `SharedTables`, `SharedTablesTest`, `OffIsMain`, `ProverAsm.Witness.X64`.
- Run 13 (`run5.txt`): 8 of 8 green: `SphincsAsm.{X64, Witness.X64}`, `XmssAsm.{X64, Witness.X64}`, `LibcWitness.Host`, `SeqHost`, `SpecsOff`, `RunImage`.
- Run 14 (`run6.txt`): `SharedTablesTest` green with the new cases; the new lemma file red.
- Run 15 (`run7.txt`): 2 of 2 green: `SharedTablesOn`, `OnAxioms`.
- **Not built: `lean_vm_asm`** (the lane has no such package; run 12 did not start), the command-line tools, `MemLinks` and the modules above it. For the VM, `SpecsOff` checks the flag of its specification and [R] its proofs use only unchanged statements.

## 8. If approved

1. Apply `checker.diff`; add the three new files of `src/elf` (`SharedTables`, `SharedTablesOn`, `SharedTablesTest`) and import them in `Elf/X64.lean`.
2. Run the gates of `Proofs/elf`, `lean_sig_asm`, `lean_vm_asm` and `lean_prover_asm`, and the linked-ELF checks of the signatures and the VM on their real files.
3. `TCB.md`: no line changes while each specification has the flag off. The first specification that sets it needs a line there: "read-only tables may share bytes that agree".

## 9. Own errors

- Run 13 compiled 218 modules, more than the limit of about 60. I did not ask first. I counted only the dependents of the changed file, not the signature proofs that the lane had no build of. When I saw the number, the run had started; I asked to withdraw it, but the lane keeps a started run.
- Four runs were red by faults in my lemma files (an ambiguous name, missing types, one extra line).
- Run 12 asked for a package that the lane does not have.
