# Phantom tls_index windows on the linked prover ELF (DecoderExt piece 5)

Owner: lane A, DecoderExt piece 5 (worker TlsPhantom). Status: analysis of one linked ELF. Read-only. No Lean was built. Nothing in this file is a Lean proof.

Context: decision 20 (ii). On the linked ELF the linker relaxes every local-dynamic access, so a `S@TLSLD` label has no real GOT pair. The linked host gives each such label a PHANTOM 16-byte window that the proof chooses (a witness, not trust). Base statements: `TlsIndexAt` (a-loadertls bcd9540c3e: mapped, no wrap, word at +8 is 0), `tlsIndexSyms` and `imageRegions` / `ImageSectionsApart` / `ImageSafe` / `GotApart` as lane B's held draft b-ga-tlsindex-held 03edfcfd90 states them.

## Scope of the evidence

- The assembly inventory supports ONLY the label SET: the pinned assembly names exactly the 9 `@TLSLD` labels of `tlsIndexSyms`, each operand of `leaq S@TLSLD(%rip), %rdi` followed by `callq __tls_get_addr@PLT` (75 pairs). The assembly does not establish the linked layout. It does not give a GOT pair, an address, or disjoint addresses for these labels. All addresses below come from the bytes of one linked ELF.
- The ELF: `/home/devops/prover-fv/tmp/tlsphantom/prover.elf` on pfv-a, sha256 `9968472def1b462141a110feeea5a31fbd14a7a99306e2e08cf46e78cfc363ca`. Made by job `tlsph-link` (pfv-submit, exit 0) with `formal/Proofs/lean_prover_asm/run/link-prover.sh` (blob `0d8ff1a129`, equal to lane A's a-decode20 bef6a5917d), the command that `check-all.sh` runs before `check-linked-elf-prover-x64`. Input: the pinned `prover-x86v3clmul.s`, sha256 `643eaaae3eec256f1ad25cbf04b6f53c1f5418cd1f4f1f4310b4449fe56f724a`, equal to `formal/Bridge/rustc_prover/SHA256SUMS`. Toolchain: Debian clang 19.1.7, the system GNU ld. The toolchain was not rebuilt.
- Reproduction: the link is not byte-reproducible (the build id changes). An earlier link of the same assembly (`tmp/pp/prover.elf`) differs from this ELF in the first segment (0x0..0xad30) only at 20 bytes of `.note.gnu.build-id` (0x3b9..0x3cc), and in 0x0..0x500 (all 9 windows) at no byte. `tmp/d20g/prover.elf` is a different link and differs in many bytes. The windows are facts about this ELF; the checker must find them again on each ELF.
- Analysis: `docs/ai/prover-fv/drafts/tls-phantom-windows.py` (copy on pfv-a `tmp/tlsphantom/tlsph.py`, sha256 `909c7990…`), job `tlsph-an2` (exit 0), output `tmp/tlsphantom/an.txt` (sha256 `4738dfef…`). Other inputs: `prover-names.txt` (blob `41921c5c85`, bef6a5917d), `Rodata.lean` (bef6a5917d), `Image.lean` (03edfcfd90, for `tlsIndexSyms`).

## The ELF

| PT_LOAD | vaddr | filesz | memsz | flags | sections |
|---|---|---|---|---|---|
| phdr 2 | 0x0 | 0xad30 | 0xad30 | R | .note.gnu.property .note.gnu.build-id .interp .gnu.hash .dynsym .dynstr .gnu.version .gnu.version_r .rela.dyn .rela.plt |
| phdr 3 | 0xb000 | 0x167f11 | 0x167f11 | R E | .init .plt .plt.got .text .fini |
| phdr 4 | 0x173000 | 0x287dc | 0x287dc | R | .rodata .eh_frame_hdr .eh_frame .gcc_except_table .note.ABI-tag |
| phdr 5 | 0x19c7a0 | 0x9578 | 0x9608 | RW | .tdata .tbss .init_array .fini_array .data.rel.ro .dynamic .got .data .bss |

PT_TLS 0x19c7a0, memsz 0xa0, align 8. GNU_RELRO 0x19c7a0, size 0x8860. `DT_FLAGS` BIND_NOW, `DT_FLAGS_1` NOW PIE. No `.got.plt` section (GNU ld with `-z now` puts the jump slots in `.got`). Dynamic relocations: 1606 `R_X86_64_RELATIVE`, 65 `R_X86_64_GLOB_DAT` in `.rela.dyn`; 2 `R_X86_64_JUMP_SLOT` in `.rela.plt` (`__tls_get_addr` at 0x1a4de8, `_Unwind_Resume` at 0x1a4df0). No `DT_TEXTREL`: every relocation is in phdr 5.

## (1) The 9 windows

Rule (the rule of the piece 5 draft, `discoverX64ElfLayout`): a 16-aligned address in a PT_LOAD segment without PF_W and without PF_X, whose 16 loaded bytes are zero and which no dynamic relocation overlaps. This ELF has 183 such windows. The 9 windows below are the first 9 in address order. All are in phdr 2, below 0x500.

The assignment of window to label below follows the order of `tlsIndexSyms`. Each check below is the same for each window, so any permutation is equally valid. The draft checker assigns in the order of first use in `spec.codeFns`, and it skips a window that a discovered section takes; the Lean witness must use the checker's own result.

| label (`…@TLSLD`) | window | file offset | place | bytes 0..7 (first word) | bytes 8..15 (offset word) |
|---|---|---|---|---|---|
| `parallel` IN_TASK | 0xc0..0xd0 | 0xc0 | program header table (phdr 2: p_vaddr, p_paddr) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `parallel` WORKER_ID | 0x320..0x330 | 0x320 | program header table (GNU_STACK entry) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `ntt::scratch` SCRATCH | 0x330..0x340 | 0x330 | program header table (GNU_STACK entry) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `RandomState::new` KEYS | 0x410..0x420 | 0x410 | `.dynsym` entry 0 (the null symbol) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `std::thread` SPAWN_HOOKS | 0x430..0x440 | 0x430 | `.dynsym` (st_value, st_size of an undefined symbol) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `panic_count` LOCAL_PANIC_COUNT | 0x460..0x470 | 0x460 | `.dynsym` (same) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `thread::current` CURRENT | 0x490..0x4a0 | 0x490 | `.dynsym` (same) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `thread::current::id` ID | 0x4c0..0x4d0 | 0x4c0 | `.dynsym` (same) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |
| `thread_local::destructors::list` DTORS | 0x4f0..0x500 | 0x4f0 | `.dynsym` (same) | 00 00 00 00 00 00 00 00 | 00 00 00 00 00 00 00 00 |

Full labels, in this order: the 9 strings of `tlsIndexSyms` (03edfcfd90 `Image.lean`), from `_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD` to `_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@TLSLD`.

Loaded mapping: phdr 2 has filesz = memsz, offset 0 and vaddr 0, so each window is file bytes at file offset = vaddr, with no zero-fill tail. The script reads the bytes the loader maps (file bytes below p_filesz, zero above) and, as a second dump, the raw file bytes; both dumps are the 16 zero bytes above for each window.

## (2) The checks of each window

Each check passed for each of the 9 windows (script output "ALL OK" for each):

| check | result |
|---|---|
| no wrap: vaddr + 16 < 2^64 | yes (largest end 0x500) |
| segment PF_R only (no PF_W, no PF_X) | yes (phdr 2, flags R) |
| 16 loaded bytes zero; first word 0; offset word (bytes 8..15) 0 | yes (dumps above) |
| no dynamic relocation over the 16 bytes | yes (no relocation in phdr 2) |
| apart from each other | yes (16-aligned, distinct) |
| apart from every writable segment (phdr 5: .tdata, .tbss, .init_array, .fini_array, .data.rel.ro, .dynamic, .got, .data, .bss) | yes (windows < 0x500, phdr 5 starts at 0x19c7a0) |
| apart from `relroRegions proverData` (the 13 statics, from `.symtab`) | yes; the statics are at 0x1a5010..0x1a5da8 (`.data`, `.bss`) |
| apart from `GotApart`'s regions (the 8-byte slot of each of the 13 `runtimeSyms`, from GLOB_DAT / JUMP_SLOT) | yes; the slots are at 0x1a4de8 (`__tls_get_addr`) .. 0x1a4ff0 (`memcpy`), all in `.got` |
| apart from the `.rodata` output section (0x173000..0x1826a1) | yes |

The 13 statics of `proverData` on this ELF (`.symtab`, each found once): MIN.0 0x1a5d20 (8, .bss); TOPOLOGY 0x1a52e8 (24, .data); GLOBAL_PANIC_COUNT 0x1a5da0 (8, .bss); OS_FUNCTIONS 0x1a5310 (8); POOL 0x1a5300 (16); ThreadId COUNTER 0x1a5d68 (8, .bss); g_pow TABLES 0x1a5010 (56); bounded_dlog TABLE 0x1a5048 (664); GETRANDOM_AVAILABLE.0 0x1a5ce8 (1); GRND_INSECURE_AVAILABLE.0 0x1a5ce9 (1); DEVICE 0x1a5cec (8); DLSYM.1 0x1a5cf8 (8); guard DTORS 0x1a5d00 (16).

The runtime GOT slots on this ELF: log10 0x1a4df8, memset 0x1a4e10, posix_memalign 0x1a4e30, malloc 0x1a4e68, free 0x1a4ea8, __cxa_thread_atexit_impl 0x1a4ec8, syscall 0x1a4ef0, bcmp 0x1a4f28, memmove 0x1a4f58, calloc 0x1a4f90, realloc 0x1a4fd0, memcpy 0x1a4ff0, __tls_get_addr 0x1a4de8 (JUMP_SLOT). None is missing.

`relroRegions proverRelro` and `tableRegions proverRodata`: their labels are mostly `.L` labels, which are not in `.symtab`, so this file gives no per-label address. Section argument: each of the 491 table and static labels of `Rodata.lean` is in the pinned assembly, in an input section `.rodata*` (358), `.data.rel.ro*` (120), `.data*` (10) or `.bss*` (3). These go to the output sections `.rodata` (phdr 4) and `.data.rel.ro`, `.data`, `.bss` (phdr 5). Phdr 2 holds only the ELF header, the program header table and sections that the linker makes. Thus the real place of each table is apart from the windows. Limit: the address that `discoverX64ElfLayout` gives a read-only table that no instruction names is the first place of its bytes in a read-only segment, which can be in phdr 2 (for example, a table of zero bytes). `ImageSectionsApart` (03edfcfd90) does not require a window apart from a read-only table, and the piece 5 draft skips each window that a discovered section takes, so such a case moves a window and does not make a check fail.

## (3) The relaxed sites against the ingested pairs (clause (c))

In the pinned assembly: 75 pairs `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`, each followed (within 4 lines) by a use of `S@DTPOFF(%rax)` of the same `S`. 66 pairs are in ingested functions (`prover-names.txt`, INGESTED 1). 9 pairs are in std functions that `prover-names.txt` does not list (`resume_unwind`, `panic_with_hook`, `is_zero_slow_path`, `catch_unwind::cleanup`, `init_current`, `Thread::new`'s thread start, `__eprint`, the TLS destructors' `register` and `guard::key::enable::run`).

In the linked `.text`: exactly 75 occurrences of the 12 relaxed bytes `66 66 66 64 48 8b 04 25 00 00 00 00` (`mov %fs:0, %rax`), and no instruction that names `__tls_get_addr` (llvm-objdump of all of `.text`).

Correspondence, per function: for each function of `.symtab`, the number of relaxed sites in the linked code equals the number of pairs in that function of the assembly (no function differs). The k-th site in address order is the k-th pair in source order. Each correspondence is confirmed by the instruction after the site: the first use of `%rax` in the next 6 instructions has the displacement `tpoff(S) + addend`, where `tpoff(S)` = st_value(S) - 0xa0 (PT_TLS memsz rounded to its alignment, `File.tlsTpoff`) and `S`, `addend` come from the assembly's `S@DTPOFF+addend(%rax)`. 75 of 75 confirmed. Each pair's `@DTPOFF` symbol is its `@TLSLD` symbol.

Count per label:

| label | ingested pairs = linked relaxed sites in ingested functions | all pairs = all linked relaxed sites | tpoff(S) |
|---|---|---|---|
| IN_TASK | 34 | 34 | -0x48 |
| WORKER_ID | 21 | 21 | -0x40 |
| SCRATCH | 7 | 7 | -0xa0 |
| KEYS | 2 | 2 | -0x28 |
| SPAWN_HOOKS | 2 | 2 | -0x78 |
| LOCAL_PANIC_COUNT | **0** | 4 | -0x38 |
| CURRENT | **0** | 2 | -0x10 |
| ID | **0** | 1 | -0x8 |
| DTORS | **0** | 2 | -0x68 |
| total | 66 | 75 | |

Result: every relaxed site corresponds to exactly one pair, and every pair to exactly one relaxed site. No relaxed site is outside a pair; no pair is unrelaxed.

**Finding (vacuity).** For 5 labels the coverage is not vacuous (each has at least 2 ingested pairs). For 4 labels (LOCAL_PANIC_COUNT, CURRENT, ID, DTORS) the ingested code has NO pair: their only uses are in the 9 std functions outside `prover-names.txt`. For them, clause (1) of `LoaderTls` and `TlsIndexAt` constrain no ingested instruction. Also, the piece 5 draft collects its `@TLSLD` labels from the pairs of `spec.codeFns` only, so it gives `tlsAddrs` entries to the 5 used labels and to none of these 4, while 03edfcfd90's `imageRegions` takes all 9 of `tlsIndexSyms`. DECISION for B / EndTheorem12: (a) piece 5 also places a phantom window for each label of `tlsIndexSyms` that no ingested pair uses (the windows above stay valid: 9 windows exist), or (b) `tlsIndexSyms` shrinks to the 5 labels that the ingested code uses. Lane A's recommendation: (a), because the 4 labels are labels of the pinned assembly, `tlsIndexSyms` already lists them, and (a) changes no statement.

**DECIDED (Agent B, 2026-12-24): (a).** Piece 5 places a phantom window for EVERY label of `tlsIndexSyms` (all 9), not only for the labels of `spec.codeFns` pairs. `tlsIndexSyms` and the held G-a text (03edfcfd90) stay unchanged: no trusted change. `imageRegions` has a linked address for each of the 9 labels. Piece 5's checker change: collect the `@TLSLD` labels from `tlsIndexSyms` (or from the pairs of `codeFns` together with `tlsIndexSyms`), not from the pairs of `codeFns` only.

The 4 labels without an ingested pair take the windows 0x460 (LOCAL_PANIC_COUNT), 0x490 (CURRENT), 0x4c0 (ID) and 0x4f0 (DTORS). Section (2)'s checks are the same for these 4 windows, and each passed: 16 loaded bytes 0 (first word 0, offset word 0), phdr 2 flags R only, no relocation, no wrap, apart from the other 8 windows, from phdr 5, from the 13 `proverData` statics and from the 13 `runtimeSyms` GOT slots (`GotApart`).

Where the pairs of these 4 labels are used. Each function is outside `prover-names.txt` (not ingested). The column "callees.txt" says whether `formal/Bridge/rustc_prover/ingest/callees.txt` (bef6a5917d) lists the function as a callee of the ingested code. Each site is relaxed on the linked ELF and has the local-exec displacement (mapping table below, rows "no").

| label | function | asm line | linked site | callees.txt |
|---|---|---|---|---|
| LOCAL_PANIC_COUNT | `_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_path` | 326344 | 0x13604 | yes |
| LOCAL_PANIC_COUNT | `_RNvNvNtCs8ZKwes1zzDd_3std9panicking12catch_unwind7cleanup` | 416538 | 0x18439 | yes |
| LOCAL_PANIC_COUNT | `_RNvNtCs8ZKwes1zzDd_3std9panicking15panic_with_hook` | 325011 | 0x135f25 | no |
| LOCAL_PANIC_COUNT | `_RNvNtCs8ZKwes1zzDd_3std9panicking13resume_unwind` | 409172 | 0x15924d | no (`callees.txt` lists `std::panic::resume_unwind`, another function) |
| CURRENT | `_RNvNtNtCs8ZKwes1zzDd_3std6thread7current12init_current` | 405351 | 0x18064 | yes |
| CURRENT | `_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start` | 406649 | 0x1586e3 | no |
| ID | `_RNvNtNtCs8ZKwes1zzDd_3std2io5stdio7__eprint` | 409953 | 0x1595f8 | yes |
| DTORS | `_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register` | 401671 | 0x156fdf | yes |
| DTORS | `_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable3run` | 402268 | 0x1570f7 | no |

Thus the ingested code reaches these 4 labels only through functions outside the ingested set: 5 direct callees of `callees.txt` and 4 functions that are not in `callees.txt` (this file does not check which functions call them). For these 4 labels the windows are for `imageRegions` only. No ingested instruction uses them.

The 4 other windows are UNUSED windows, NOT evidence of coverage. The coverage evidence is the 66 ingested pairs across 5 labels (75 pairs in total). Accepted by Agent B and by the reviewer, 2026-12-24.

Recheck the coverage of section (3) if lane B's F2 design adds runtime code to the host: new code can add pairs or relaxed sites.

## (3') No residual access needs a real TLS pair

- No dynamic relocation of type `R_X86_64_DTPMOD64` (16), `R_X86_64_DTPOFF64` (17) or `R_X86_64_TPOFF64` (18): the linker made no GOT pair for any module, so no real `tls_index` exists on this ELF.
- No instruction in `.text` names `__tls_get_addr`. The `__tls_get_addr` JUMP_SLOT at 0x1a4de8 is filled at load (BIND_NOW), and no code of this ELF's `.text` calls it.
- Each of the 75 sites is the 12-byte `mov %fs:0, %rax`; the next use is `tpoff(S)(%rax)` (local-exec). A relaxed site reads no 16 bytes of any window, and of no other `tls_index`. The phantom window is only the value of the label in the host; its bytes satisfy `TlsIndexAt` (mapped, no wrap, offset word 0) and `ImageSafe`'s region facts as checked above. The model of `%fs:0` stays the trust row `TlsAccesses` (piece 5's premise of the linked-ELF theorem).

## OPEN

| item | owner | state |
|---|---|---|
| G-b's pair proof (the `tlsPair` / `TlsAccesses` side of the linked host, decision 20 (ii)) | lane B EndTheorem12 with lane A | OPEN |
| The linked address checks in Lean: `verifyX64ElfBytes` accepts each `S@TLSLD` window (PF_R && !PF_W, no relocation, 16 zero bytes) and a theorem gives `Mapped`, `NoWrap`, offset word 0, apartness from `proverData` and from the GOT slots on the linked host | lane A DecoderExt piece 5 | OPEN (this file checks one ELF in Python only; the draft checker is not built) |
| The relaxed-site coverage in Lean: `scanX64Func` / `matchX64Program` accept each relaxed site for exactly its pair, with `S@DTPOFF` at `File.tlsTpoff` | lane A DecoderExt piece 5 | OPEN |
| LoaderTls preservation from a return to the next entry (G-a: `ImageSectionsApart`'s tls_index clause, 03edfcfd90 held) | lane B EndTheorem12 | OPEN |
| The 4 labels without an ingested pair: piece 5 places windows for all 9 `tlsIndexSyms` labels (decision (a)) | lane A DecoderExt piece 5 | DECIDED (a); implementation OPEN |

## Mapping of the 75 relaxed sites

"offset" is the expected `tpoff(S) + addend`; "match" says that the linked instruction has it.

| ingested | linked site | asm line | label | function (first 64 characters) | first use of %rax | offset | match |
|---|---|---|---|---|---|---|---|
| yes | 0x268ec | 27987 | IN_TASK | `_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcript` | `leaq -0x48(%rax), %r14` | -0x48 | yes |
| yes | 0x32fc7 | 41473 | IN_TASK | `_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Wit` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x39e68 | 48685 | IN_TASK | `_RNvMs_CsgcXrHLfkoV6_21keccak_gkr_x86v3clmulNtNtB4_7witness7Witn` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x3d427 | 52925 | IN_TASK | `_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open4open` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x42a7d | 58918 | IN_TASK | `_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover11prove_layer` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x6bb61 | 100452 | IN_TASK | `_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_executi` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x79998 | 117478 | IN_TASK | `_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf13prove_balanc` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x80046 | 124176 | IN_TASK | `_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5pr` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0x84f46 | 128077 | IN_TASK | `_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5pr` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0x8ff2b | 140279 | IN_TASK | `_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr19prove_product` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0xa9c45 | 163401 | IN_TASK | `_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11K` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xadfb0 | 167310 | IN_TASK | `_RNvXs2_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_9Ju` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xb0c90 | 170510 | IN_TASK | `_RNvXs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_10D` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xb2710 | 172284 | IN_TASK | `_RNvXs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_8Se` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xb3ef0 | 173860 | IN_TASK | `_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5Ari` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xb7520 | 179401 | IN_TASK | `_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12exe` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xc62e6 | 194630 | IN_TASK | `_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0xcf15a | 204821 | IN_TASK | `_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xee47f | 245107 | IN_TASK | `_RNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB6_8twid` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xee715 | 245261 | IN_TASK | `_RNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB6_8twid` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0xef185 | 245854 | IN_TASK | `_RNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB6_8twid` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xef520 | 246069 | IN_TASK | `_RNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB6_8twid` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xf257d | 249799 | IN_TASK | `_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xf2c4c | 250336 | IN_TASK | `_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2_8DeepPass12` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0xfb247 | 258496 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open29open_batch_mix` | `leaq -0x48(%rax), %rax` | -0x48 | yes |
| yes | 0xfdcf8 | 260762 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open29open_batch_mix` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x101be2 | 265650 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x116ebd | 286669 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13round_msg_lsb` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x1177da | 287343 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir8fold_lsb` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x1182cd | 288111 | IN_TASK | `_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir16fold_and_msg_lsb` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x11be0d | 292616 | IN_TASK | `_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtNtB4_8twid` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x11cb92 | 293467 | IN_TASK | `_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtNtB4_8twid` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x12cc8c | 311669 | IN_TASK | `_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear12mle_ev` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x12de13 | 313176 | IN_TASK | `_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear13fill_e` | `cmpb $0x0, -0x48(%rax)` | -0x48 | yes |
| yes | 0x501f2 | 71599 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaO` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x548a3 | 75224 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x585b8 | 77925 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaO` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x5b4cd | 80308 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3ja` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x5d4af | 82333 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6P` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x5e70f | 83377 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6P` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x5fc6e | 84834 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuINtNtCsgFX3jaO` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x6373c | 88072 | WORKER_ID | `_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7` | `movq -0x40(%rax), %rdx` | -0x40 | yes |
| yes | 0x6397c | 88251 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm` | `movq -0x40(%rax), %rdx` | -0x40 | yes |
| yes | 0x87464 | 131773 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x8b3af | 134995 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtNtCs7VU` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x9d01d | 152282 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm7` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x9e3ed | 153444 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm7` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0xa256d | 156770 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsAANtNtNtCs7VU6Pm` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0xa6f7d | 160361 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm7` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0xe69c4 | 233761 | WORKER_ID | `_RINvNtNtCs8ZKwes1zzDd_3std3sys9backtrace28___rust_begin_short_b` | `movq %rbx, -0x40(%rax)` | -0x40 | yes |
| yes | 0x11930a | 289552 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm76` | `movq -0x40(%rax), %rsi` | -0x40 | yes |
| yes | 0x1273ed | 305802 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtNtCs7VU` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x12aa2d | 308791 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTNtNtNtNtCs7VU6P` | `movq -0x40(%rax), %r12` | -0x40 | yes |
| yes | 0x12b794 | 309887 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtCs7VU6P` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0x12e41a | 313712 | WORKER_ID | `_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm76` | `movq -0x40(%rax), %rax` | -0x40 | yes |
| yes | 0xf0402 | 247365 | SCRATCH | `_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks` | `leaq -0xa0(%rax), %rbx` | -0xa0 | yes |
| yes | 0xf0a5b | 247880 | SCRATCH | `_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12Gat` | `leaq -0xa0(%rax), %rbx` | -0xa0 | yes |
| yes | 0xf3177 | 250767 | SCRATCH | `_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks` | `leaq -0xa0(%rax), %rcx` | -0xa0 | yes |
| yes | 0xfa071 | 257048 | SCRATCH | `_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB4_8DeepPass` | `leaq -0xa0(%rax), %r14` | -0xa0 | yes |
| yes | 0x1253a2 | 302849 | SCRATCH | `_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks` | `leaq -0xa0(%rax), %r15` | -0xa0 | yes |
| yes | 0x125b29 | 303574 | SCRATCH | `_RNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtB6_7Re` | `leaq -0xa0(%rax), %r14` | -0xa0 | yes |
| yes | 0x126522 | 304410 | SCRATCH | `_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks` | `leaq -0xa0(%rax), %r15` | -0xa0 | yes |
| yes | 0x18a91 | 252 | KEYS | `_RINvMs2_NtNtCs8ZKwes1zzDd_3std6thread5localINtB6_8LocalKeyINtNt` | `leaq -0x28(%rax), %rbx` | -0x28 | yes |
| yes | 0xe7eaf | 235676 | KEYS | `_RNvNtCsbEINLP2WzYj_8parallel8topology10perf_cores` | `leaq -0x28(%rax), %rbx` | -0x28 | yes |
| yes | 0xe67f3 | 233487 | SPAWN_HOOKS | `_RINvNtNtCs8ZKwes1zzDd_3std3sys9backtrace28___rust_begin_short_b` | `leaq -0x78(%rax), %r14` | -0x78 | yes |
| yes | 0xea24b | 238775 | SPAWN_HOOKS | `_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once` | `leaq -0x78(%rax), %rax` | -0x78 | yes |
| no | 0x13604 | 326344 | LOCAL_PANIC_COUNT | `_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_` | `cmpq $0x0, -0x38(%rax)` | -0x38 | yes |
| no | 0x18439 | 416538 | LOCAL_PANIC_COUNT | `_RNvNvNtCs8ZKwes1zzDd_3std9panicking12catch_unwind7cleanup` | `decq -0x38(%rax)` | -0x38 | yes |
| no | 0x135f25 | 325011 | LOCAL_PANIC_COUNT | `_RNvNtCs8ZKwes1zzDd_3std9panicking15panic_with_hook` | `cmpb $0x0, -0x30(%rax)` | -0x30 | yes |
| no | 0x15924d | 409172 | LOCAL_PANIC_COUNT | `_RNvNtCs8ZKwes1zzDd_3std9panicking13resume_unwind` | `cmpb $0x0, -0x30(%rax)` | -0x30 | yes |
| no | 0x18064 | 405351 | CURRENT | `_RNvNtNtCs8ZKwes1zzDd_3std6thread7current12init_current` | `movq $0x1, -0x10(%rax)` | -0x10 | yes |
| no | 0x1586e3 | 406649 | CURRENT | `_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3n` | `cmpq $0x0, -0x10(%rax)` | -0x10 | yes |
| no | 0x1595f8 | 409953 | ID | `_RNvNtNtCs8ZKwes1zzDd_3std2io5stdio7__eprint` | `movq -0x8(%rax), %r15` | -0x8 | yes |
| no | 0x156fdf | 401671 | DTORS | `_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10l` | `cmpq $0x0, -0x68(%rax)` | -0x68 | yes |
| no | 0x1570f7 | 402268 | DTORS | `_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6ena` | `cmpq $0x0, -0x68(%rax)` | -0x68 | yes |
