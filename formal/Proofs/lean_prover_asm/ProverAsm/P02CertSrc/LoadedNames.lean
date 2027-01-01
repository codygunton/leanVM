module

public import ProverAsm.Runtime.X64.LoadedLayout
import ProverAsm.Heavy

/-!
# Where each name of the prover comes from, and the file's binding of its thread-locals

The further sections are in two parts, `X = P ++ lib` (`LoadedCode.lean`). A check of the file must not take an address
from `lib`: a wrong thread-local offset that `lib` defines would agree with the wrong operand. **So each check of the
file looks an address up in the specification and in `P` alone**: `layoutAddr spec lay P`. `own_host`: that is the
host's address too.

- `tlsAt f l a`, `TlsBinding`: the label `x@DTPOFF` at `a` is the file's own binding of `x`: one symbol of that name in
  `.symtab`, a defined thread-local, inside the one `PT_TLS` segment, and `a` its offset from the thread pointer.
- `bindsAt f l a`, `NameBinding`: the same for each other name, by its kind: `x@GOTPCREL` is the slot that the loader
  fills with the import `x`, `x@PLT` the stub that jumps through that slot, `x@TLSLD` one of nine names at the address `0`
  (`relaxedTls`), where no other name of these kinds may be, and a plain name the one symbol of `.symtab`. An assembler's local name (`.L`) is in no table of the file:
  the operands fix its address, and the image's lists its bytes.
- `namesOk`: each label of the prover's part has its binding, a slot of `lay.gotAddrs` too; each thread-local label is
  once in the prover's part and has that binding; each label in an operand of the prover's code is in the prover's part;
  `lib` has no label of the prover's part, none that `.symtab` defines, and none with an `@` (offsets, slots, stubs,
  `tls_index`es).
- `names_of_check`: what that gives on the host.

**Nothing compares the model library `lib` with the installed library.**

A label of `lib` need not be an import: a model library has names of its own, which nothing of the prover can name.

`instrLabels` lists the operands of each form of `Operation`. For a vector instruction it takes the memory operands that
the checker's own `avxMapMem` finds; the checker accepts any other only if it is equal to the decoded instruction.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Kraken.X64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The labels in an operand -/

def exprLabels : ConstExpr → List Label
  | .label l => [l]
  | .int64 _ | .after_current_instruction => []
  | .add a b | .sub a b => exprLabels a ++ exprLabels b

/-- By pattern, so that Lean refuses this definition if `AddrExpr` gets a field. -/
def addrLabels : AddrExpr → List Label
  | ⟨_, _, d, _⟩ => exprLabels d

def rmLabels {w : Width} : RegOrMem w → List Label
  | .reg _ => []
  | .mem a => addrLabels a

def opdLabels {w : Width} : Operand w → List Label
  | .regOrMem a => rmLabels a
  | .imm e => exprLabels e

def cntLabels : ShiftCountExpr → List Label
  | .cl => []
  | .imm8 e => exprLabels e

def relLabels : RelRegOrMem → List Label
  | .rel e => exprLabels e
  | .reg _ => []
  | .mem a => addrLabels a

/-- The labels in the operands, for each form. -/
def operationLabels {w : Width} : Operation w → List Label
  | .mov d s | .movbe d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s
  | .bt d s | .bts d s | .btr d s | .btc d s => rmLabels d ++ opdLabels s
  | .movsx d s | .movzx d s => rmLabels d ++ rmLabels s
  | .push s => opdLabels s
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d | .div d | .idiv d => rmLabels d
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .mulx _ _ s | .tzcnt _ s | .lzcnt _ s | .bsf _ s | .bsr _ s | .popcnt _ s
  | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .bzhi _ s _ | .andn _ _ s | .pdep _ _ s | .pext _ _ s
  | .blsr _ s => rmLabels s
  | .lea _ a | .lock _ a | .prefetch _ a => addrLabels a
  | .imul d s t => (match d with
      | some d => rmLabels d
      | none => []) ++ rmLabels s ++ opdLabels t
  | .shl d c | .shr d c | .sar d c | .shld d _ c | .shrd d _ c | .rol d c | .ror d c | .rcl d c | .rcr d c =>
    rmLabels d ++ cntLabels c
  | .xchg d _ | .xadd d _ | .cmpxchg d _ => rmLabels d
  | .rorx _ s e => rmLabels s ++ exprLabels e
  | .jcc _ l | .jrcxz l | .loop _ l => [l]
  | .jmp t | .call t => relLabels t
  | .cbw | .movs _ | .stos _ | .bswap _ | .cld | .std | .ret | .nop | .ud2 | .pause | .endbr64 | .fence _ => []

/-- **The labels in the operands of an instruction.** -/
def instrLabels : Instr → List Label
  | .regular _ _ o => operationLabels o
  | .avx _ _ o => ((avxMapMem (m := StateM (List AddrExpr)) (fun a ↦ do modify (a :: ·); pure a) o).run []).2.flatMap addrLabels

/-- The labels that the sections define. -/
def secLabels (secs : List (FlatSec Instr ConstExpr)) : List Label := secs.flatMap fun s ↦ progLabels s.prog

/-! ## The thread-locals of the file -/

/-- `x@DTPOFF`: the offset of a thread-local from the thread pointer. -/
def isTls (l : Label) : Bool := l.endsWith "@DTPOFF"

/-- **The size of the thread's block of an executable**: `p_memsz` of its one `PT_TLS` segment, rounded up to `p_align`
(`Elf64_Phdr`, offset 48). That is where the thread pointer is; the rule is for an executable alone, with a segment
address that has the alignment. -/
def tlsBlock (f : File) : Option Nat :=
  match (List.range f.phdrs.length).filter fun i ↦ f.phdrs[i]?.any (·.pType == 7) with
  | [i] => do
    let p ← f.phdrs[i]?
    let al := (← readU64LE f.bytes (f.ehdr.ePhoff + f.ehdr.ePhentsize * i + 48)).toNat
    let k := if al ≤ 1 then p.pMemsz else (p.pMemsz + al - 1) / al * al
    let exe := f.ehdr.eType == ET_EXEC || f.ehdr.eType == ET_DYN && f.dynEntries.any (·.any fun e ↦
      e.1 == DT_FLAGS_1 && e.2 &&& DF_1_PIE != 0)
    if (exe && (Nat.ble al 1 || al &&& (al - 1) == 0 && p.pVaddr % al == 0) && Nat.ble p.pFilesz p.pMemsz &&
        Nat.blt k (2 ^ 31)) = true then some k else none
  | _ => none

/-- **The label `l` at `a` is the file's binding of a thread-local.** The block is `k` bytes and ends at the thread
pointer, so `a + k`, modulo `2 ^ 64`, is the offset in the block, the symbol's value. -/
def TlsBinding (f : File) (l : Label) (a : Nat) : Prop :=
  ∃ s p k, l = s.name ++ "@DTPOFF" ∧ f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == l) = [s] ∧
    s.info &&& 0xF = 6 ∧ s.shndx ≠ SHN_UNDEF ∧ s.shndx < 0xFF00 ∧
    f.phdrs.filter (·.pType == 7) = [p] ∧ s.value + s.size ≤ p.pMemsz ∧
    tlsBlock f = some k ∧ (a + k) % 2 ^ 64 = s.value

/-- The check of `TlsBinding`. -/
def tlsAt (f : File) (l : Label) (a : Nat) : Bool :=
  match f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == l), f.phdrs.filter (·.pType == 7), tlsBlock f with
  | [s], [p], some k => decide (s.info &&& 0xF = 6 ∧ s.shndx ≠ SHN_UNDEF ∧ s.shndx < 0xFF00 ∧
      s.value + s.size ≤ p.pMemsz ∧ (a + k) % 2 ^ 64 = s.value)
  | _, _, _ => false

/-- The symbol of the thread-local cell `c` has the cell's bytes. -/
def cellOk (f : File) (c : Label × Nat) : Bool :=
  match f.symtab.filter fun t ↦ t.name ++ "@DTPOFF" == c.1 with
  | [s] => Nat.ble c.2 s.size
  | _ => false

/-! ## The other names of the file -/

/-- **The loader fills the 8 bytes at `v` with the address of the import `x`**, before the program starts, for the label
`l`, which is `x` and the suffix `sfx`. No other `GLOB_DAT` or `JUMP_SLOT` relocation is for `x`, and no other relocation
touches the slot. -/
def ImportSlot (f : File) (sfx : String) (l : Label) (v : Nat) : Prop :=
  ∃ r s, f.relas.filter (fun r ↦ (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      f.dynsym[r.symIdx.toNat]?.any fun s ↦ s.name ++ sfx == l) = [r] ∧
    f.dynsym[r.symIdx.toNat]? = some s ∧ l = s.name ++ sfx ∧ s.shndx = SHN_UNDEF ∧ r.offset = v ∧ r.addend = 0 ∧
    f.relas.filter (f.relaTouches v 8) = [r] ∧ f.inRelro v 8 = true ∧ f.bindsNow = true ∧
    f.runsWithoutLoader = false ∧ loaderWrites f v 8 = false

/-- The slot of `ImportSlot`, if there is one. -/
def importSlot (f : File) (sfx : String) (l : Label) : Option Nat :=
  match f.relas.filter fun r ↦ (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      f.dynsym[r.symIdx.toNat]?.any fun s ↦ s.name ++ sfx == l with
  | [r] => match f.dynsym[r.symIdx.toNat]? with
    | some s => if s.name ++ sfx = l ∧ s.shndx = SHN_UNDEF ∧ r.addend = 0 ∧
        f.relas.filter (f.relaTouches r.offset 8) = [r] ∧ f.inRelro r.offset 8 = true ∧ f.bindsNow = true ∧
        f.runsWithoutLoader = false ∧ loaderWrites f r.offset 8 = false then some r.offset else none
    | none => none
  | _ => none

/-- The 6 bytes at `a` are code: `jmp *disp32(%rip)` through the slot `v`. -/
def jumpsVia (f : File) (a v : Nat) : Bool :=
  f.isExecNonWritable a 6 && (fileBytes f a 6).any fun b ↦ b.take 2 == [0xFF, 0x25] &&
    BitVec.ofNat 64 (a + 6) + (BitVec.ofNat 32 (leNat (b.drop 2))).signExtend 64 == BitVec.ofNat 64 v

/-- The 16 bytes at `a` can be a `tls_index` of the offset 0. -/
def indexAt (f : File) (a : Nat) : Bool := (fileBytes f a 16).any fun b ↦ b.drop 8 == List.replicate 8 0

/-- **The nine names whose object the file does not have.** The compiler's code reads a `tls_index` at `x@TLSLD`; the linker rewrote each such access
and made no `tls_index`. The layout puts the nine labels at the address `0`, on the ELF header. **So no fact on them is a fact on a thread-local of
the file**: `indexAt` says only that the header's bytes 8 to 15 are `0`, as the offset in a `tls_index` would be. That the rewritten code and the
compiler's agree is an assumption of its own (`tlsLea`, `tlsCall` in `LoadedCode.lean`). -/
def relaxedTls : List Label :=
  ["_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@TLSLD",
    "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@TLSLD",
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@TLSLD"]

/-- `.symtab` has one definition of the name `l`, in a section, not a thread-local, and it is at `a`. -/
def symAtAddr (f : File) (l : Label) (a : Nat) : Bool :=
  match f.symtab.filter fun s ↦ s.name == l && s.shndx != SHN_UNDEF with
  | [s] => decide (s.shndx < 0xFF00 ∧ s.info &&& 0xF ≠ 6 ∧ s.value = a)
  | _ => false

/-- **What the file says of the label `l` at `a`**, by the kind of its name. -/
def NameBinding (f : File) (l : Label) (a : Nat) : Prop :=
  if isTls l then TlsBinding f l a
  else if l.endsWith "@TLSLD" then l ∈ relaxedTls ∧ a = 0 ∧ indexAt f 0 = true
  else a ≠ 0 ∧
    if l.endsWith "@GOTPCREL" then ImportSlot f "@GOTPCREL" l a
    else if l.endsWith "@PLT" then ∃ v, ImportSlot f "@PLT" l v ∧ jumpsVia f a v = true
    else l.startsWith ".L" = true ∨ symAtAddr f l a = true

/-- The check of `NameBinding`. -/
def bindsAt (f : File) (l : Label) (a : Nat) : Bool :=
  if isTls l then tlsAt f l a
  else if l.endsWith "@TLSLD" then relaxedTls.contains l && Nat.beq a 0 && indexAt f 0
  else !Nat.beq a 0 &&
    if l.endsWith "@GOTPCREL" then importSlot f "@GOTPCREL" l == some a
    else if l.endsWith "@PLT" then (importSlot f "@PLT" l).any (jumpsVia f a)
    else l.startsWith ".L" || symAtAddr f l a

/-! ## The check -/

/-- **The thread-local labels**: `own` are the labels of the prover's part, at the addresses `adr`, `other` those of the
library. -/
def tlsOk (f : File) (adr : Label → Option Nat) (own other : List Label) : Bool :=
  other.all (fun l ↦ !isTls l) && decide (own.filter isTls).Nodup &&
    (own.filter isTls).all fun l ↦ (adr l).any (tlsAt f l)

/-- `.symtab` defines the name. -/
def definedIn (f : File) (l : Label) : Bool := f.symtab.any fun s ↦ s.name == l && s.shndx != SHN_UNDEF

/-- **The origin of the names**: `secs` is the prover's part, with the addresses `adr`: the specification's functions and
tables, the layout's GOT slots, and `P`. -/
def namesOk (f : File) (adr : Label → Option Nat) (secs lib : List (FlatSec Instr ConstExpr)) : Bool :=
  (secLabels secs).all (fun l ↦ (adr l).any (bindsAt f l)) && proveImageAll.locals.all (cellOk f) &&
  tlsOk f adr (secLabels secs) (secLabels lib) &&
    (secs.all fun s ↦ s.prog.all fun
      | .instr i => (instrLabels i).all fun l ↦ (adr l).isSome
      | _ => true) &&
    (secLabels lib).all fun l ↦ (adr l).isNone && !l.contains '@' && !definedIn f l

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {P lib : List (FlatSec Instr ConstExpr)}

/-- The layout's address of a label is that of a place in its sections. -/
theorem layoutAddr_at {X : List (FlatSec Instr ConstExpr)} {l : Label} {a : Nat}
    (h : layoutAddr spec lay X l = some a) : LabelAt spec lay X l a ∧ a < 2 ^ 64 := by
  unfold layoutAddr addrTab at h
  dsimp only at h
  split at h
  · next b hb =>
    split at h
    · next hlt =>
      obtain rfl := Option.some.inj h
      exact ⟨addrIn_at dataSecs_sub hb, hlt⟩
    · cases h
  · split at h
    · next b hb =>
      split at h
      · next hlt =>
        obtain rfl := Option.some.inj h
        exact ⟨codeTab_at hb, hlt⟩
      · cases h
    · cases h

/-- **An address in the prover's part is the host's**, whatever `lib` is. -/
theorem own_host (hX : lay.structuralOkExt spec (P ++ lib) = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX Lb Rf tp
    ∀ l a, layoutAddr spec lay P l = some a → (addrOf l).toNat = a := by
  intro l a h
  obtain ⟨⟨s, hs, hj⟩, hlt⟩ := layoutAddr_at h
  refine labelAt_addr hX ⟨s, ?_, hj⟩ hlt
  unfold X64ElfLayout.rawSectionsExt at hs ⊢
  rw [← List.append_assoc]
  exact List.mem_append_left _ hs

theorem tlsBinding_of_at {f : File} {l : Label} {a : Nat} (h : tlsAt f l a = true) : TlsBinding f l a := by
  unfold tlsAt at h
  split at h
  · next s p k hs hp hk =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
    have hm : s ∈ f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == l) := by
      rw [hs]
      exact List.mem_singleton_self s
    exact ⟨s, p, k, (beq_iff_eq.mp (List.mem_filter.mp hm).2).symm, hs, h1, h2, h3, hp, h4, hk, h5⟩
  · cases h

theorem importSlot_spec {f : File} {sfx : String} {l : Label} {v : Nat} (h : importSlot f sfx l = some v) :
    ImportSlot f sfx l v := by
  unfold importSlot at h
  split at h
  · next r hr =>
    split at h
    · next s hs =>
      split at h
      · next hc =>
        obtain rfl := Option.some.inj h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
        exact ⟨r, s, hr, hs, h1.symm, h2, rfl, h3, h4, h5, h6, h7, h8⟩
      · cases h
    · cases h
  · cases h

theorem nameBinding_of_at {f : File} {l : Label} {a : Nat} (h : bindsAt f l a = true) : NameBinding f l a := by
  unfold bindsAt at h
  unfold NameBinding
  split at h
  · next c =>
    rw [ite_eq_left c]
    exact tlsBinding_of_at h
  next c =>
  rw [ite_eq_right c]
  split at h
  · next c =>
    rw [ite_eq_left c]
    simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.beq_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  next c =>
  rw [ite_eq_right c]
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun e ↦ absurd h0 (by rw [e]; decide), ?_⟩
  split at h
  · next c =>
    rw [ite_eq_left c]
    exact importSlot_spec (beq_iff_eq.mp h)
  next c =>
  rw [ite_eq_right c]
  split at h
  · next c =>
    rw [ite_eq_left c]
    cases hv : importSlot f "@PLT" l with
    | none =>
      rw [hv] at h
      cases h
    | some v =>
      rw [hv] at h
      exact ⟨v, importSlot_spec hv, h⟩
  next c =>
  rw [ite_eq_right c]
  exact Bool.or_eq_true_iff.mp h

/-- **Each thread-local label of the layout has the file's own binding.** It is once in the prover's part, not in
`lib`, and the host has it at the offset of the one symbol of its name. -/
theorem tls_of_check (hX : lay.structuralOkExt spec (P ++ lib) = true) {f : File}
    (h : tlsOk f (layoutAddr spec lay P) (secLabels (lay.rawSectionsExt spec P)) (secLabels lib) = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX Lb Rf tp
    ∀ l ∈ secLabels (lay.rawSectionsExt spec (P ++ lib)), isTls l = true →
      l ∉ secLabels lib ∧ (secLabels (lay.rawSectionsExt spec P)).count l = 1 ∧
        ∃ a, TlsBinding f l a ∧ (addrOf l).toNat = a := by
  intro l hl ht
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hn : l ∉ secLabels lib := fun hm ↦ by
    have := List.all_eq_true.mp h1 l hm
    rw [ht] at this
    cases this
  have hm : l ∈ secLabels (lay.rawSectionsExt spec P) := by
    unfold X64ElfLayout.rawSectionsExt at hl ⊢
    unfold secLabels at hl hn ⊢
    rw [← List.append_assoc, List.flatMap_append] at hl
    exact (List.mem_append.mp hl).resolve_right hn
  refine ⟨hn, ?_, ?_⟩
  · rw [← List.count_filter ht]
    exact (of_decide_eq_true h2).count_of_mem (List.mem_filter.mpr ⟨hm, ht⟩)
  · have hb := List.all_eq_true.mp h3 l (List.mem_filter.mpr ⟨hm, ht⟩)
    cases ha : layoutAddr spec lay P l with
    | none =>
      rw [ha] at hb
      cases hb
    | some a =>
      rw [ha] at hb
      exact ⟨a, tlsBinding_of_at hb, own_host hX l a ha⟩

/-- **The origin of each name.**

- each label of the prover's part (functions, tables, the layout's GOT slots, `P`) has its binding in the file
  (`NameBinding`);
- the one symbol of each thread-local cell of the image has the cell's bytes;
- a thread-local label has the file's own binding (`tls_of_check`);
- a label in an operand of the prover's code is in the prover's part and not in `lib`, and its address there, with which
  the code is compared, is the host's;
- a label of `lib` is not in the prover's part, and `.symtab` does not define it. -/
theorem names_of_check (hX : lay.structuralOkExt spec (P ++ lib) = true) {f : File}
    (h : namesOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) lib = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX Lb Rf tp
    (∀ l ∈ secLabels (lay.rawSectionsExt spec P), ∃ a, NameBinding f l a ∧ (addrOf l).toNat = a) ∧
    (∀ c ∈ proveImageAll.locals, ∃ s, f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == c.1) = [s] ∧ c.2 ≤ s.size) ∧
    (∀ l ∈ secLabels (lay.rawSectionsExt spec (P ++ lib)), isTls l = true →
      l ∉ secLabels lib ∧ (secLabels (lay.rawSectionsExt spec P)).count l = 1 ∧
        ∃ a, TlsBinding f l a ∧ (addrOf l).toNat = a) ∧
    (∀ s ∈ lay.rawSectionsExt spec P, ∀ i, .instr i ∈ s.prog → ∀ l ∈ instrLabels i,
      l ∉ secLabels lib ∧ ∃ a, layoutAddr spec lay P l = some a ∧ LabelAt spec lay P l a ∧ (addrOf l).toNat = a) ∧
    ∀ l ∈ secLabels lib, layoutAddr spec lay P l = none ∧ definedIn f l = false := by
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h
  have hl : ∀ l ∈ secLabels lib, layoutAddr spec lay P l = none ∧ definedIn f l = false := fun l hl ↦ by
    have := List.all_eq_true.mp h3 l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1, this.2⟩
  refine ⟨fun l hl ↦ ?_, fun c hc ↦ ?_, tls_of_check hX h1, fun s hs i hi l hm ↦ ?_, hl⟩
  · have hb := List.all_eq_true.mp h4 l hl
    cases ha : layoutAddr spec lay P l with
    | none =>
      rw [ha] at hb
      cases hb
    | some a =>
      rw [ha] at hb
      exact ⟨a, nameBinding_of_at hb, own_host hX l a ha⟩
  · have hc := List.all_eq_true.mp h5 c hc
    unfold cellOk at hc
    split at hc
    · next s hs => exact ⟨s, hs, Nat.le_of_ble_eq_true hc⟩
    · cases hc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 s hs) _ hi) l hm)
  refine ⟨fun hb ↦ ?_, a, ha, (layoutAddr_at ha).1, own_host hX l a ha⟩
  rw [(hl l hb).1] at ha
  cases ha

end

#guard_axioms own_host
#guard_axioms nameBinding_of_at
#guard_axioms tls_of_check
#guard_axioms names_of_check

end ProverAsm.Runtime.X64
