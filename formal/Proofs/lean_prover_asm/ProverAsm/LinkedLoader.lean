module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# The loader row's slot requirement (untrusted)

`loaderBounds_slot`: `LoaderBounds` requires the loader slot of EVERY loader-bound symbol, `abort`
included, so an image without one fails it rather than passing vacuously. The negative case: an image
without `abort`'s slot (here the empty file, which `x64LoaderSlot` cannot parse) does not meet
`LoaderBounds`. `flatSecsOk_sorted`: accepted sections are pairwise apart. `placed_of_mem_X`: each section of `X` is placed on the extension host, from its
address. `pltJmp_of_instance`: on the host of a `LinkedRuntimeInstance`, the stub `pltStubSec` that it
places at `x64PltStub` (Kraken's `jmpq *_Unwind_Resume@GOTPCREL(%rip)`) jumps through the slot: from the
stub's label, with the slot holding `_Unwind_Resume`'s address, the machine reaches it in the same state
(`PltJmp "_Unwind_Resume"`, derived, not assumed). Its proof follows the witness's
`LibcWitness.tlsGetAddr_plt`.
-/

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustcX64.BinaryBridge
open Kraken.X64 (Operation)

private theorem isInfixAt_getElem {α : Type _} {f p : List α} {k j : Nat}
    (hinf : f.IsInfixAt p k) (hj : j < f.length) :
    ∃ (hkj : k + j < p.length), p[k + j] = f[j] := by
  obtain ⟨t, ht⟩ := hinf
  have hlen : (p.drop k).length = f.length + t.length := by rw [← ht, List.length_append]
  rw [List.length_drop] at hlen
  have hkj : k + j < p.length := by omega
  refine ⟨hkj, ?_⟩
  have h1 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = p[k + j] := List.getElem_drop
  rw [← h1]
  have h2 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = (f ++ t)[j]'(by rw [List.length_append]; omega) := by
    grind
  rw [h2, List.getElem_append_left hj]


public section

/-- `LoaderBounds` gives every loader-bound symbol's slot. -/
theorem loaderBounds_slot {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Nat}
    (h : LoaderBounds elfBytes bias loaded) {l : Label} (hl : l ∈ proverLoaderSyms) :
    (x64LoaderSlot elfBytes l).isSome := by
  obtain ⟨-, s, hs, -⟩ := h.2 l hl
  simp [hs]

/-- `SCRATCH`'s `…@TLSLD` operand is one of the thread-locals the code reaches. -/
theorem scratchTlsIndexLabel_mem : ProverAsm.Runtime.scratchTlsIndexLabel ∈ tlsIndexSyms := by
  decide

/-- `SCRATCH`'s `@DTPOFF` operand is the one `LinkedTlsLayout` binds for its `…@TLSLD` operand. -/
theorem scratchDtpoffLabel_eq : dtpoffLabelOf ProverAsm.Runtime.scratchTlsIndexLabel = ProverAsm.Runtime.scratchDtpoffLabel := by
  decide

/-- `SCRATCH`'s `…@TLSLD` operand names `SCRATCH`. -/
theorem tlsSymOf_scratch : tlsSymOf ProverAsm.Runtime.scratchTlsIndexLabel = ProverAsm.Runtime.scratchLabel := by
  decide

/-- **`SCRATCH`'s `@DTPOFF` label on the linked host**, from the ELF's thread-local layout: the host's labels
RESOLVE it (`label?`, not `label!`'s default) to `SCRATCH`'s thread-pointer offset in the ELF's TLS segment,
modulo `2^64`. The assembly-level end statements need no resolution premise (`label!` is total, and they take the
workers' scratches at whatever value the code adds, `hostScratchOff`); on the linked host this is the fact that
the value is the ELF's own. -/
theorem scratch_label_of_layout [Kraken.Labels] {elfBytes : ByteArray} (h : LinkedTlsLayout elfBytes) :
    ∃ va memsz al v, x64TlsSegment elfBytes = some (va, memsz, al) ∧
      x64TlsSymValue elfBytes ProverAsm.Runtime.scratchLabel = some v ∧
      Kraken.Labels.label? ProverAsm.Runtime.scratchDtpoffLabel = some (Int64.ofInt (x64TlsTpoff v memsz al)) := by
  obtain ⟨va, memsz, al, hseg, -, hall⟩ := h
  obtain ⟨v, hv, hl⟩ := hall _ scratchTlsIndexLabel_mem
  rw [scratchDtpoffLabel_eq] at hl
  rw [tlsSymOf_scratch] at hv
  exact ⟨va, memsz, al, v, hseg, hv, hl⟩

/-- **The linked host resolves `SCRATCH`'s `@DTPOFF` label.** -/
theorem scratch_resolved_of_layout [Kraken.Labels] {elfBytes : ByteArray} (h : LinkedTlsLayout elfBytes) :
    (Kraken.Labels.label? ProverAsm.Runtime.scratchDtpoffLabel).isSome := by
  obtain ⟨-, -, -, -, -, -, hl⟩ := scratch_label_of_layout h
  simp [hl]

/-- **Accepted sections are pairwise apart**: `flatSecsOk` checks each sorted section against the next; by
transitivity every earlier section ends before every later one starts. On the linked host this gives the
apartness of any two checked sections (GOT slots, statics, relocated tables, code) and of the further
sections `X`, with no runtime premise. -/
theorem flatSecsOk_sorted {I C : Type} (l : Sizes) :
    ∀ (secs : List (FlatSec I C)) (k : Nat), flatSecsOk l secs k = true →
      ∀ (i j : Nat) (hij : i < j) (hj : j < secs.length),
        secs[i].vaddr + secs[i].byteLen ≤ secs[j].vaddr
  | [], _, _, _, _, _, hj => by simp at hj
  | [_], _, _, i, j, hij, hj => by simp at hj; omega
  | s₁ :: s₂ :: rest, k, h, i, j, hij, hj => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h12⟩, hrest⟩ := h
    have ih := flatSecsOk_sorted l (s₂ :: rest) _ hrest
    match i, j with
    | 0, 1 => simpa using h12
    | 0, j + 2 =>
      have := ih 0 (j + 1) (by omega) (by simpa using hj)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
      omega
    | i + 1, j + 1 =>
      simpa using ih i j (by omega) (by simpa using hj)

/-- **A section of the extension host is placed**: its directives from some `k`, each label the first
of its name, `k` at the section's address. -/
theorem placed_of_mem_rawExt {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hst : lay.structuralOkExt spec X = true) {sec : FlatSec Instr ConstExpr}
    (hs : sec ∈ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hst
    ∃ k, Placed sec.prog k ∧ Host.addrOf k = Int64.ofNat sec.vaddr := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hst'
  have hnodup : (progLabels (lay.flatProgExt spec X)).Nodup :=
    nodup_of_labelKeys (allDistinct_sound hst'.2)
  letI host : Host := mkX64HostExt spec lay X hst
  have hmem : sec ∈ lay.sortedSectionsExt spec X := by
    rw [X64ElfLayout.sortedSectionsExt, mem_sortByVaddr]
    exact hs
  obtain ⟨m, hm, hsec⟩ := List.mem_iff_getElem.mp hmem
  have hinf : sec.prog.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSectionsExt spec X) m hm
    rw [hsec] at h
    exact h
  refine ⟨_, ⟨hinf, fun j hj => ?_⟩, ?_⟩
  · cases hd : sec.prog[j] with
    | label l =>
      obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hget.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  · have h := flatSecsOk_addrOf (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl
      hst'.1.2 hm
    rw [← Sizes.toLayout_apply] at h
    refine h.trans ?_
    rw [hsec]
    rfl

/-- **A section of `X` is placed** on the extension host. -/
theorem placed_of_mem_X {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hst : lay.structuralOkExt spec X = true) {sec : FlatSec Instr ConstExpr} (hs : sec ∈ X) :
    letI : Host := mkX64HostExt spec lay X hst
    ∃ k, Placed sec.prog k ∧ Host.addrOf k = Int64.ofNat sec.vaddr :=
  placed_of_mem_rawExt hst (List.mem_append_right _ hs)

/-- **A `@DTPOFF` window resolves on the extension host**: the label of each window of
`lay.dtpoffAddrs` is RESOLVED (`label?`) at the window's address. -/
theorem dtpoff_label_ext {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hst : lay.structuralOkExt spec X = true) {l : Label} {va : Nat} (h : (l, va) ∈ lay.dtpoffAddrs) :
    letI : Host := mkX64HostExt spec lay X hst
    Kraken.Labels.label? l = some (Int64.ofNat va) := by
  letI : Host := mkX64HostExt spec lay X hst
  obtain ⟨k, hp, ha⟩ :=
    placed_of_mem_rawExt hst (List.mem_append_left X (mem_rawSections_dtpoff spec lay h))
  have h0 : Host.prog.findIdx? (· = .label l) = some k := by
    simpa [x64DtpoffFlatSec] using hp.2 0 (by simp [x64DtpoffFlatSec])
  have hk : Host.prog.findIdx? (·.isLabel l) = some k := by
    rw [← h0]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  rw [Kraken.label?_eq_some_addrOf hk, ha]
  rfl

/-- **The linked ELF's thread-local layout from acceptance** (`LinkedElfTheorems`' `LinkedTlsLayout`
conjunct), on the extension host: lane A's `verifyX64Elf_tls` gives the segment, its residue and each
thread-local's value and window; `dtpoff_label_ext` resolves the window's label; the window's address is
the thread-pointer offset modulo `2 ^ 64` (`int64_ofNat_emod_toNat`). -/
theorem linkedTlsLayout_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    LinkedTlsLayout elfBytes := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨va, memsz, al, hseg, hres, hall⟩ :=
    verifyX64Elf_tls hok (by simp [proverX64ElfSpec, tlsIndexSyms])
  refine ⟨va, memsz, al, hseg, hres, fun ld hld => ?_⟩
  obtain ⟨v, hv, -, hw⟩ := hall (tlsSymOf ld) (List.mem_map_of_mem hld)
  refine ⟨v, hv, ?_⟩
  rw [dtpoffLabelOf, dtpoff_label_ext hX hw, int64_ofNat_emod_toNat]

/-- **Every table alignment is positive and divides a page**: `tableAlign` takes the values `32`, `16` and `1`,
so a page-aligned load bias keeps every table aligned. -/
theorem tableAlign_pos_dvd (l : Label) : 0 < ProverAsm.Statement.tableAlign l ∧
    ProverAsm.Statement.tableAlign l ∣ 4096 := by
  unfold ProverAsm.Statement.tableAlign
  split
  · decide
  · split
    · decide
    · decide

/-- **The accepted prover layout aligns every read-only table** at the alignment the statement gives it
(`tableAlign`, through `proverX64ElfSpec.rodataAlign`), a consequence of the checker (`verifyX64Elf_rodata`):
the table's address in `lay` is a multiple of it, and the host `mkX64Host` builds puts the table's label there
(`verifyX64Elf_layout`). On the extension host the label is at the same address (owed with lane A's
`mem_rawSections_rodata`, private today). -/
theorem rodata_align_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()) :
    ∀ j (hj : j < proverX64ElfSpec.rodataSecs.length),
      lay.rodataAddrs.getD j 0 % ProverAsm.Statement.tableAlign proverX64ElfSpec.rodataSecs[j].1 = 0 ∧
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)))
        proverX64ElfSpec.rodataSecs[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0) := by
  obtain ⟨_, _, hall⟩ := verifyX64Elf_rodata hok
  intro j hj
  -- `proverX64ElfSpec.rodataAlign` is `tableAlign` by its definition.
  exact ⟨(hall j hj).2.2.1, (verifyX64Elf_layout proverX64ElfSpec elfBytes lay hok).2.1 j hj⟩

/-- **The placed stub jumps through `_Unwind_Resume`'s slot** (`PltJmp`), on the host of a
`LinkedRuntimeInstance`: from the stub's label `_Unwind_Resume@PLT`, one zero-size step past the label,
then `jmpq *_Unwind_Resume@GOTPCREL(%rip)`, whose effective address is the slot (`gotAddr`) and whose
target is the word read there. -/
theorem pltJmp_of_instance {elfBytes : ByteArray} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt proverX64ElfSpec X = true}
    {bias : Nat} {loaded : Label → Nat} (h : LinkedRuntimeInstance elfBytes lay X hX bias loaded) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ProverAsm.Runtime.PltJmp "_Unwind_Resume" := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨-, -, -, -, -, -, -, -, ⟨p, -, -, -, hmem, -, -⟩, -⟩ := h
  obtain ⟨k, hp, -⟩ := placed_of_mem_X hX hmem
  intro m hw
  have hl : Kraken.label! ("_Unwind_Resume" ++ "@PLT") = Host.addrOf k :=
    label_eq_addrOf (by simpa [pltStubSec, x64CodeFlatSec, labelFirst] using hp.2 0 (by
      simp [pltStubSec, x64CodeFlatSec]))
  have hk : [Directive.label ("_Unwind_Resume" ++ "@PLT"), .instr (pltStubInstr "_Unwind_Resume")].IsInfixAt
      Host.prog k := by
    simpa [pltStubSec, x64CodeFlatSec] using hp.1
  rw [hl]
  refine (Host.eventually_of_interp (p := [.instr (pltStubInstr "_Unwind_Resume")]) hk
    (post := fun st ↦ st = ⟨m, Host.addrOf (k + 1)⟩) ?_).bind fun st e ↦ ?_
  · simp [Directive.interp, Kraken.Effects.All]
  · subst e
    refine Host.eventually_of_interp (p := []) hk.cons.2 ?_
    have hld : Mem.loadInt m.dmem (gotAddr "_Unwind_Resume") 8 =
        some ((Kraken.label! "_Unwind_Resume").toBitVec.toNat : Int) := by
      rw [loadInt_of_get? m.dmem _ 8 (fun i ↦ (m.dmem.get? (gotAddr "_Unwind_Resume" +
        BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast, ← wordOf_eq_ofBytes, hw.2]
      have := hw.1 i hi
      revert this
      cases m.dmem.get? (gotAddr "_Unwind_Resume" + BitVec.ofNat 64 i) <;> simp
    have ha : ∀ u : Int64, BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        (u.toInt + 0 + (Kraken.label! "_Unwind_Resume@GOTPCREL" - u).toInt)) =
        gotAddr "_Unwind_Resume" := fun u ↦ by
      rw [gotAddr, gotLabel, show "_Unwind_Resume" ++ "@GOTPCREL" = "_Unwind_Resume@GOTPCREL" from rfl]
      generalize Kraken.label! "_Unwind_Resume@GOTPCREL" = L
      simp only [Int.add_zero, Int64.toInt, Int64.toBitVec_sub, Width.bits]
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.add_comm,
        BitVec.sub_add_cancel]
      rfl
    simp only [pltStubInstr, gotLabel, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
      AddrExpr.interp, MachineData.load, ConstExpr.interp!]
    rw [ha, show Width.W64.bytes = 8 from rfl, hld]
    unfold Kraken.require_access
    dsimp only
    split <;> simp [Kraken.Effects.All, BitVec.ofInt_natCast]

end

#guard (x64LoaderSlot ByteArray.empty "abort").isNone

/-- An image without `abort`'s loader slot fails `LoaderBounds`. -/
example : ¬ LoaderBounds ByteArray.empty 0 (fun _ ↦ 0) := fun h ↦ by
  have hs := loaderBounds_slot h (l := "abort") (by simp [proverLoaderSyms, proverImportedStops])
  have h0 : x64LoaderSlot ByteArray.empty "abort" = none := by decide
  simp [h0] at hs

end ProverAsm.Statement.X64
