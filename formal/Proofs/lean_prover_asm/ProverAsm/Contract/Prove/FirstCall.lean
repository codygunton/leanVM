module

public import ProverAsm.Contract.Prove.HoldStarted
import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Heavy

/-!
# The state of the first call of `leanvm_prover_prove`

The run from Prove's entry has many premises on the entry's state: `EntryHyp`, the ready state of the statics
(`ReadyCall`) with its memory, and that this memory is off the call's objects and off `KEYS`. At the first call in a
process they follow from two groups:

- the loaded image and the process's start: `LoadedImage`, `ProcessStart`;
- `ProveInput`: the arguments and the stack, which the caller gives.

**`KEYS`.** `keys_off_first`: no byte of `KEYS` is in the ready state's memory at the first call. That memory is the
dispatcher's thread-locals, and two of the image's thread-locals are apart (`HeldApart.cellsApart`).

**The input's areas.** `InputAt.mapped`: an input in `R` is one in the bytes of `R` that are data memory. So nothing
is asked of `R` outside the data memory.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.Shim.StartK (startWrites keysRegions keysCell)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion compiledDropJt jumpTables)
open ProverX64V3Clmul.Hints (tableLabel tableBytes DlogTableAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowInitVtableLabel GPowTablesAt gPowBlocks)
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

/-- **The caller's part of a call of `leanvm_prover_prove`** at the entry `b`, for the input `x` in `R`. All but the
last four fields are the clauses of `EntryPre` for the runtime at `b.σ₀`. The last four are the caller's too:

- `outWrap`: the output's struct does not wrap around;
- `empty`: an empty buffer's address is inside none of the call's objects (so for a null address);
- `got`: the input, the output's struct and its buffer have no byte of the runtime's GOT slots;
- `live`: no live block of the heap is on the call's stack. -/
structure ProveInput [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R : BitVec 64 → Prop) : Prop where
  input : InputAt R b.m0.dmem b.inp x
  output : OutputAt b.m0.dmem b.outp b.buf b.cap 1
  align : (rspOf b.m0).toNat % 16 = 8
  df : b.m0.df = false
  rt : RtPre b.rt (frameSize + b.S) b.σ₀ b.m0
  hole : HoleUnmapped b.m0.dmem
  areas : ∀ p, R p → ¬ InRange b.outp 32 p ∧ ¬ InRange b.buf b.cap p ∧ ¬ scratchRet b.m0 (frameSize + b.S) p ∧
    ¬ b.σ₀.own p
  out : ∀ p, InRange b.outp 32 p → ¬ InRange b.buf b.cap p ∧ ¬ scratchRet b.m0 (frameSize + b.S) p ∧ ¬ b.σ₀.own p
  buf : ∀ p, InRange b.buf b.cap p → ¬ scratchRet b.m0 (frameSize + b.S) p ∧ ¬ b.σ₀.own p
  outWrap : NoWrap b.outp 32
  empty : b.cap = 0 → ∀ o ∈ (b.hjt, 64) :: b.objs, Apart o.1 o.2 b.buf 0
  got : ∀ p, R p ∨ InRange b.outp 32 p ∨ InRange b.buf b.cap p → GotApart p 1
  live : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)

/-! ## The input's areas -/

/-- The bytes of `R` that are data memory. -/
def InMem (R : BitVec 64 → Prop) (d : DataMem) (p : BitVec 64) : Prop := R p ∧ (d.get? p).isSome

section
variable {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64}

theorem wordsAt_mapped {ws : List Nat} (h : WordsAt R d a ws) : WordsAt (InMem R d) d a ws :=
  ⟨h.1, fun i hi ↦ ⟨(h.2 i hi).1, (h.2 i hi).2.1, fun j hj ↦ ⟨(h.2 i hi).2.2 j hj, by
    rw [(h.2 i hi).2.1 j hj]
    rfl⟩⟩⟩

theorem wordArea_mapped {p n : Nat} {ws : List Nat} (h : WordArea R d p n ws) : WordArea (InMem R d) d p n ws :=
  ⟨h.1, fun hn ↦ let ⟨h1, h2, h3⟩ := h.2 hn; ⟨h1, h2, wordsAt_mapped h3⟩⟩

theorem byteArea_mapped {p : Nat} {bs : List UInt8} (h : ByteArea R d p bs) : ByteArea (InMem R d) d p bs :=
  ⟨h.1, fun hn ↦ let ⟨h1, h2, h3⟩ := h.2 hn; ⟨h1, h2, h3.1, fun i hi ↦ ⟨h3.2 i hi, by
    rw [h3.1 i hi]
    rfl⟩⟩⟩

/-- **An input in `R` is one in the data memory of `R`.** -/
theorem inputAt_mapped {x : Input} (h : InputAt R d a x) : InputAt (InMem R d) d a x := by
  obtain ⟨h1, h2, h3, A, pI, pH, pA, pNB, pNL, pS, pE, pV, h4, h5, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨h1, h2, h3, A, pI, pH, pA, pNB, pNL, pS, pE, pV, h4, wordsAt_mapped h5, wordArea_mapped a1, wordArea_mapped a2,
    wordArea_mapped a3, byteArea_mapped a4, wordArea_mapped a5, wordArea_mapped a6, wordArea_mapped a7,
    wordArea_mapped a8⟩

end

/-! ## What the statics hold, from the file -/

private theorem start_jumps : ∀ t ∈ [(hintsJtLabel, hintsJtTargets), (".LJTI18_0", decodeHintJt),
    (".LJTI18_1", decodeHintErrJt), (".LJTI12_0", rhintDropJt), compiledDropJt] ++ jumpTables,
    t ∈ proveImageAll.jumps := by decide +kernel

/-- `decode_op`'s jump table of the file, and the places of its targets in the code. -/
private theorem op_jump : ∃ ts : List Label, (DecodeOp.tableLabel, ts) ∈ proveImageAll.jumps ∧ ts.length = 6 ∧
    ∀ j < 6, ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code[DecodeOp.armAt.getD j 0]? =
      some (.label (ts.getD j "")) :=
  ⟨[".LLeanvmProverPinDecodeOp_8", ".LLeanvmProverPinDecodeOp_10", ".LLeanvmProverPinDecodeOp_18",
    ".LLeanvmProverPinDecodeOp_20", ".LLeanvmProverPinDecodeOp_15", ".LLeanvmProverPinDecodeOp_2"], by
    decide +kernel, rfl, by decide +kernel⟩

/-- Prove's jump table of the file, and the places of its targets in the code. -/
private theorem prove_jump : ∃ ts : List Label, (jumpTableLabel, ts) ∈ proveImageAll.jumps ∧ ts.length = 5 ∧
    ∀ j < 5, ProverX64V3Clmul.Prove.LeanvmProverProve.code[jumpTargets.getD j 0]? =
      some (.label (ts.getD j "")) :=
  ⟨[".LLeanvmProverProve_26", ".LLeanvmProverProve_51", ".LLeanvmProverProve_48", ".LLeanvmProverProve_49",
    ".LLeanvmProverProve_50"], by decide +kernel, rfl, by decide +kernel⟩

private theorem empty_slot : (emptyTableLabel, 0, emptyGroupLabel) ∈ startImage.slots := List.mem_cons_self

private theorem gPow_slot : (gPowInitVtableLabel, 32, ProverAsm.Statement.Build.X64.gPowInitLabel) ∈ startImage.slots :=
  .tail _ List.mem_cons_self

private theorem empty_part : (emptyTableLabel, 8, List.replicate 24 (0 : UInt8)) ∈ startImage.parts :=
    List.mem_cons_self

private theorem empty_align : (emptyGroupLabel, 16) ∈ startImage.aligns := List.mem_cons_self

private theorem pool_aligns : ∀ t ∈ rehashPools ++ insertPools ++ decodeHintPools, (t.1, 16) ∈ proveImageAll.aligns :=
    by
  decide +kernel

private theorem dlog_once : (tableLabel, 656) ∈ proveImageAll.onces := by decide +kernel

private theorem utf8_table : (utf8WidthLabel, utf8WidthBytes) ∈ startImage.tables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

private theorem empty_table : (emptyGroupLabel, List.replicate 16 (0xFF : UInt8)) ∈ startImage.tables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ List.mem_cons_self)))

private theorem start_table {t : Label × List UInt8} (h : t ∈ startImage.tables) : t ∈ proveImageAll.tables :=
  start_sub_all.tables h

section
variable [Host] {σ : RtState} {d : DataMem} {tb : BitVec 64} {k : Nat}

/-- A jump table whose targets are places of code at `k`. -/
private theorem jump_at {jt : Label} {ts : List Label} {F : List Directive} (hl : LinkOk proveImageAll)
    (hf : FileAt proveImageAll d) (hj : (jt, ts) ∈ proveImageAll.jumps) (hp : Placed F k) {at_ : List Nat}
    (hc : ∀ j < ts.length, F[at_.getD j 0]? = some (.label (ts.getD j ""))) :
    Mapped d (addrOf jt) (4 * ts.length) ∧ NoWrap (addrOf jt) (4 * ts.length) ∧
      ∀ j < ts.length, ∃ v : BitVec 32,
        BytesAt d (addrOf jt + BitVec.ofNat 64 (4 * j))
          ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
        addrOf jt + v.signExtend 64 = (Host.addrOf (k + at_.getD j 0)).toBitVec := by
  obtain ⟨h1, h2, h3⟩ := hf.relJt hl hj
  refine ⟨h1, h2, fun j hj' ↦ ?_⟩
  obtain ⟨v, h4, h5⟩ := h3 j hj'
  refine ⟨v, h4, h5.trans ?_⟩
  rw [← hp.label (hc j hj'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]

/-- `start`'s jump tables, from the file. -/
private theorem jumps_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d) : HintsJtAt d ∧
    ProverX64V3Clmul.Shim.RelJtAt d ".LJTI18_0" decodeHintJt ∧
    ProverX64V3Clmul.Shim.RelJtAt d ".LJTI18_1" decodeHintErrJt ∧
    ProverX64V3Clmul.Shim.RelJtAt d ".LJTI12_0" rhintDropJt ∧
    ProverX64V3Clmul.Shim.RelJtAt d compiledDropJt.1 compiledDropJt.2 ∧
    ∀ t ∈ jumpTables, ProverX64V3Clmul.Shim.RelJtAt d t.1 t.2 := by
  have h0 : ProverX64V3Clmul.Shim.RelJtAt d hintsJtLabel hintsJtTargets := hf.relJt hl (start_jumps _ (.head _))
  refine ⟨⟨h0.1, h0.2.1, h0.2.2⟩, hf.relJt hl (start_jumps _ (.tail _ (.head _))),
    hf.relJt hl (start_jumps _ (.tail _ (.tail _ (.head _)))),
    hf.relJt hl (start_jumps _ (.tail _ (.tail _ (.tail _ (.head _))))),
    hf.relJt hl (start_jumps _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), fun t h ↦
    hf.relJt hl (start_jumps t (List.mem_append_right _ h))⟩

/-- `decode_op`'s jump table, from the file, wherever its code is. -/
private theorem op_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k) : DecodeOp.TableAt d k := by
  obtain ⟨ts, h1, h2, h3⟩ := op_jump
  have h := jump_at hl hf h1 hp (at_ := DecodeOp.armAt) (by rw [h2]; exact h3)
  rw [h2] at h
  refine ⟨h.1, h.2.1, fun j hj' ↦ ?_⟩
  obtain ⟨v, h4, h5⟩ := h.2.2 j hj'
  refine ⟨v, h4, h5.trans ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]

/-- The tables of the file that `start` and its callees read. -/
private theorem tables_file (hf : FileAt proveImageAll d) :
    ∀ ts ∈ [ProverAsm.Statement.Bus.clmulRodata, ProverAsm.Statement.Keccak.keccakFTables], ∀ t ∈ ts,
      TableDataAt d t := by
  intro ts hts t h
  refine hf.table t (start_table ?_)
  rcases List.mem_cons.mp hts with rfl | hts
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · rw [List.mem_singleton] at hts
    subst hts
    exact List.mem_append_right _ h

private theorem pools_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d) :
    HashTable.PoolsAt d (rehashPools ++ insertPools ++ decodeHintPools) := fun t h ↦
  ⟨(hf.table t (start_table (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))).1,
    hl.align _ (pool_aligns t h)⟩

/-! Stated for variable labels, so that a use at a closed label needs no unfolding. -/

private theorem slot_word {l t : Label} {o : Nat} (hf : FileAt proveImageAll d) (h : (l, o, t) ∈ startImage.slots) :
    ProverAsm.Runtime.WordAt d (addrOf l + BitVec.ofNat 64 o) 8 (addrOf t).toNat :=
  hf.slot (l, o, t) (start_sub_all.slots h)

private theorem slot_zero {l t : Label} (hf : FileAt proveImageAll d) (h : (l, 0, t) ∈ startImage.slots) :
    ProverAsm.Runtime.WordAt d (addrOf l) 8 (addrOf t).toNat := by
  have h := slot_word hf h
  rwa [BitVec.add_zero] at h

private theorem slot_vtable {l t : Label} {o n : Nat} (hf : FileAt proveImageAll d) (h : (l, o, t) ∈ startImage.slots)
    (hn : NoWrap (addrOf l) n) (e : o + 8 = n) : VtableSlotAt d (addrOf l) o (Kraken.label! t) := by
  subst e
  exact ⟨slot_word hf h, hn⟩

private theorem part_bytes {l : Label} {o : Nat} {bs : List UInt8} (hf : FileAt proveImageAll d)
    (h : (l, o, bs) ∈ startImage.parts) : BytesAt d (addrOf l + BitVec.ofNat 64 o) bs :=
  hf.part (l, o, bs) (start_sub_all.parts h)

private theorem table_bytes {l : Label} {bs : List UInt8} (hf : FileAt proveImageAll d)
    (h : (l, bs) ∈ startImage.tables) : BytesAt d (addrOf l) bs := (hf.table (l, bs) (start_table h)).1

private theorem align_label {l : Label} {n : Nat} (hl : LinkOk proveImageAll) (h : (l, n) ∈ startImage.aligns) :
    (addrOf l).toNat % n = 0 := hl.align (l, n) (start_sub_all.aligns h)

private theorem empty_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d) : EmptyTableAt d :=
  And.intro (slot_zero hf empty_slot) (And.intro (part_bytes hf empty_part)
    (And.intro (table_bytes hf empty_table) (align_label hl empty_align)))

private theorem vtable_file (hf : FileAt proveImageAll d) (hn : NoWrap (addrOf gPowInitVtableLabel) 40) :
    ProverAsm.Statement.Build.X64.GPowInitVtableAt d := slot_vtable hf gPow_slot hn rfl

private theorem utf8_file (hf : FileAt proveImageAll d) : TableDataAt d (utf8WidthLabel, utf8WidthBytes) :=
  hf.table (utf8WidthLabel, utf8WidthBytes) (start_table utf8_table)

private theorem ops_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d) :
    ∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k → DecodeOp.TableAt d k :=
  fun _ hp ↦ op_file hl hf hp

/-- **What `start` reads, from the file.** `hn`: the vtable of `TABLES`' initializer does not wrap around. -/
theorem staticsContent_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d) (ht : GPowTablesAt σ d)
    (hn : NoWrap (addrOf gPowInitVtableLabel) 40) : StartK.StaticsContent σ d := by
  obtain ⟨j0, j1, j2, j3, j4, j5⟩ := jumps_file hl hf
  have h1 := vtable_file hf hn
  have h2 := tables_file hf
  have h3 := ops_file hl hf
  have h4 := utf8_file hf
  have h5 := pools_file hl hf
  have h6 := empty_file hl hf
  unfold StartK.StaticsContent
  refine And.intro ht (And.intro h1 (And.intro h2 (And.intro j0 (And.intro j1 (And.intro j2 (And.intro j3
    (And.intro j4 (And.intro h3 (And.intro j5 (And.intro h4 (And.intro h5 h6)))))))))))

/-- **Prove's jump table, from the file.** -/
theorem jumpTable_file (hl : LinkOk proveImageAll) (hf : FileAt proveImageAll d)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) : JumpTableAt d k := by
  obtain ⟨ts, h1, h2, h3⟩ := prove_jump
  have h := jump_at hl hf h1 hp (at_ := jumpTargets) (by rw [h2]; exact h3)
  rw [h2] at h
  refine ⟨h.1, h.2.1, fun j hj' ↦ ?_⟩
  obtain ⟨v, h4, h5⟩ := h.2.2 j hj'
  refine ⟨v, h4, h5.trans ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]

end

/-! ## The entry -/

/-- The statics of `StartStatics` are some of `StartK.StartStatics`'. -/
private theorem statics_sub [Kraken.Labels] : ∀ r ∈ ProverX64V3Clmul.Shim.staticRegions, r ∈ StartK.staticRegions := by
  intro r hr
  simp only [ProverX64V3Clmul.Shim.staticRegions, ProverX64V3Clmul.Shim.startRo, StartK.staticRegions, StartK.startRo,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}

omit [Host] in
/-- The call's stack, as the entry names it. -/
theorem stack_entry : rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S := by
  rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub]

omit [Host] in
theorem scratch_entry {p : BitVec 64} : scratchRet b.m0 (frameSize + b.S) p ↔
    InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) p := by
  rw [scratchRet, stack_entry, Nat.add_comm frameSize]

/-- **The image at the entry**, for the input's areas in the data memory. -/
theorem callImage_mapped {n unit : Nat} {σ : RtState} {buf : BitVec 64} {cap : Nat} {m : MachineData}
    (h : CallImage proveImageAll σ tb off n unit R buf cap m) :
    CallImage proveImageAll σ tb off n unit (InMem R m.dmem) buf cap m where
  link := h.link
  file := h.file
  loader := h.loader
  held := {
    held := fun r hr ↦ ⟨(h.held.held r hr).1, fun q hq ↦
      let ⟨h1, h2, h3⟩ := (h.held.held r hr).2 q hq
      ⟨h1, h2, fun hc ↦ h3 (hc.imp_left And.left)⟩⟩
    cells := fun r hr ↦ ⟨(h.held.cells r hr).1, fun q hq ↦
      let ⟨h1, h2, h3⟩ := (h.held.cells r hr).2 q hq
      ⟨h1, h2, fun hc ↦ h3 (hc.imp_left And.left)⟩⟩
    cellsNoWrap := h.held.cellsNoWrap
    cellsGot := h.held.cellsGot
    cellsOff := h.held.cellsOff
    cellsApart := h.held.cellsApart }

omit [Host] in
/-- The input's 192 bytes are in its areas. -/
theorem input_words {d : DataMem} {a : BitVec 64} (h : InputAt R d a x) :
    NoWrap a 192 ∧ ∀ i < 192, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := h
  have hlen : ∀ (l : List Nat) (y : Nat), l.length = 17 → (l ++ publicInputWords x.input ++ [y]).length = 24 := by
    intro l y hl
    have h6 : (publicInputWords x.input).length = 6 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil, h6, hl]
  refine ⟨?_, fun i hi ↦ (words_area hw ?_).1⟩
  · have := hw.1
    rw [hlen _ _ rfl] at this
    exact this
  · rw [hlen _ _ rfl]
    exact hi

/-- **`EntryHyp` at a call**, first or later, from the image, the placed code and the caller's part. `ht`: `TABLES`,
built or not. `hb`: its buffers are live blocks, and none of their bytes is one of the call's objects. -/
theorem entryHyp_of_image (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (h : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (ht : GPowTablesAt b.σ₀ b.m0.dmem)
    (hb : ∀ r ∈ gPowBlocks b.m0.dmem, r ∈ b.σ₀.live ∧
      ∀ q, InRange r.1 r.2 q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hn : NoWrap (addrOf gPowInitVtableLabel) 40) (I : ProveInput b x R) :
    EntryHyp b x (InMem R b.m0.dmem) := by
  have hrt := I.rt
  obtain ⟨hst, hinv, hla, hown, hgs, hgo⟩ := I.rt
  have hjt := jumpTable_file h.link h.file hp
  obtain ⟨hnwI, hinR⟩ := input_words I.input
  have hS : b.S ≤ frameSize + b.S := Nat.le_add_left _ _
  have hstack := @scratch_entry b
  have hstackW : NoWrap (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) := by
    have h1 := hst.1
    have h2 := hst.2.1
    unfold NoWrap
    rw [← stack_entry, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- an object of the image is off the call's objects
  have img : ∀ r ∈ proveImageAll.fixed ++ proveImageAll.writable, ∀ q, InRange r.1 r.2 q → ¬ b.σ₀.own q ∧ ¬ R q ∧
      ¬ InRange b.outp 32 q ∧ ¬ InRange b.buf b.cap q ∧ ¬ scratchRet b.m0 (frameSize + b.S) q := fun r hr q hq ↦ by
    obtain ⟨h1, -, h2⟩ := (h.held.held r hr).2 q hq
    refine ⟨h1, fun hx ↦ h2 (.inl hx), fun hx ↦ h2 (.inr (.inl hx)), fun hx ↦ h2 (.inr (.inr (.inl ?_))),
      fun hx ↦ h2 (.inr (.inr (.inr hx)))⟩
    rwa [Nat.one_mul]
  have jtIn : (b.jt, 20) ∈ proveImageAll.fixed ++ proveImageAll.writable := by
    obtain ⟨ts, h1, h2, -⟩ := prove_jump
    have := jump_fixed h1
    rw [h2] at this
    exact List.mem_append_left _ this
  have hjIn : (b.hjt, 64) ∈ proveImageAll.fixed ++ proveImageAll.writable :=
    List.mem_append_left _ (jump_fixed (start_jumps (hintsJtLabel, hintsJtTargets) (by simp)))
  have hbufW : NoWrap b.buf b.cap := by
    by_cases h0 : b.cap = 0
    · rw [h0]
      exact Nat.le_of_lt b.buf.isLt
    · have := (I.output.2.2.2.2 h0).2.2.2
      rwa [Nat.one_mul] at this
  have inpR : ∀ q, InRange b.inp 192 q → R q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_exists hnwI hq
    exact hinR i hi
  have bufApart : ∀ o ∈ (b.hjt, 64) :: b.objs, NoWrap o.1 o.2 → 0 < o.2 →
    (∀ q, InRange o.1 o.2 q → ¬ InRange b.buf b.cap q) →
      Apart o.1 o.2 b.buf b.cap := fun o ho hw h0 hq ↦ by
    by_cases hc0 : b.cap = 0
    · rw [hc0]
      exact I.empty hc0 o ho
    · exact Fragment.apart_of_disjoint h0 (Nat.pos_of_ne_zero hc0) hw hbufW hq
  have m1 : (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) ∈ b.objs := by simp [ProverX64V3Clmul.Shim.Ctx.objs]
  have m2 : (b.inp, 192) ∈ b.objs := by simp [ProverX64V3Clmul.Shim.Ctx.objs]
  have m3 : (b.outp, 32) ∈ b.objs := by simp [ProverX64V3Clmul.Shim.Ctx.objs]
  have m4 : (b.jt, 20) ∈ b.objs := by simp [ProverX64V3Clmul.Shim.Ctx.objs]
  have got1 : ∀ {a : BitVec 64} {n : Nat}, (∀ q, InRange a n q → GotApart q 1) → GotApart a n := fun hq l hl i hi hx ↦
    hq _ hx l hl i hi (by unfold InRange; simp)
  have hcont := staticsContent_file h.link h.file ht hn
  have hreg : ∀ r ∈ StartK.staticRegions, r ∈ proveImageAll.fixed ++ proveImageAll.writable := fun r hr ↦ by
    rcases staticRegions_image hr with hr | rfl
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(gPowTablesLabel, 56), proveImageAll_statics.statics (gPowTablesLabel, 56) (by decide +kernel), rfl⟩)
  exact {
    input := inputAt_mapped I.input
    output := I.output
    stack := hst
    align := I.align
    df := I.df
    jt := hjt
    noWrap := fun o ho ↦ by
      simp only [ProverX64V3Clmul.Shim.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact hstackW
      · exact hnwI
      · exact I.outWrap
      · exact h.link.noWrap _ jtIn
      · exact hbufW
    apart := by
      have jtW := h.link.noWrap _ jtIn
      have d1 : Apart (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) b.inp 192 :=
        Fragment.apart_of_disjoint (by omega) (by decide) hstackW hnwI fun q h1 h2 ↦
          (I.areas q (inpR q h2)).2.2.1 (hstack.mpr h1)
      have d2 : Apart (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) b.outp 32 :=
        Fragment.apart_of_disjoint (by omega) (by decide) hstackW I.outWrap fun q h1 h2 ↦
          (I.out q h2).2.1 (hstack.mpr h1)
      have d3 : Apart (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) b.jt 20 :=
        Fragment.apart_of_disjoint (by omega) (by decide) hstackW jtW fun q h1 h2 ↦
          (img _ jtIn q h2).2.2.2.2 (hstack.mpr h1)
      have d4 := bufApart _ (.tail _ m1) hstackW (by dsimp only; omega) fun q h1 h2 ↦ (I.buf q h2).1 (hstack.mpr h1)
      have d5 : Apart b.inp 192 b.outp 32 := Fragment.apart_of_disjoint (by decide) (by decide) hnwI I.outWrap
        fun q h1 h2 ↦ (I.areas q (inpR q h1)).1 h2
      have d6 : Apart b.inp 192 b.jt 20 := Fragment.apart_of_disjoint (by decide) (by decide) hnwI jtW
        fun q h1 h2 ↦ (img _ jtIn q h2).2.1 (inpR q h1)
      have d7 := bufApart _ (.tail _ m2) hnwI (show 0 < 192 by decide) fun q h1 h2 ↦ (I.areas q (inpR q h1)).2.1 h2
      have d8 : Apart b.outp 32 b.jt 20 := Fragment.apart_of_disjoint (by decide) (by decide) I.outWrap jtW
        fun q h1 h2 ↦ (img _ jtIn q h2).2.2.1 h1
      have d9 := bufApart _ (.tail _ m3) I.outWrap (show 0 < 32 by decide) fun q h1 h2 ↦ (I.out q h1).1 h2
      have d10 := bufApart _ (.tail _ m4) jtW (show 0 < 20 by decide) fun q h1 h2 ↦ (img _ jtIn q h1).2.2.2.1 h2
      unfold ProverX64V3Clmul.Shim.Ctx.objs
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (List.pairwise_singleton _ _)))) <;> intro o ho <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      · rcases ho with rfl | rfl | rfl | rfl
        exacts [d1, d2, d3, d4]
      · rcases ho with rfl | rfl | rfl
        exacts [d5, d6, d7]
      · rcases ho with rfl | rfl
        exacts [d8, d9]
      · subst ho
        exact d10
    notOwn := fun o ho i hi ↦ by
      have hin := ProverAsm.Runtime.inRange_add (a := o.1) hi
      simp only [ProverX64V3Clmul.Shim.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact hown _ (hstack.mpr hin)
      · exact (I.areas _ (hinR i hi)).2.2.2
      · exact (I.out _ hin).2.2
      · exact (img _ jtIn _ hin).1
      · exact (I.buf _ hin).2
    gotApart := fun o ho ↦ by
      simp only [ProverX64V3Clmul.Shim.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact fun l hl i hi hx ↦ hgo l hl i hi (hstack.mpr hx)
      · exact got1 fun q hq ↦ I.got q (.inl (inpR q hq))
      · exact got1 fun q hq ↦ I.got q (.inr (.inl hq))
      · exact h.link.got _ jtIn
      · exact got1 fun q hq ↦ I.got q (.inr (.inr hq))
    hintsJt := hcont.2.2.2.1
    hintsJtApart := fun o ho ↦ by
      have hw := h.link.noWrap _ hjIn
      simp only [ProverX64V3Clmul.Shim.Ctx.written, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact Fragment.apart_of_disjoint (by dsimp only; omega) (by decide) hstackW hw fun q h1 h2 ↦
          (img _ hjIn q h2).2.2.2.2 (hstack.mpr h1)
      · exact Fragment.apart_of_disjoint (show 0 < 32 by decide) (show 0 < 64 by decide) I.outWrap hw fun q h1 h2 ↦
          (img _ hjIn q h2).2.2.1 h1
      · exact Apart.symm' (bufApart (b.hjt, 64) List.mem_cons_self hw (show 0 < 64 by decide) fun q h1 h2 ↦
          (img _ hjIn q h1).2.2.2.1 h2)
    hintsJtOwn := fun i hi ↦ (img _ hjIn _ (ProverAsm.Runtime.inRange_add hi)).1
    hintsJtGot := h.link.got _ hjIn
    areas := fun p hp ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := I.areas p hp.1
      exact ⟨h1, h2, fun hx ↦ h3 (hstack.mpr hx), h4⟩
    got := hgs
    gotStack := fun l hl i hi hx ↦ hgo l hl i hi (scratch_mono hst hS hx)
    rt := RtPre.down hS hrt
    statics := by
      refine ⟨⟨hcont.1, hcont.2.1, hcont.2.2.1, hcont.2.2.2.1, hcont.2.2.2.2.1, hcont.2.2.2.2.2.1, hcont.2.2.2.2.2.2.1,
        hcont.2.2.2.2.2.2.2.2⟩, StartK.staticRegions ++ gPowBlocks b.m0.dmem, fun d' e ↦ ?_, fun r hr ↦ ?_,
        fun r hr i hi ↦ ?_⟩
      · have := staticsContent_same hcont fun r hr ↦ e r (List.mem_append_right _ hr)
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1,
          this.2.2.2.2.2.2.2.2⟩
      · obtain ⟨h1, h2, h3⟩ : NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
            ∀ q, InRange r.1 r.2 q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := by
          have st : ∀ r ∈ StartK.staticRegions, NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
              ∀ q, InRange r.1 r.2 q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := fun r hr ↦
            ⟨h.link.noWrap r (hreg r hr), h.link.got r (hreg r hr), fun q hq ↦ ((h.held.held r (hreg r hr)).2 q hq).2.2⟩
          rcases List.mem_append.mp hr with hr | hr
          · exact st r (statics_sub r hr)
          · rcases List.mem_append.mp hr with hr | hr
            · exact st r hr
            · obtain ⟨hl, ho⟩ := hb r hr
              exact ⟨(hla.2.2 r hl).2.1, hgs.2.1 r hl, ho⟩
        refine ⟨h1, h2, fun i hi ↦ ?_⟩
        have hc := h3 _ (ProverAsm.Runtime.inRange_add (a := r.1) hi)
        refine ⟨fun hx ↦ hc (.inr (.inr (.inr (hstack.mpr hx)))), fun o ho ↦ ?_⟩
        simp only [ProverX64V3Clmul.Shim.Ctx.written, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact fun hx ↦ hc (.inr (.inr (.inr (hstack.mpr hx))))
        · exact fun hx ↦ hc (.inr (.inl hx))
        · exact fun hx ↦ hc (.inr (.inr (.inl (by rwa [Nat.one_mul]))))
      · exact (img r (hreg r (statics_sub r hr)) _ (ProverAsm.Runtime.inRange_add hi)).1 }

/-- **`EntryHyp` at the first call**, from the loaded image, the placed code and the caller's part. `TABLES` is not
built, so it has no buffer. -/
theorem entryHyp_first (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (h : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hn : NoWrap (addrOf gPowInitVtableLabel) 40) (I : ProveInput b x R) :
    EntryHyp b x (InMem R b.m0.dmem) :=
  entryHyp_of_image hp h.callImage (tables_cold h proveImageAll_statics) (fun r hr ↦ by
    have hne : ¬ wordOf b.m0.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 = 0 := by
      rw [(tables_word h proveImageAll_statics).2]
      decide
    rw [gPowBlocks_none hne] at hr
    exact absurd hr List.not_mem_nil) hn I

/-! ## The shared memory -/

variable {cell : BitVec 64} {n unit cap : Nat} {σ : RtState} {buf : BitVec 64} {m : MachineData}

/-- **`TABLE` before the first call** is not built. -/
theorem dlogTable_first (h : LoadedImage proveImageAll σ tb off n unit R buf cap m) : DlogTableAt σ m.dmem none := by
  have hs := ready_listed.2.2.2.2.1
  have hr : (addrOf tableLabel, tableBytes) ∈ proveImageAll.fixed ++ proveImageAll.writable :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, rfl⟩)
  obtain ⟨h1, h2, -⟩ := static_at h hs
  refine ⟨h1, h2, fun q ⟨r, hr', hq⟩ ↦ ?_, h.link.got _ hr, once_at h dlog_once⟩
  rw [List.mem_singleton] at hr'
  subst hr'
  exact ((h.held.held _ hr).2 q hq).1

/-- **The ready state at the first call.** -/
theorem readyCall_first (h : LoadedImage proveImageAll σ tb off n unit R buf cap m)
    (hP : ProcessStart σ tb off m.dmem) : ReadyCall σ tb (tb + addrOf workerIdDtpoffLabel) off
      (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none m.dmem :=
  ReadyCall.first (h.ready proveImageAll_statics hP) (ownThread_safe h proveImageAll_statics) (dlogTable_first h)

/-- **No byte of `KEYS` is in the ready state's memory at the first call.** -/
theorem keys_off_first (h : LoadedImage proveImageAll σ tb off n unit R buf cap m) :
    ∀ p, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off p → ¬ InRange (keysCell tb) 24 p := fun _ hp hk ↦
  own_off_written h.callImage h.loader.scratch hp ⟨(keysCell tb, 24), by simp [startWrites, keysRegions], hk⟩

/-- **The shared memory at the first call** is off the call's objects: it has no live block, and its bytes are the
image's. -/
theorem shared_off_first (h : LoadedImage proveImageAll σ tb off n unit R buf cap m) {q : BitVec 64}
    (hq : HeldMem σ (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) q) :
    ¬ CallByte n unit R buf cap m q := by
  have key : ∀ q, sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none q →
      OffRun σ n unit R buf cap m q := fun q hq ↦ by
    have hr : InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := by
      rcases hq with (hq | hq) | hq
      · obtain ⟨c, hc, hin⟩ := ownThread_cell proveImageAll_statics h.loader.scratch hq
        exact ⟨c, List.mem_append_right _ hc, hin⟩
      · exact stat_image hq
      · rcases table_facts (dlogTable_first h) hq with hq | ⟨b, hb, hx⟩
        · exact hq
        · rcases hq with hq | ⟨g, hg, -⟩
          · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, ready_listed.2.2.2.2.1, rfl⟩), hq⟩
          · exact nomatch hg
    obtain ⟨r, hr, hx⟩ := hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (h.held.held r (List.mem_append_right _ hr)).2 q hx
    · exact (h.held.cells r hr).2 q hx
  rcases hq with hq | ⟨b, hb, ⟨p, hp, hin⟩, -⟩
  · exact (key q hq).2.2
  · exact absurd hin ((key p hp).2.1 b hb)

end

end

#guard_axioms staticsContent_file
#guard_axioms entryHyp_of_image
#guard_axioms entryHyp_first
#guard_axioms readyCall_first
#guard_axioms keys_off_first
#guard_axioms shared_off_first

end ProverAsm.Contract.Prove.EntryImage
