module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryJumpTables
public import ProverX64V3Clmul.Shim.Contracts
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve

/-!
# The entry's and `start`'s jump tables, from the loaded image

Each relative jump table `leanvm_prover_prove`, `start` and its callees read is a table of the image
(`proverRelro`): `.LJTI32_0` (the entry), `.LJTI11_0` and `.LJTI12_0` (the hint drops), `.LJTI18_0` and
`.LJTI18_1` (`decode_hint`), `.LJTI20_0` (`decode_op`), `.LJTI188_0` and `.LJTI188_1` (`Program::new`) and
`.LJTI191_0` (`drop_glue::<CompiledProgram>`). With the image's bytes (`ImageData`), its place against the
runtime (`ImageSafe`) and its relative words near their tables (`RelroNear`):

- `jumpTables_of_image`: the jump-table conjuncts of `StaticsContent` (`StartJumpTables`) and
  `EntryHyp.jt`;
- `entryJt_place`: each table's place at an entry (`ImgPlace`), and `ImgPlace.statics` the same in
  `StartStatics`' form;
- `entryJt_of_image`: the fields of `EntryHyp` about the two tables it names (`EntryJt`).

`RelroNear` is an open premise: `ImageData` does not give it (`relro_near`, `ProverAsm/LinkedRelro.lean`, proves it of
an accepted ELF).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Execute.ExecOnce (mem_relro relJt_of_image inRo_relro hintsDropJt_relro RelroNear
  getD_of_lt' InRo InImage EntryCtx ImgPlace apart_of_disjoint)

@[expose] public section

/-! ## The tables in the image -/

theorem hintsJt_relro : (hintsJtLabel, hintsJtTargets.map RelroItem.rel32) ∈ proverRelro :=
  hintsDropJt_relro

theorem rhintDropJt_relro : (".LJTI12_0", rhintDropJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 5) (L := proverRelro0) rfl rfl

theorem decodeHintJt_relro : (".LJTI18_0", decodeHintJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 8) (L := proverRelro0) rfl rfl

theorem decodeHintErrJt_relro : (".LJTI18_1", decodeHintErrJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 9) (L := proverRelro0) rfl rfl

theorem programNewJt_relro :
    ∀ t ∈ ProgramNew.jumpTables, (t.1, t.2.map RelroItem.rel32) ∈ proverRelro := by
  intro t ht
  simp only [ProgramNew.jumpTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact mem_relro (i := 0) (j := 6) (L := proverRelro0) rfl rfl
  · exact mem_relro (i := 0) (j := 7) (L := proverRelro0) rfl rfl

/-- `.LJTI20_0`'s targets, the labels of `DecodeOp.armAt`'s directives. -/
def decodeOpJt : List Label :=
  [".LLeanvmProverPinDecodeOp_8", ".LLeanvmProverPinDecodeOp_10", ".LLeanvmProverPinDecodeOp_18",
    ".LLeanvmProverPinDecodeOp_20", ".LLeanvmProverPinDecodeOp_15", ".LLeanvmProverPinDecodeOp_2"]

theorem decodeOpJt_relro : (DecodeOp.tableLabel, decodeOpJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 11) (L := proverRelro0) rfl rfl

theorem decodeOpJt_code : ∀ j < 6,
    ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code[DecodeOp.armAt.getD j 0]? =
      some (Kraken.Directive.label (decodeOpJt.getD j "")) := by
  decide +kernel

/-- `.LJTI32_0`'s targets, the labels of `jumpTargets`' directives. -/
def proveJt : List Label :=
  [".LLeanvmProverProve_26", ".LLeanvmProverProve_51", ".LLeanvmProverProve_48",
    ".LLeanvmProverProve_49", ".LLeanvmProverProve_50"]

theorem proveJt_relro : (jumpTableLabel, proveJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 14) (L := proverRelro0) rfl rfl

theorem proveJt_code : ∀ j < 5,
    ProverX64V3Clmul.Prove.LeanvmProverProve.code[jumpTargets.getD j 0]? =
      some (Kraken.Directive.label (proveJt.getD j "")) := by
  decide +kernel

/-! ## What they hold -/

section Content

variable {σ : RtState} {m : MachineData}

/-- **A relative jump table of the image** is placed as `RelJtAt` asks. -/
theorem relJtAt_of_image [Kraken.Labels] (hI : ImageData m) (hS : ImageSafe σ m.dmem)
    (hN : RelroNear) {l : Label} {ls : List Label}
    (h : (l, ls.map RelroItem.rel32) ∈ proverRelro) : RelJtAt m.dmem l ls :=
  relJt_of_image hI hS h (hN.jt h)

/-- **`drop_glue::<CompiledProgram>`'s jump table**, `.LJTI191_0`, on an `RHint`'s tag. -/
theorem compiledDropJt_of_image [Kraken.Labels] (hI : ImageData m) (hS : ImageSafe σ m.dmem)
    (hN : RelroNear) : RelJtAt m.dmem ".LJTI191_0"
      [".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_11",
        ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
        ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_10"] :=
  relJtAt_of_image hI hS hN (mem_relro (i := 0) (j := 10) (L := proverRelro0) rfl rfl)

/-- **The hint map's drop's jump table.** -/
theorem hintsJtAt_of_image [Kraken.Labels] (hI : ImageData m) (hS : ImageSafe σ m.dmem)
    (hN : RelroNear) : HintsJtAt m.dmem := by
  obtain ⟨hm, hnw, he⟩ := relJt_of_image hI hS hintsJt_relro (hN.jt hintsJt_relro)
  rw [show 4 * hintsJtTargets.length = 64 by decide] at hm hnw
  exact ⟨hm, hnw, fun j hj ↦ he j (show j < hintsJtTargets.length from hj)⟩

/-- **`decode_op`'s jump table**, its code placed at `k`. -/
theorem decodeOpTableAt_of_image [Host] (hI : ImageData m) (hS : ImageSafe σ m.dmem)
    (hN : RelroNear) {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k) :
    DecodeOp.TableAt m.dmem k := by
  obtain ⟨hm, hnw, he⟩ := relJt_of_image hI hS decodeOpJt_relro (hN.jt decodeOpJt_relro)
  rw [show 4 * decodeOpJt.length = 24 by decide] at hm hnw
  refine ⟨hm, hnw, fun j hj ↦ ?_⟩
  have h1 : j < decodeOpJt.length := hj
  have h2 : j < DecodeOp.armAt.length := hj
  obtain ⟨v, hb, hv⟩ := he j h1
  have hl := decodeOpJt_code j hj
  rw [getD_of_lt' h1, getD_of_lt' h2] at hl
  exact ⟨v, hb, hv.trans (congrArg Int64.toBitVec (hp.label hl))⟩

/-- **The entry's jump table**, its code placed at `k`. -/
theorem jumpTableAt_of_image [Host] (hI : ImageData m) (hS : ImageSafe σ m.dmem)
    (hN : RelroNear) {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    JumpTableAt m.dmem k := by
  obtain ⟨hm, hnw, he⟩ := relJt_of_image hI hS proveJt_relro (hN.jt proveJt_relro)
  rw [show 4 * proveJt.length = 20 by decide] at hm hnw
  refine ⟨hm, hnw, fun j hj ↦ ?_⟩
  have h1 : j < proveJt.length := hj
  have h2 : j < jumpTargets.length := hj
  obtain ⟨v, hb, hv⟩ := he j h1
  have hl := proveJt_code j hj
  rw [getD_of_lt' h1, getD_of_lt' h2] at hl
  exact ⟨v, hb, hv.trans (congrArg Int64.toBitVec (hp.label hl))⟩

/-- **The jump-table conjuncts of `StaticsContent`**, by name. -/
structure StartJumpTables [Host] (d : DataMem) : Prop where
  hints : HintsJtAt d
  decodeHint : RelJtAt d ".LJTI18_0" decodeHintJt
  decodeHintErr : RelJtAt d ".LJTI18_1" decodeHintErrJt
  rhintDrop : RelJtAt d ".LJTI12_0" rhintDropJt
  decodeOp : ∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k → DecodeOp.TableAt d k
  programNew : ∀ t ∈ ProgramNew.jumpTables, RelJtAt d t.1 t.2

/-- **Every jump table `StaticsContent` and `EntryHyp` state**, from the image. -/
theorem jumpTables_of_image [Host] (hI : ImageData m) (hS : ImageSafe σ m.dmem) (hN : RelroNear) :
    StartJumpTables m.dmem ∧
      ∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k → JumpTableAt m.dmem k :=
  ⟨{ hints := hintsJtAt_of_image hI hS hN
     decodeHint := relJtAt_of_image hI hS hN decodeHintJt_relro
     decodeHintErr := relJtAt_of_image hI hS hN decodeHintErrJt_relro
     rhintDrop := relJtAt_of_image hI hS hN rhintDropJt_relro
     decodeOp := fun _ hp ↦ decodeOpTableAt_of_image hI hS hN hp
     programNew := fun t ht ↦ relJtAt_of_image hI hS hN (programNewJt_relro t ht) },
    fun _ hp ↦ jumpTableAt_of_image hI hS hN hp⟩

end Content

/-! ## Where they lie -/

section Place

variable [Kraken.Labels]

/-- The jump tables' regions: the entry's, then those of `startRo`. -/
def entryJtRegions : List (BitVec 64 × Nat) :=
  [(addrOf jumpTableLabel, 20), (addrOf hintsJtLabel, 64), (addrOf ".LJTI18_0", 64),
    (addrOf ".LJTI18_1", 64), (addrOf ".LJTI12_0", 64), (addrOf DecodeOp.tableLabel, 24)] ++
    ProgramNew.jumpTables.map fun t ↦ (addrOf t.1, 4 * t.2.length)

/-- Each is a relocated table of the image. -/
theorem entryJt_ro {r : BitVec 64 × Nat} (hr : r ∈ entryJtRegions) : InRo r := by
  unfold entryJtRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact inRo_relro (N := 20) proveJt_relro rfl (by decide) (by decide)
    · exact inRo_relro (N := 64) hintsJt_relro rfl (by decide) (by decide)
    · exact inRo_relro (N := 64) decodeHintJt_relro rfl (by decide) (by decide)
    · exact inRo_relro (N := 64) decodeHintErrJt_relro rfl (by decide) (by decide)
    · exact inRo_relro (N := 64) rhintDropJt_relro rfl (by decide) (by decide)
    · exact inRo_relro (N := 24) decodeOpJt_relro rfl (by decide) (by decide)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hm := programNewJt_relro t ht
    simp only [ProgramNew.jumpTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact inRo_relro (N := 24) hm rfl (by decide) (by decide)
    · exact inRo_relro (N := 24) hm rfl (by decide) (by decide)

variable {σ : RtState} {m : MachineData} {stackSize unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {objs : List (BitVec 64 × Nat)}

/-- A byte of a region of the image is the image's. -/
theorem inImage_byte {r : BitVec 64 × Nat} (hr : InImage r) {i : Nat} (hi : i < r.2) :
    InRegions imageRegions (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, r', hr', o, ho, e⟩ := hr
  refine ⟨r', hr', ?_⟩
  rw [e, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

/-- **Each jump table's place at an entry.** -/
theorem entryJt_place (h : EntryCtx σ m stackSize unit R buf cap objs) {r : BitVec 64 × Nat}
    (hr : r ∈ entryJtRegions) : ImgPlace σ m.dmem (stackRegion m stackSize) objs r :=
  h.place (entryJt_ro hr).image

/-- **A region's place in `StartStatics`' form**: not wrapping around, off the GOT slots, none of its bytes
the runtime's, on the stack or in an object, neither the stack nor an object wrapping around. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.ImgPlace.statics {d : DataMem} {stk r : BitVec 64 × Nat}
    (h : ImgPlace σ d stk objs r) (hs : NoWrap stk.1 stk.2) (ho : ∀ o ∈ objs, NoWrap o.1 o.2) :
    (NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2,
      ¬ InRange stk.1 stk.2 (r.1 + BitVec.ofNat 64 i) ∧
      ∀ o ∈ objs, ¬ InRange o.1 o.2 (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) :=
  ⟨⟨h.noWrap, h.got, fun _ hi ↦ ⟨NativeRustcX64.Apart.not_inRange h.offStack h.noWrap hs hi,
    fun o hm ↦ NativeRustcX64.Apart.not_inRange (h.offObjs o hm) h.noWrap (ho o hm) hi⟩⟩, h.own⟩

end Place

/-! ## The entry's -/

/-- **The fields of `EntryHyp` about its two jump tables**: `jt`, the parts of `noWrap`, `notOwn` and
`gotApart` at `(c.jt, 20)`, its places against the other objects that have a byte (`apart`), and `hintsJt`
with `hintsJtApart`, `hintsJtOwn` and `hintsJtGot`. -/
structure EntryJt [Host] (c : Ctx) : Prop where
  jt : JumpTableAt c.m0.dmem c.k
  jtApart : ∀ o ∈ c.callObjs, 0 < o.2 → Apart o.1 o.2 c.jt 20
  jtOwn : ∀ i < 20, ¬ c.σ₀.own (c.jt + BitVec.ofNat 64 i)
  jtGot : GotApart c.jt 20
  hintsJt : HintsJtAt c.m0.dmem
  hintsJtApart : ∀ o ∈ c.callObjs, 0 < o.2 → Apart o.1 o.2 c.hjt 64
  hintsJtOwn : ∀ i < 64, ¬ c.σ₀.own (c.hjt + BitVec.ofNat 64 i)
  hintsJtGot : GotApart c.hjt 64

/-- The entry's stack region, as `Ctx.callObjs` spells it. -/
theorem stackRegion_eq (c : Ctx) : stackRegion c.m0 (frameSize + c.S) =
    (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8) := by
  unfold stackRegion Ctx.base
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm c.S frameSize]

/-- **`EntryHyp`'s jump-table fields at the entry**, from the image at the call: the entry's code placed at
`c.k`, the input's and the output's bytes in the call's objects (`EntryCtx`), the buffer not wrapping around
where it has a byte (`OutputAt`). A buffer of capacity `0` may point anywhere. -/
theorem entryJt_of_image [Host] {c : Ctx} {R : BitVec 64 → Prop} (hI : ImageData c.m0)
    (hN : RelroNear) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k)
    (h : EntryCtx c.σ₀ c.m0 (frameSize + c.S) 1 R c.buf c.cap [(c.inp, 192), (c.outp, 32)])
    (hb : 0 < c.cap → NoWrap c.buf c.cap) : EntryJt c := by
  have hS := h.img.1
  have hjm : (addrOf jumpTableLabel, 20) ∈ entryJtRegions :=
    List.mem_append_left _ List.mem_cons_self
  have hhm : (addrOf hintsJtLabel, 64) ∈ entryJtRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hj := entryJt_place h hjm
  have hh := entryJt_place h hhm
  have off : ∀ {r : BitVec 64 × Nat}, r ∈ entryJtRegions →
      ∀ o ∈ c.callObjs, 0 < o.2 → Apart o.1 o.2 r.1 r.2 := by
    intro r hm o ho hpos
    have hr := entryJt_place h hm
    unfold Ctx.callObjs at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · have h1 := hr.offStack
      rw [stackRegion_eq] at h1
      exact ProverX64V3Clmul.Hints.apart_symm h1
    · exact ProverX64V3Clmul.Hints.apart_symm (hr.offObjs (c.inp, 192) List.mem_cons_self)
    · exact ProverX64V3Clmul.Hints.apart_symm
        (hr.offObjs (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self))
    · refine ProverX64V3Clmul.Hints.apart_symm (apart_of_disjoint hr.noWrap (hb hpos)
        (entryJt_ro hm).1 hpos fun i hi hin ↦ ?_)
      refine h.img.2.1 _ (inImage_byte (entryJt_ro hm).image hi) (.inr (.inr (.inl ?_)))
      rw [Nat.one_mul]
      exact hin
  exact
    { jt := jumpTableAt_of_image hI hS hN hp
      jtApart := off hjm
      jtOwn := hj.own
      jtGot := hj.got
      hintsJt := hintsJtAt_of_image hI hS hN
      hintsJtApart := off hhm
      hintsJtOwn := hh.own
      hintsJtGot := hh.got }

end

end ProverX64V3Clmul.Shim
