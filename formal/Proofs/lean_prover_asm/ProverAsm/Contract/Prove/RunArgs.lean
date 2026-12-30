module

public import ProverAsm.Model.End.CallShape
public import ProverAsm.Contract.Prove.RunRepr
public import ProverAsm.Model.Execute.EmitMatch
import ProverAsm.Heavy

/-!
# The build's arguments from the run, the lanes and the program in memory

`args_of_run`: where the program, a run without unconstrained reads and the lanes are in memory (`shimRepr`,
`runRepr`)
and the
`Layout` is, there are `BuildArgs` that hold there, with the run's own values (`ArgsOf`); the bytes that the four are
read from
(`argBytes`) determine them; and the blocks that the build frees, with the trace's, are the run's and the lanes'.

`progAt_of_programAt`: the program's instructions as `ProgAt` reads them, from `shimRepr`.
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.End.Repr (restrict restrict_eq bsWord VecBody elemAddr)
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx)
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Model.Orch (Execution Blocks)

public section

/-! ## The instructions -/

/-- An `isa::Op` that `decode_op` wrote, as the build reads it. -/
theorem opAt_of_decode {d d0 : DataMem} {a : BitVec 64} {op : ProverAsm.Model.Execute.Op}
    (hm : Mapped d0 a 48) (he : ∀ i < 48, d.get? (a + BitVec.ofNat 64 i) = d0.get? (a + BitVec.ofNat 64 i))
    (hn : NoWrap a 48) (h : ProverX64V3Clmul.Shim.DecodeOp.OpAt d0 a op) : OpAt d a op.toTables := by
  have word : ∀ o n, o + n ≤ 48 → WordAt d (off a o) n (wordOf d0 (off a o) n) := fun o n ho ↦
    ⟨fun i hi ↦ by rw [addr_add, he _ (by omega)]; exact hm _ (by omega),
      Moved.word fun i hi ↦ by rw [addr_add]; exact he _ (by omega)⟩
  have u32 : ∀ o v, o + 4 ≤ 48 → u32At d0 a o = v → U32At d (off a o) v := fun o v ho hv ↦ hv ▸ word o 4 ho
  have byte : ∀ o v, o < 48 → byteAt d0 a o = v → d.get? (a + BitVec.ofNat 64 o) = some (UInt8.ofNat v) := by
    intro o v ho hv
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm o ho)
    rw [he o ho, hb, ← hv, byteAt, hb, Option.getD_some, UInt8.ofNat_toNat]
  have b1 : ∀ v, byteAt d0 a 0 = v → BytesAt d a [UInt8.ofNat v] := fun v hv i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    exact byte 0 v (by decide) hv
  have limb : ∀ o (k : K), o + 8 ≤ 48 → u64At d0 a o = k.lane.toNat → BytesAt d (off a o) k.toBytes := by
    intro o k ho hv
    have := (ProverAsm.Bus.X64.usizeAt_of_wordAt (hv ▸ word o 8 ho : WordAt d (off a o) 8 k.lane.toNat)
      k.lane.toNat_lt).2
    rwa [show k.lane.toNat.toUInt64 = k.lane from UInt64.ofNat_toNat] at this
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hm i hi, hn, ?_⟩
  cases op with
  | xor x y z =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨b1 _ h0, u32 _ _ (by decide) h1, u32 _ _ (by decide) h2, u32 _ _ (by decide) h3⟩
  | mul x y z =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨b1 _ h0, u32 _ _ (by decide) h1, u32 _ _ (by decide) h2, u32 _ _ (by decide) h3⟩
  | jump x y z =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨b1 _ h0, u32 _ _ (by decide) h1, u32 _ _ (by decide) h2, u32 _ _ (by decide) h3⟩
  | deref o1 o2 o3 mode =>
    obtain ⟨h0, hm', h1, h2, h3⟩ := h
    refine ⟨fun i hi ↦ ?_, u32 _ _ (by decide) h1, u32 _ _ (by decide) h2, u32 _ _ (by decide) h3⟩
    match i, hi with
    | 0, _ => exact byte 0 _ (by decide) h0
    | 1, _ =>
      rw [byte 1 _ (by decide) hm']
      cases mode <;> rfl
  | set o k =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    refine ⟨b1 _ h0, u32 _ _ (by decide) h1, ?_⟩
    have l0 := limb 8 (k.limb 0) (by decide) h2
    have l1 := limb 16 (k.limb 1) (by decide) h3
    have l2 := limb 24 (k.limb 2) (by decide) h4
    have hl : ∀ x : K, x.toBytes.length = 8 := fun x ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    intro i hi
    have hi' : i < 24 := by simpa [E.toBytes, hl] using hi
    simp only [E.toBytes]
    rw [addr_add]
    by_cases c1 : i < 8
    · rw [List.getElem_append_left (by simp [hl]; omega), List.getElem_append_left (by rw [hl]; exact c1), ← addr_add]
      exact l0 i _
    · by_cases c2 : i < 16
      · rw [List.getElem_append_left (by simp [hl]; omega), List.getElem_append_right (by rw [hl]; omega),
          show 8 + i = 16 + (i - 8) by omega, ← addr_add]
        simp only [hl]
        exact l1 (i - 8) _
      · rw [List.getElem_append_right (by simp [hl]; omega), show 8 + i = 24 + (i - 16) by omega, ← addr_add]
        simp only [List.length_append, hl]
        exact l2 (i - 16) _
  | keccak mm tail b8 cap out x f =>
    obtain ⟨h0, f1, f2, f3, f4, f5, f6, f7, m0, m1, m2, m3, t, b, c, o, x0, x1⟩ := h
    have bool : ∀ b : Bool, UInt8.ofNat b.toNat = boolByte b := fun b ↦ by cases b <;> rfl
    have fl : ∀ (o : Nat) (b : Bool), o < 48 → byteAt d0 a o = b.toNat →
        d.get? (a + BitVec.ofNat 64 o) = some (boolByte b) := fun o b ho hv ↦ by rw [byte o _ ho hv, bool]
    refine ⟨b1 _ h0, ⟨fun i hi ↦ ?_, ?_⟩, fun j ↦ ?_, u32 _ _ (by decide) t, u32 _ _ (by decide) b,
      u32 _ _ (by decide) c, u32 _ _ (by decide) o, fun j ↦ ?_⟩
    · rw [addr_add]
      match i, hi with
      | 0, _ => exact fl 1 _ (by decide) f1
      | 1, _ => exact fl 2 _ (by decide) f2
      | 2, _ => exact fl 3 _ (by decide) f3
      | 3, _ => exact fl 4 _ (by decide) f4
      | 4, _ => exact fl 5 _ (by decide) f5
    · have p6 := fl 6 _ (by decide) f6
      split
      · rename_i hp
        rw [hp] at p6
        intro i hi
        obtain rfl : i = 0 := by simpa using hi
        rw [addr_add, addr_add]
        exact p6
      · rename_i c hp
        rw [hp] at p6
        intro i hi
        rw [addr_add, addr_add]
        match i, hi with
        | 0, _ => exact p6
        | 1, _ => exact byte 7 _ (by decide) (f7 c hp)
    · match j with
      | 0 => exact u32 8 _ (by decide) m0
      | 1 => exact u32 12 _ (by decide) m1
      | 2 => exact u32 16 _ (by decide) m2
      | 3 => exact u32 20 _ (by decide) m3
    · match j with
      | 0 => exact u32 40 _ (by decide) x0
      | 1 => exact u32 44 _ (by decide) x1

/-- The word at `o` of a value whose bytes are `bs`. -/
theorem usizeAt_bsWord {d : DataMem} {a : BitVec 64} {bs : List UInt8} (hb : BytesAt d a bs) {o : Nat}
    (ho : o + 8 ≤ bs.length) : UsizeAt d (off a o) (bsWord bs o 8) := by
  have e : bsWord bs o 8 = wordOf d (off a o) 8 := by
    unfold bsWord wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    rw [addr_add, hb (o + i) (by omega), Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [e]
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt
    ⟨fun i hi ↦ by rw [addr_add, hb (o + i) (by omega)]; rfl, rfl⟩ (ProverAsm.Runtime.wordOf_lt_pow _ _ 8)

/-- **The program's instructions as the build reads them**, for a `Program` whose blocks do not wrap around. -/
theorem progAt_of_programAt [CallShape] {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    (h : callRepr.programAt d a p bl) (hn : ∀ b ∈ bl, NoWrap b.1 b.2) :
    ProgAt d a (p.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray ∧
      UsizeAt d (off a 16) p.decoded.prog.length := by
  obtain ⟨⟨bs, hlen, hb, hp⟩, -, hblp⟩ := h
  obtain ⟨hsz, hle, h63, h0, h8, hops⟩ := CallShape.prog hp
  have w : ∀ o, o + 8 ≤ 216 → UsizeAt d (off a o) (bsWord bs o 8) := fun o ho ↦ usizeAt_bsWord hb (by omega)
  have w16 := w 16 (by decide)
  rw [hsz] at w16
  have w8 := w 8 (by decide)
  have w0 := w 0 (by decide)
  rw [off_zero] at w0
  have hpt : (BitVec.ofNat 64 (bsWord bs 8 8)).toNat = bsWord bs 8 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w8.1]
  refine ⟨⟨BitVec.ofNat 64 (bsWord bs 8 8), ⟨bsWord bs 0 8, w0, by rw [hpt]; exact w8, by simpa using w16,
    by simpa using hle, h63, fun e ↦ h0 (by rw [← hpt, e]; rfl), by rw [hpt]; exact h8⟩, fun i hi ↦ ?_⟩, w16⟩
  have hi' : i < p.decoded.prog.length := by simpa using hi
  obtain ⟨hm, hop⟩ := hops i hi'
  have hmem : (BitVec.ofNat 64 (bsWord bs 8 8), 48 * bsWord bs 0 8) ∈ bl := by
    have hc : fieldOf d a 0 = bsWord bs 0 8 := wordOf_usizeAt (a := a + BitVec.ofNat 64 (8 * 0)) (by
      rw [Nat.mul_zero, BitVec.add_zero]; exact w0)
    have hp : fieldOf d a 1 = bsWord bs 8 8 := wordOf_usizeAt w8
    rw [hblp]
    unfold programBlocks
    simp only [List.append_assoc]
    refine List.mem_append_left _ ?_
    unfold Model.End.vecBlock
    rw [hc, hp, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact List.mem_singleton_self _
  have hnw := hn _ hmem
  have := opAt_of_decode (d := d) hm (fun k hk ↦ (restrict_eq (hm k hk)).symm) (by
    unfold NoWrap at hnw ⊢
    dsimp only at hnw
    unfold elemAddr
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega) hop
  simpa [elemAddr] using this

/-! ## The run -/

end

@[expose] public section

variable {Block : Type}

/-- The build's arguments of a run `e` whose heap is at `g`, of the program `p`, of the lanes `ks` in the buffer of
`cap` entries at `buf`, and of the layout `L`, read from the bytes `inputs`. -/
def argsOf (e : Execution (EntryTypes RunTrace Block)) (g : RunPtrs) (p : ProverAsm.Model.Shim.Program) (ks : Blocks)
    (buf : BitVec 64) (cap : Nat) (L : ProverAsm.Model.Layout.LayoutRs) (inputs : BitVec 64 → Prop) : BuildArgs where
  mem := imageOf e.mem
  pages := g.pages
  pagesBuf := g.pagesBuf
  pagesCap := g.pagesCap
  urBuf := g.urBuf
  urCap := g.urCap
  trace := e.trace.rows
  bytecodeCount := e.trace.bytecodeCount
  counts := e.trace.counts
  cycles := e.cycles
  memUsed := e.memUsed
  prog := (p.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray
  blocks := ks.lanes.toArray
  blocksBuf := buf
  blocksCap := cap
  layout := L
  inputs := inputs

/-- The bytes that the build's arguments are read from: the run's 296, the lanes' `Vec`'s 24, the program's 216, their
blocks `bl`, and the `Layout`'s, `Li`. -/
def argBytes (ea v pa : BitVec 64) (bl : List HeapBlock) (Li : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange ea 296 q ∨ InRange v 24 q ∨ InRange pa 216 q ∨ InRegions bl q ∨ Li q

/-- The memory's words as the build's model reads them are the executor's. -/
theorem imageOf_word (m : ProverAsm.Model.Execute.Memory) (i : Nat) : ((imageOf m).cell i).word = m.word i := by
  have hs : i >>> 16 = i / 2 ^ 16 := Nat.shiftRight_eq_div_pow i 16
  have ha : i &&& (2 ^ 16 - 1) = i % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod i 16
  unfold ProverAsm.Model.Witness.Columns.Memory.cell ProverAsm.Model.Witness.Columns.Memory.page
    ProverAsm.Model.Witness.Columns.cellIn ProverAsm.Model.Execute.Memory.word
  rw [show ProverAsm.Model.Witness.Columns.pageLog = 16 from rfl, hs, ha,
    show ProverAsm.Model.Execute.page = 2 ^ 16 from rfl]
  by_cases h : i / 2 ^ 16 < m.pages
  · simp only [imageOf, Array.getElem?_ofFn, h, ↓reduceDIte, ↓reduceIte, Array.getD_eq_getD_getElem?,
      Nat.mod_lt i (show 0 < 2 ^ 16 by decide), Option.getD_some]
    rw [Nat.div_add_mod]
  · simp only [imageOf, Array.getElem?_ofFn, h, ↓reduceDIte, ↓reduceIte]
    rfl

/-- The blocks that the build frees: the run's but for its trace's, then the lanes'. -/
theorem taken_argsOf (e : Execution (EntryTypes RunTrace Block)) (g : RunPtrs) (p : ProverAsm.Model.Shim.Program)
    (ks : Blocks) (buf : BitVec 64) (cap : Nat) (L : ProverAsm.Model.Layout.LayoutRs) (inputs : BitVec 64 → Prop) :
    (argsOf e g p ks buf cap L inputs).taken =
      g.blocks e.mem.pages ++ if cap = 0 then [] else [(buf, 200 * cap)] := by
  unfold BuildArgs.taken RunPtrs.blocks RunPtrs.pageBlocks
  rw [show (argsOf e g p ks buf cap L inputs).mem.pages.size = e.mem.pages from Array.size_ofFn]
  rfl

/-- **A run without unconstrained reads, as the build reads it** (`ExecAt`), where its 296 bytes do not wrap around.
-/
theorem RunAt.execAt {d : DataMem} {ea : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {g : RunPtrs}
    (h : RunAt d ea e g) (hn : NoWrap ea 296) (hu : e.unconstrainedReads = []) {p : ProverAsm.Model.Shim.Program}
    {ks : Blocks} {buf : BitVec 64} {cap : Nat} {L : ProverAsm.Model.Layout.LayoutRs} {inputs : BitVec 64 → Prop} :
    ExecAt d ea (argsOf e g p ks buf cap L inputs) := by
  have hsz : (imageOf e.mem).pages.size = e.mem.pages := Array.size_ofFn
  have hl := h.urLen
  rw [hu] at hl
  refine ⟨⟨?_, h.memLen, ?_, ?_, fun q hq ↦ ?_⟩, h.pagesCap, h.urCap, h.urBuf, hl, h.trace.traceAt ?_, h.cycles,
    h.memUsed⟩
  · unfold NoWrap at hn ⊢; omega
  · show VecAt d ea g.pagesBuf (imageOf e.mem).pages.size
    rw [hsz]
    exact ⟨_, h.pagesCap, h.pagesBuf, h.np, h.npLe, h.cap63, h.bufOk.1, h.bufOk.2.1⟩
  · show NoWrap g.pagesBuf (8 * (imageOf e.mem).pages.size)
    rw [hsz]
    exact h.bufOk.2.2
  · have hq' : q < e.mem.pages := hsz ▸ hq
    obtain ⟨h1, h0, h2, h3⟩ := h.page q hq'
    refine ⟨by simp [argsOf, imageOf], h1, fun e ↦ h0 (BitVec.eq_of_toNat_eq e), h2, fun i hi ↦ ?_⟩
    have := h3 i hi
    simpa [argsOf, imageOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, show i < 65536 from hi] using this
  · unfold NoWrap at hn ⊢
    rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The lanes as the build reads them** (`BlocksAt`), where their `Vec`'s 24 bytes are data memory. -/
theorem blocksAt_of_vecAt {d : DataMem} {v : BitVec 64} {ks : Blocks} {kbl : List HeapBlock}
    (h : (runRepr Block).vecAt d v ks kbl) (hm : Mapped d v 24) :
    BlocksAt d v (BitVec.ofNat 64 (fieldOf d v 1)) ks.lanes.toArray ∧ UsizeAt d v (fieldOf d v 0) := by
  obtain ⟨hle, hcap, ⟨hlen, h0, h8, hw⟩, -⟩ := h
  have hf : ∀ k < 3, UsizeAt d (off v (8 * k)) (fieldOf d v k) := fun k hk ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨fun i hi ↦ by rw [addr_add]; exact hm _ (by omega), rfl⟩
      (ProverAsm.Runtime.wordOf_lt_pow _ _ 8)
  have f0 := hf 0 (by decide)
  rw [Nat.mul_zero, off_zero] at f0
  have f1 := hf 1 (by decide)
  have f2 := hf 2 (by decide)
  refine ⟨⟨⟨_, f0, ?_, ?_, ?_, by omega, h0, h8⟩, fun x hx l hl ↦ ?_⟩, f0⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f1.1]; exact f1
  · rw [List.size_toArray, ← hlen]; exact f2
  · rw [List.size_toArray, ← hlen]; exact hle
  · have := hw x (by simpa using hx) l hl
    simpa using this

/-- **The build's arguments of a run**, at `d`: the program at `pa`, a run without unconstrained reads at `ea`, the
lanes'
`Vec` at `v`, and the `Layout` at `la`, which the bytes `Li` determine. In each memory that agrees with `d` on the bytes
that they
are read from, the arguments hold; and the blocks that the build frees, with the trace's, are the run's and the lanes'.
-/
theorem args_of_run [CallShape] {d : DataMem} {ea v pa la : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}
    {p : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {L : ProverAsm.Model.Layout.LayoutRs}
    {Li : BitVec 64 → Prop} (hP : callRepr.programAt d pa p bl) (hE : (runRepr Block).execAt d ea e ebl)
    (hV : (runRepr Block).vecAt d v ks kbl) (hu : e.unconstrainedReads = []) (hbl : ∀ b ∈ bl, NoWrap b.1 b.2)
    (hea : NoWrap ea 296) (hv : Mapped d v 24)
    (hL : ∀ d', (∀ q, Li q → d'.get? q = d.get? q) → LayoutAt d' la L) :
    ∃ (g : RunPtrs) (a : BuildArgs), a = argsOf e g p ks (BitVec.ofNat 64 (fieldOf d v 1)) (fieldOf d v 0) L
        (argBytes ea v pa (bl ++ ebl ++ kbl) Li) ∧
      (∀ d', (∀ q, a.inputs q → d'.get? q = d.get? q) →
        ExecAt d' ea a ∧ ProgAt d' pa a.prog ∧ BlocksAt d' v a.blocksBuf a.blocks ∧ UsizeAt d' v a.blocksCap ∧
          LayoutAt d' la a.layout) ∧
      (a.taken ++ traceBlocks d (off ea 56)).Perm (ebl ++ kbl) := by
  obtain ⟨g, hR, hebl, -⟩ := hE
  refine ⟨g, _, rfl, fun d' hag ↦ ?_, ?_⟩
  · have hreg : ∀ b ∈ bl ++ ebl ++ kbl, ∀ i < b.2,
        d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
      hag _ (.inr (.inr (.inr (.inl ⟨b, hb, inRange_add hi⟩))))
    have hR' := hR.move (d' := d') (a' := ea) (fun i hi ↦ hag _ (.inl (inRange_add hi))) fun b hb ↦
      hreg b (List.mem_append_left _ (List.mem_append_right _ (hebl ▸ hb)))
    have hP' := ProgramRepr.programAt_copy (d' := d') (a' := pa) hP
      (fun i hi ↦ hag _ (.inr (.inr (.inl (inRange_add hi)))))
      fun b hb ↦ hreg b (List.mem_append_left _ (List.mem_append_left _ hb))
    have hvec : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i) := fun i hi ↦
      hag _ (.inr (.inl (inRange_add hi)))
    have hf : ∀ k < 3, fieldOf d' v k = fieldOf d v k := fun k hk ↦
      Moved.word fun i hi ↦ by rw [addr_add]; exact hvec _ (by omega)
    obtain ⟨v1, v2, v3, v4⟩ := id hV
    have hV' : (runRepr Block).vecAt d' v ks kbl := by
      unfold ExecRepr.vecAt
      rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
      refine ⟨v1, v2, (runRepr Block).lanesAt_frame v3 fun i hi ↦ ?_, v4⟩
      refine hreg (BitVec.ofNat 64 (fieldOf d v 1), 200 * fieldOf d v 0) (List.mem_append_right _ ?_) i ?_
      · rw [v4]
        unfold Model.End.vecBlock
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
      · show i < 200 * fieldOf d v 0
        omega
    have hB := blocksAt_of_vecAt hV' fun i hi ↦ by rw [hvec i hi]; exact hv i hi
    rw [hf 0 (by decide), hf 1 (by decide)] at hB
    exact ⟨hR'.1.execAt hea hu, (progAt_of_programAt hP' hbl).1, hB.1, hB.2, hL d' fun q hq ↦
      hag q (.inr (.inr (.inr (.inr hq))))⟩
  · have e1 := (taken_argsOf e g p ks (BitVec.ofNat 64 (fieldOf d v 1)) (fieldOf d v 0) L
      (argBytes ea v pa (bl ++ ebl ++ kbl) Li)).trans (congrArg (g.blocks e.mem.pages ++ ·) hV.2.2.2.symm)
    rw [e1, hebl, runBlocks, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left _

end

#guard_axioms imageOf_word
#guard_axioms progAt_of_programAt
#guard_axioms args_of_run

end ProverAsm.Contract.Prove
