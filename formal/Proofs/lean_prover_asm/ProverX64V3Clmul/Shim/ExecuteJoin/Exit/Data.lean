import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Ends
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Reads
import ProverAsm.Heavy

/-!
# What the entry's own code reads after `cpu::execute::execute`, kept from part to part (x86-64)

The code runs in parts, each from its own start. `Data` is what the parts read: the run and the program in the frame, the run's words, the output's words, the caller's registers, the constants. **`Data.step`**: a part that writes only the output and its own words of the frame keeps them.

- `wBlocks_congr`: the witness's blocks are the same where the witness is the same.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk wordOf_eq_of)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call)
open ProverAsm.Contract.Layout (traceBlocks)
open ProverAsm.Model.End (ProgramRepr HeapBlock fieldOf vecBlock innerBlocks elemBlocks elemsBlocks wBlocks WitnessShape)
open ProverAsm.Statement.TranscriptTier (InRegions)

section
variable {d d' : DataMem}

theorem fieldOf_eq {a : BitVec 64} {j : Nat} (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 (8 * j + i)) = d.get? (a + BitVec.ofNat 64 (8 * j + i))) : fieldOf d' a j = fieldOf d a j :=
  wordOf_eq_of fun i hi ↦ by rw [add_ofNat_add]; exact h i hi

/-- The buffer of a witness with elements is one of its blocks. -/
theorem wBlocks_buf {w n cap : Nat} (h : cap ≠ 0) : (BitVec.ofNat 64 w, 48 * cap) ∈ wBlocks d w n cap := by
  unfold wBlocks vecBlock
  rw [ite_eq_right h]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The blocks of an element are the witness's. -/
theorem wBlocks_elem {w n cap i : Nat} (hi : i < n) {b : HeapBlock} (hb : b ∈ elemBlocks d (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i))) : b ∈ wBlocks d w n cap := by
  unfold wBlocks elemsBlocks
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simpa [List.mem_range'] using hi, hb⟩)

/-- The buffer of an element's columns is one of its blocks. -/
theorem elemBlocks_buf {e : BitVec 64} (h : fieldOf d e 3 ≠ 0) : (BitVec.ofNat 64 (fieldOf d e 4), 24 * fieldOf d e 3) ∈ elemBlocks d e := by
  unfold elemBlocks
  refine List.mem_append_right _ ?_
  unfold vecBlock
  rw [ite_eq_right h]
  exact List.mem_singleton_self _

/-- The fields of an array's element are the same where its block is. -/
theorem fields_same {a : BitVec 64} {sz cap i j : Nat} (hi : i < cap) (hj : 8 * j + 8 ≤ sz) (h : ∀ o < sz * cap, d'.get? (a + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o)) :
    fieldOf d' (a + BitVec.ofNat 64 (sz * i)) j = fieldOf d (a + BitVec.ofNat 64 (sz * i)) j := fieldOf_eq fun o ho ↦ by
  rw [add_ofNat_add]
  refine h _ ?_
  have : sz * i + sz ≤ sz * cap := Nat.mul_le_mul_left sz (Nat.succ_le_of_lt hi)
  omega

/-- An element's blocks are the same where its fields and its columns' buffer are. -/
theorem elemBlocks_eq {e : BitVec 64} (f : ∀ j < 6, fieldOf d' e j = fieldOf d e j) (s : fieldOf d e 5 ≤ fieldOf d e 3)
    (h : fieldOf d e 3 ≠ 0 → ∀ o < 24 * fieldOf d e 3, d'.get? (BitVec.ofNat 64 (fieldOf d e 4) + BitVec.ofNat 64 o) = d.get? (BitVec.ofNat 64 (fieldOf d e 4) + BitVec.ofNat 64 o)) : elemBlocks d' e = elemBlocks d e := by
  unfold elemBlocks
  rw [f 0 (by omega), f 1 (by omega), f 3 (by omega), f 4 (by omega), f 5 (by omega)]
  congr 2
  unfold innerBlocks
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj' : j < fieldOf d e 5 := by simpa [List.mem_range'] using hj
  rw [fields_same (sz := 24) (by omega) (by omega) (h (by omega)), fields_same (sz := 24) (by omega) (by omega) (h (by omega))]

/-- **The witness's blocks** are the same, and its elements' fields, where the bytes of its blocks are. -/
theorem wBlocks_congr {w n cap : Nat} (hle : n ≤ cap) (hs : WitnessShape d w n) (h : ∀ b ∈ wBlocks d w n cap, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    wBlocks d' w n cap = wBlocks d w n cap ∧ ∀ i < n, ∀ j < 6, fieldOf d' (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) j = fieldOf d (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) j := by
  have hw : ∀ i < n, ∀ j < 6, fieldOf d' (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) j = fieldOf d (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) j := fun i hi j hj ↦
    fields_same (sz := 48) (Nat.lt_of_lt_of_le hi hle) (by omega) (h _ (wBlocks_buf (by omega)))
  refine ⟨?_, hw⟩
  have he : ∀ i < n, elemBlocks d' (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) = elemBlocks d (BitVec.ofNat 64 w + BitVec.ofNat 64 (48 * i)) := fun i hi ↦
    elemBlocks_eq (hw i hi) (hs i hi) fun h0 ↦ h _ (wBlocks_elem hi (elemBlocks_buf h0))
  unfold wBlocks elemsBlocks
  rw [List.flatMap_congr fun i hi ↦ he i (by simpa [List.mem_range'] using hi)]

end

section
variable [Host] {c : Call} {σ1 σ : RtState} {m1 m : MachineData} {d L : List Blk} {X : BitVec 64 → Prop} {PR : ProgramRepr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {pb ub : BitVec 64} {P pcap ucap : Nat} {pg : Nat → BitVec 64}
  {len nr cyc : Nat} {cv : Nat → Nat → Nat} {rd : Nat → Nat}

/-- **What the entry's own code reads** at the start of a part that gives back the blocks `d`, then the run's and the program's, `L`. -/
structure Data (c : Call) (σ1 : RtState) (m1 : MachineData) (d L : List Blk) (PR : ProgramRepr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (pb ub : BitVec 64) (P pcap ucap : Nat) (pg : Nat → BitVec 64) (len nr cyc : Nat) (cv : Nat → Nat → Nat) (rd : Nat → Nat) : Prop where
  objs : Objs c m1.dmem PR p bl pb ub P pcap ucap pg
  blocks : L = runBl c m1.dmem bl pb ub P pcap ucap pg
  memLen : wordOf m1.dmem (c.base + BitVec.ofNat 64 384) 8 = len
  num : wordOf m1.dmem (c.base + BitVec.ofNat 64 408) 8 = nr
  cycles : wordOf m1.dmem (c.base + BitVec.ofNat 64 640) 8 = cyc
  cells : CellsIn m1.dmem P pg len cv
  reads : ∀ x < nr, wordOf m1.dmem (ub + BitVec.ofNat 64 (4 * x)) 4 = rd x
  numLe : nr ≤ ucap
  buf : wordOf m1.dmem (reg c.m .rsi + BitVec.ofNat 64 0) 8 = c.buf.toNat
  cap : wordOf m1.dmem (reg c.m .rsi + BitVec.ofNat 64 8) 8 = c.cap
  pops : ∀ s ∈ popped, wordOf m1.dmem (c.base + BitVec.ofNat 64 s.2) 8 = (reg c.m s.1).toNat
  ret : wordOf m1.dmem (c.base + BitVec.ofNat 64 968) 8 = wordOf c.m.dmem (rspOf c.m) 8
  consts : Consts c σ1 m1 (d ++ L)

omit [Host] in
/-- The blocks of the pages, of their pointers and of the reads are the run's. -/
theorem runBl_mem {d : DataMem} : (∀ q < P, (pg q, 32 * 2 ^ 16) ∈ runBl c d bl pb ub P pcap ucap pg) ∧ (pcap ≠ 0 → (pb, 8 * pcap) ∈ runBl c d bl pb ub P pcap ucap pg) ∧ (ucap ≠ 0 → (ub, 4 * ucap) ∈ runBl c d bl pb ub P pcap ucap pg) ∧
    (∀ b ∈ traceBlocks d (c.base + BitVec.ofNat 64 416), b ∈ runBl c d bl pb ub P pcap ucap pg) ∧ ∀ b ∈ bl, b ∈ runBl c d bl pb ub P pcap ucap pg := by
  unfold runBl optBl
  refine ⟨fun q hq ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ List.mem_append_right _ hb⟩ <;> refine List.mem_append_left _ ?_
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_right h]; exact List.mem_singleton_self _)))
  · exact List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_right h]; exact List.mem_singleton_self _))
  · exact List.mem_append_right _ hb

/-- **A part keeps the constants.** -/
theorem Consts.step (Z : Consts c σ1 m1 (d ++ L)) (S : Start c σ1 m1 (d ++ L) X) (N : Now c σ1 m1 (d ++ L) X d σ m) : Consts c σ m L := by
  have con : ∀ {b : Blk}, Const c σ1 m1 (d ++ L) b → Const c σ m L b := fun {b} C ↦ {
    mapped := fun i hi ↦ by
      rw [(N.const S C (ProverAsm.Runtime.inRange_add hi)).1]
      exact C.mapped i hi
    own := fun q hq ↦ (N.const S C hq).2
    obj := C.obj
    blk := fun q hq ⟨b', hb, h⟩ ↦ C.blk q hq ⟨b', List.mem_append_right _ hb, h⟩ }
  exact {
    jt := ProverX64V3Clmul.Shim.hintsJtAt_congr Z.jt fun i hi ↦ (N.const S Z.jtOff (ProverAsm.Runtime.inRange_add hi)).1
    jtOff := con Z.jtOff
    jtGot := Z.jtGot
    zero := fun i hi ↦ ((N.const S Z.zeroOff (ProverAsm.Runtime.inRange_add (by simpa using hi))).1).trans (Z.zero i hi)
    zeroWrap := Z.zeroWrap
    zeroOff := con Z.zeroOff }

/-- **A part keeps what the code reads.** -/
theorem Data.step (D : Data c σ1 m1 d L PR p bl pb ub P pcap ucap pg len nr cyc cv rd) (S : Start c σ1 m1 (d ++ L) X) (N : Now c σ1 m1 (d ++ L) X d σ m) (hX : ∀ q, X q → OutLen c q ∨ Xw c q) : Data c σ m [] L PR p bl pb ub P pcap ucap pg len nr cyc cv rd := by
  have hc := S.legal
  have h0 := rsp_facts hc
  -- the frame
  have frm : ∀ o, 88 ≤ o → o < 976 → m.dmem.get? (c.base + BitVec.ofNat 64 o) = m1.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦ N.frm S h2 fun h ↦ by
    rcases hX _ h with h | h
    · exact io_stk hc (.inl (by rw [out_toNat hc]; rw [outLen_toNat hc] at h; omega)) (frm_obj hc h2)
    · exact xw_frm hc (.inr ⟨h1, h2⟩) h
  have fw : ∀ o n, 88 ≤ o → o + n ≤ 976 → wordOf m.dmem (c.base + BitVec.ofNat 64 o) n = wordOf m1.dmem (c.base + BitVec.ofNat 64 o) n := fun o n h1 h2 ↦ wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact frm _ (by omega) (by omega)
  -- the output
  have out : ∀ o, o + 8 ≤ 16 → wordOf m.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 = wordOf m1.dmem (reg c.m .rsi + BitVec.ofNat 64 o) 8 := fun o ho ↦ wordOf_eq_of fun i hi ↦ by
    have hw := hc.outWrap
    unfold NoWrap at hw
    have hq : InRange (reg c.m .rsi) 32 (reg c.m .rsi + BitVec.ofNat 64 (o + i)) := ProverAsm.Runtime.inRange_add (by omega)
    rw [add_ofNat_add]
    refine N.out S (.inl hq) fun h ↦ ?_
    rcases hX _ h with h | h | h
    · rw [outLen_toNat hc, toNat_add_of_lt (by omega)] at h
      omega
    · exact io_stk hc (.inl hq) (by rw [loc_iff hc] at h; rw [stk_iff hc]; omega)
    · exact (hc.out _ hq).1 h
  -- the blocks
  have blk : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → m.dmem.get? q = m1.dmem.get? q := fun b hb q hq ↦
    N.blk S (List.mem_append_right _ hb) (ProverX64V3Clmul.Shim.Drop.notin_of_pfx List.prefix_rfl S.nodup hb) hq
  obtain ⟨b1, b2, b3, b4, b5⟩ := runBl_mem (c := c) (d := m1.dmem) (bl := bl) (pb := pb) (ub := ub) (P := P) (pcap := pcap) (ucap := ucap) (pg := pg)
  rw [← D.blocks] at b1 b2 b3 b4 b5
  have bw : ∀ b ∈ L, ∀ o n, o + n ≤ b.2 → wordOf m.dmem (b.1 + BitVec.ofNat 64 o) n = wordOf m1.dmem (b.1 + BitVec.ofNat 64 o) n := fun b hb o n ho ↦ wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact blk b hb _ (ProverAsm.Runtime.inRange_add (by omega))
  obtain ⟨t1, t2⟩ := Drop.Trace.caps_moved (d' := m.dmem) (T' := c.base + BitVec.ofNat 64 416) D.objs.trace (fun i hi ↦ by rw [add_ofNat_add]; exact frm _ (by omega) (by omega)) fun q ⟨b, hb, hq⟩ ↦ blk b (b4 b hb) q hq
  have O := D.objs
  have hle := O.pages.le
  have hnl := D.numLe
  refine {
    objs := {
      pages := ⟨(fw 368 8 (by omega) (by omega)).trans O.pages.ptr, (fw 376 8 (by omega) (by omega)).trans O.pages.num, hle, fun q hq ↦ (bw _ (b2 (by omega)) (8 * q) 8 (by dsimp only; omega)).trans (O.pages.page q hq)⟩
      pcap := (fw 360 8 (by omega) (by omega)).trans O.pcap
      ucap := (fw 392 8 (by omega) (by omega)).trans O.ucap
      uptr := (fw 400 8 (by omega) (by omega)).trans O.uptr
      trace := t1
      program := ProgramRepr.programAt_copy O.program (fun i hi ↦ by rw [add_ofNat_add]; exact frm _ (by omega) (by omega)) fun b hb i hi ↦ blk b (b5 b hb) _ (ProverAsm.Runtime.inRange_add hi) }
    blocks := by rw [D.blocks, runBl, runBl, t2]
    memLen := (fw 384 8 (by omega) (by omega)).trans D.memLen
    num := (fw 408 8 (by omega) (by omega)).trans D.num
    cycles := (fw 640 8 (by omega) (by omega)).trans D.cycles
    cells := ⟨D.cells.ne, fun i hi h t ht ↦ ?_, D.cells.beyond⟩
    reads := fun x hx ↦ (bw _ (b3 (by omega)) (4 * x) 4 (by dsimp only; omega)).trans (D.reads x hx)
    numLe := hnl
    buf := (out 0 (by omega)).trans D.buf
    cap := (out 8 (by omega)).trans D.cap
    pops := fun s hs ↦ (fw s.2 8 ?_ ?_).trans (D.pops s hs)
    ret := (fw 968 8 (by omega) (by omega)).trans D.ret
    consts := ?_ }
  · refine Eq.trans ?_ (D.cells.inside i hi h t ht)
    rw [add_ofNat_add]
    exact bw _ (b1 _ h) _ 8 (by dsimp only; omega)
  · revert s; decide
  · revert s; decide
  · exact D.consts.step S N

end

end ProverX64V3Clmul.Shim.ExecuteExit
