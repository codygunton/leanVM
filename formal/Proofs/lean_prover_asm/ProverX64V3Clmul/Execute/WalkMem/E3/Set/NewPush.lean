module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Execute.WalkMem.RowsFit
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.NewChunk
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the push into a new chunk, end to end

From `3955` (the `Srow` table's `n` rows a multiple of `CHUNK`, after the bump: `PostSt`):

- `wMalloc`: `malloc(CHUNK · 16)` (its precondition `newChunkPushOk`'s first part);
- `wMallocRet`: a null result goes to 8304, `handle_error`'s call (`wNull`), a stop; the chunks'
  `Vec` full, `grow_one(&table.0)` (`wOuter`, its precondition `newChunkPushOk`'s second part);
- from 3968, the header and the row (`set_hdrTail`), then `newChunkPushOk`'s end: the loop's
  state with the new chunk, the step handed, `PushPost` (`set_hdrFinish`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Statement.RawVec (GrowOnePostFor RawVecAt)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverAsm.Model.Execute (Op emitOf)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open LeanVM.Parameters (E)

public section

/-- `Set`'s table, `Srow`'s, in the frame: slot `1552`. -/
theorem tableAddr2 (c : Ctx) : tableAddr c 2 = c.slot 1552 := by
  simp only [tableAddr, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl

variable [Host] {k : Nat} {c : Ctx} {s s' : LS} {L : Nat} {m0 m : MachineData}

/-- The row's counts, as the handler writes them: the cell's count before the bump (R14). -/
@[expose] def setCs (m : MachineData) : List Nat := [(reg m .r14).toNat % 2 ^ 32]

/-- **The push into a new chunk from its header** (3968): after `malloc`'s return `m2` (a chunk
`cp ≠ 0`) and, the chunks' `Vec` full, `grow_one`'s (`M5`, `newChunkPushOk`'s alternatives), at
`m5` (`M5`'s memory, RSP `R`, the frame above `R` as at `m` but the table's first 16 bytes): the
table's `RawVecInner` `o'`, of room for one more chunk, its block mapped, not wrapping, apart from
the fixed regions and the chunk; RBX the chunks' count, R15 the chunk, R14 as at `m`. The back
edge with the row pushed (`PushPost`), or a stop. -/
theorem set_hdrFinish (hpl : Placed ExecuteMem.code k) (hP : PostSt c s L m0 s' m)
    (hit : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem) {o : Nat} {kv : E}
    (hins : OpIns (.set o kv) (ProverAsm.Model.Trace.insAt c.prog s.r.pc))
    (hcs : [(reg m .r14).toNat % 2 ^ 32] = rowCounts (emitOf c.prog s.mem s.r (.set o kv)) (esCnt s.es))
    (hbc : (s.r.bytecodeCount s.r.pc - 1) % 2 ^ 32 = esBc s.es s.r.pc) {n : Nat}
    (hn : RowsAt m.dmem (tableAddr c 2) (tableHdr s'.rh 2) n) (hmod : n % chunkRows = 0)
    {m1 m2 M5 m5 : MachineData} (hsl1 : SpillLeaf c s' m m1) (hce1 : CallEntry c m1)
    (hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD 2 0 * chunkRows)) {σ1 : RtState}
    (hal : Allocated c.rt c.S s'.σ σ1 m1 m2 (reg m2 .rax) (rowBytes.getD 2 0 * chunkRows)
      (MallocAligned (rowBytes.getD 2 0 * chunkRows)) Host.refuses)
    (hrax : reg m2 .rax ≠ 0) (hrsp2 : rspOf m2 = c.R) (hdf2 : m2.df = false)
    (hM5 : M5 = m2 ∨ ∃ m3 : MachineData, SpillLeaf c s' m2 m3 ∧ CallEntry c m3 ∧
      reg m3 .rdi = tableAddr c 2 ∧
      (tableHdr s'.rh 2).outer.cap.toNat = (tableHdr s'.rh 2).chunks.length ∧
      GrowOnePostFor 24 8 c.rt c.S σ1 (tableHdr s'.rh 2).outer m3 M5 ∧ rspOf M5 = c.R)
    (hd5 : m5.dmem = M5.dmem) (hk25 : Mapped m5.dmem (reg m2 .rax) (rowBytes.getD 2 0 * chunkRows))
    (hk5 : ∀ r ∈ c.fixedRegs, Mapped m5.dmem r.1 r.2)
    (hfr5 : ∀ p, InRange c.R walkFrame p → ¬ InRange (tableAddr c 2) 16 p →
      m5.dmem.get? p = m.dmem.get? p)
    (hrsp5 : rspOf m5 = c.R) (hdf5 : m5.df = false) {o' : VecHdr}
    (hraw : RawVecAt m5.dmem (tableAddr c 2) o')
    (hcap : (tableHdr s'.rh 2).chunks.length < o'.cap.toNat)
    (hO : Mapped m5.dmem o'.ptr (24 * o'.cap.toNat) ∧ NoWrap o'.ptr (24 * o'.cap.toNat) ∧
      (∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2) ∧
      Apart o'.ptr (24 * o'.cap.toNat) (reg m2 .rax) (rowBytes.getD 2 0 * chunkRows))
    (hbx : reg m5 .rbx = BitVec.ofNat 64 (tableHdr s'.rh 2).chunks.length)
    (h15 : reg m5 .r15 = reg m2 .rax) (h14 : reg m5 .r14 = reg m .r14) :
    Eventually (step1 Host.exe) (fun st ↦
      PushPost c k s L m0 (emitOf c.prog s.mem s.r (.set o kv)) s'.mem st ∨ AllocAbort st)
      ⟨m5, Host.addrOf (k + 3968)⟩ := by
  set e := emitOf c.prog s.mem s.r (.set o kv) with he
  set len := (tableHdr s'.rh 2).chunks.length with hlen
  set cp := reg m2 .rax
  have h0 := hP.on0
  have hon := hP.on
  have H := hon.held
  obtain ⟨hr, hks, hes, -, -⟩ := hP.same
  have hnw := hon.frame_noWrap
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hfb : frameBytes = 2696 := rfl
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have htab : tableAddr c 2 = c.slot 1552 := tableAddr2 c
  -- The table's rows fit memory.
  have hbound : 16 * n ≤ 2 ^ 64 := H.rows_le (j := 2) (by decide) hn
  have hlenn : len = n / chunkRows := by
    rw [hlen, hn.2.2.1]; unfold chunkRows at *; omega
  have hn64 : n + 1 < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos n with hz | hpos
    · rw [hz]; exact Nat.one_lt_two_pow (by decide)
    · exact Nat.lt_of_lt_of_le (by omega) hbound
  have hlen64 : len + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hlenn ▸ Nat.div_le_self n chunkRows) 1) hn64
  -- The chunk.
  obtain ⟨-, -, -, hCnw, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
  have hle16 : 0 + 16 ≤ rowBytes.getD 2 0 * chunkRows := by decide
  have hcp0 : cp + BitVec.ofNat 64 0 = cp := BitVec.add_zero cp
  have hC : Mapped m5.dmem cp 16 ∧ NoWrap cp 16 ∧ ∀ r ∈ c.fixedRegs, Apart cp 16 r.1 r.2 := by
    refine ⟨?_, ?_, fun r hr ↦ ?_⟩
    · have := sub_mapped (o := 0) (n := 16) hk25 hle16
      rwa [hcp0] at this
    · have := sub_noWrap (o := 0) (n := 16) hCnw hle16 (by decide)
      rwa [hcp0] at this
    · have := sub_apart (o := 0) (n := 16) hCnw hle16 (by decide)
        (hCap r (List.mem_append_left _ hr))
      rwa [hcp0] at this
  -- The new header.
  set hdr := o'.ptr + BitVec.ofNat 64 (24 * len)
  have hleO : 24 * len + 24 ≤ 24 * o'.cap.toNat := by omega
  have hH : Mapped m5.dmem hdr 24 ∧ NoWrap hdr 24 ∧ ∀ r ∈ c.fixedRegs, Apart hdr 24 r.1 r.2 :=
    ⟨sub_mapped hO.1 hleO, sub_noWrap hO.2.1 hleO (by decide),
      fun r hr ↦ sub_apart hO.2.1 hleO (by decide) (hO.2.2.1 r hr)⟩
  have hHC : Apart hdr 24 cp 16 := by
    have h1 := sub_apart (n := 24) hO.2.1 hleO (by decide) hO.2.2.2
    have h2 := sub_apart (o := 0) (n := 16) hCnw hle16 (by decide) h1.symm
    rw [hcp0] at h2
    exact h2.symm
  -- The frame's words, kept but the table's first 16 bytes.
  have wk : ∀ {q N v : Nat}, q + 8 + N ≤ frameBytes → 0 < N → (q + N ≤ 1552 ∨ 1568 ≤ q) →
      WordAt m.dmem (c.slot q) N v → WordAt m5.dmem (c.slot q) N v := fun hle hN hout hw ↦
    wordAt_keep hw fun p hp ↦ hfr5 p (slot_above hnw hle hN hp) fun ht ↦ by
      rw [htab] at ht
      have h1 := slot_range hnw hle hN hp
      have h2 := slot_range hnw (o := 1552) (n := 16) (by decide) (by decide) ht
      omega
  have hsl5 : KeepsSlots c m m5 := fun p hp ↦
    hfr5 p (local_above (hl := false) hnw (.inl hp)) fun ht ↦
      (H.rowW_off (.inl (Hints.inRange_sub (o := 32 * 2) (N := 16) (M := 192) (by decide) ht))).2.2.2.2.2.2.2.1 hp
  have hPw : WordAt m5.dmem (c.slot 1560) 8 o'.ptr.toNat := by
    rw [show (1560 : Nat) = 1552 + 8 from rfl, c.slot_shift, ← htab]; exact hraw.2
  have hnw5 : WordAt m5.dmem (c.slot 1576) 8 n :=
    wk (q := 1576) (by decide) (by decide) (.inr (by decide))
      (by rw [show (1576 : Nat) = 1552 + 24 from rfl, c.slot_shift, ← htab]; exact hn.2.1)
  have hpcW : WordAt m5.dmem (c.slot 20) 4 s.r.pc :=
    wk (q := 20) (by decide) (by decide) (.inl (by decide)) hit.1
  have hfpW : WordAt m5.dmem (c.slot 92) 4 s.r.fp :=
    wk (q := 92) (by decide) (by decide) (.inl (by decide)) (hr ▸ H.fp)
  have hbcW : WordAt m5.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1) :=
    wk (q := 1264) (by decide) (by decide) (.inl (by decide)) hP.count
  -- The model's row.
  obtain ⟨i1, i2, hI⟩ : ∃ a b, ProverAsm.Model.Trace.insAt c.prog s.r.pc = .setConstant a b := by
    revert hins
    cases ProverAsm.Model.Trace.insAt c.prog s.r.pc <;> simp [OpIns]
  have hEins : e.ins = .setConstant i1 i2 := by rw [he]; simp only [emitOf]; exact hI
  have hpc32 : s.r.pc < 2 ^ 32 := E1.wordAt_lt hit.1
  have hfp32 : s.r.fp < 2 ^ 32 := E1.wordAt_lt (hr ▸ H.fp)
  have hepc : e.pc.toNat = s.r.pc := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hpc32
  have hefp : e.fp.toNat = s.r.fp := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hfp32
  set br := (s.r.bytecodeCount s.r.pc - 1) % 2 ^ 32 with hbr
  have hrf : rowFields e (setCs m) br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat),
      (8, 4, (setCs m).getD 0 0), (12, 4, br)] := by
    simp only [rowFields, hEins]; rfl
  have htabOf : tableOf e.ins = 2 := by rw [hEins]; rfl
  -- The row's counts: R14 the cell's before the bump, `1264` the pc's, the steps' (`hcs`, `hbc`).
  have hcsE : rowCounts e (esCnt s'.es) = setCs m := by rw [hes]; exact hcs.symm
  have hbrE : esBc s'.es e.pc.toNat = br := by rw [hes, hepc]; exact hbc.symm
  obtain ⟨-, hNC⟩ := newChunkPushOk c.rt c.S c s' L m m1 2 n e rfl rfl hon
    (by decide) htabOf hn hmod hsl1 hce1 hrdi1
  have hNC2 := (hNC σ1 m2 hal hrax hrsp2 hdf2).2
  refine (set_hdrTail hpl hon hk5 hsl5 hrsp5 hdf5 hPw hnw5 hpcW hfpW hbcW hbx h15 hlen64 hn64
    hH hC hHC).mono ?_
  rintro st ⟨hpc', hout⟩
  unfold HdrOut at hout
  obtain ⟨hrspE, hdfE, hkE, hchg, hlenW, hcntW, hhdrW, hr0, hr4, hr8, hr12, hrdi⟩ := hout
  rw [h14] at hr8
  -- The table's first 16 bytes: frame bytes, off what the header and the row wrote.
  have htab8 : tableAddr c 2 = c.R - 8#64 + BitVec.ofNat 64 1560 := by
    rw [htab]; exact slot_eq8 c 1552
  have h16p : ∀ p, InRange (tableAddr c 2) 16 p → st.data.dmem.get? p = m5.dmem.get? p := by
    intro p hp
    by_contra hne
    rw [htab8, inRange_off_iff hnw (by decide) (by decide)] at hp
    have hpF : InRange (c.R - 8#64) frameBytes p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']; omega
    rcases hchg p hne with h | h | h
    · have := slot_range hnw (o := 1568) (n := 16) (by decide) (by decide) h
      omega
    · exact not_inRange_of_apart' hH.2.1 hnw (hH.2.2 _ hF) h hpF
    · exact not_inRange_of_apart' hC.2.1 hnw (hC.2.2 _ hF) h hpF
  have h16 : ∀ i < 16, st.data.dmem.get? (tableAddr c 2 + BitVec.ofNat 64 i) =
      m5.dmem.get? (tableAddr c 2 + BitVec.ofNat 64 i) := fun i hi ↦
    h16p _ (Hints.inRange_off0 hi)
  have hkeep16 : ∀ {q v : Nat}, q + 8 ≤ 16 → WordAt m5.dmem (tableAddr c 2 + BitVec.ofNat 64 q) 8 v →
      WordAt st.data.dmem (tableAddr c 2 + BitVec.ofNat 64 q) 8 v := fun hle hw ↦
    wordAt_keep hw fun p hp ↦ h16p p (Hints.inRange_sub hle hp)
  have ha0 : tableAddr c 2 + BitVec.ofNat 64 0 = tableAddr c 2 := BitVec.add_zero _
  have hvec : VecHdrAt st.data.dmem (tableAddr c 2) o' (len + 1) := by
    refine ⟨?_, ?_, ?_, by omega⟩
    · have := hkeep16 (q := 0) (by decide) (by rw [ha0]; exact hraw.1)
      rwa [ha0] at this
    · exact hkeep16 (q := 8) (by decide) hraw.2
    · rw [htab, ← c.slot_shift]; exact hlenW
  have hcnt : WordAt st.data.dmem (tableAddr c 2 + 24#64) 8 (n + 1) := by
    rw [htab, ← c.slot_shift]; exact hcntW
  have hfs : ∀ f ∈ rowFields e (rowCounts e (esCnt s'.es)) (esBc s'.es e.pc.toNat),
      WordAt st.data.dmem (reg m2 .rax + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hcsE, hbrE, hrf]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [hepc]; simpa using hr0
    · rw [hefp]; exact hr4
    · exact hr8
    · exact hr12
  have hchg' : ∀ p, st.data.dmem.get? p ≠ M5.dmem.get? p → OpScratch c s' p ∨
      InRange (tableAddr c 2) 32 p ∨ InRange (o'.ptr + BitVec.ofNat 64 (24 * len)) 24 p ∨
      InRange (reg m2 .rax) (rowBytes.getD 2 0 * chunkRows) p := by
    intro p hp
    rw [← hd5] at hp
    rcases hchg p hp with h | h | h
    · refine .inr (.inl ?_)
      rw [htab]
      exact Hints.inRange_sub (o := 16) (N := 16) (M := 32) (by decide)
        (by rw [← c.slot_shift]; exact h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (Hints.inRange_sub (o := 0) (N := 16) (by decide)
        (by rw [hcp0]; exact h))))
  obtain ⟨σ', honF, hstepF, hklF⟩ := hNC2 M5 st.data hM5 hrspE hdfE (by rw [← hd5]; exact hkE) o'
    hvec (fun i hi ↦ by rw [← hd5]; exact h16 i hi) hhdrW hcnt hfs hchg'
  refine .inl ⟨hpc', fun p hp ↦ (hklF p (.inl hp)).trans (hP.keeps p (.inl hp)), _,
    honF.withPc (s.r.pc + 1), (Step.trans h0 hon hP.step hstepF).withR _, rfl,
    congrArg (fun r : ProverAsm.Model.Execute.Run ↦ { r with pc := s.r.pc + 1 }) hr, hks,
    congrArg (· ++ [e]) hes, hrdi,
    (hit.keep hklF).2.2.2.1⟩

/-- **The push into a new chunk** (3955): after the bump (`PostSt`, the `Mem` `x`), the `Srow`
table's rows a multiple of `CHUNK`: `malloc`, `grow_one` if the chunks' `Vec` is full, the header
and the row; the back edge (`PushPost`), or a stop (`malloc`'s null result, `grow_one`'s). -/
theorem set_newChunk (hpl : Placed ExecuteMem.code k) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) (hP : PostSt c s L m0 s' m)
    (hit : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem)
    (hmod : ∀ n, WordAt m.dmem (c.slot 1576) 8 n → n % chunkRows = 0)
    {o : Nat} {kv : E} (hins : OpIns (.set o kv) (ProverAsm.Model.Trace.insAt c.prog s.r.pc))
    (hcs : [(reg m .r14).toNat % 2 ^ 32] = rowCounts (emitOf c.prog s.mem s.r (.set o kv)) (esCnt s.es))
    (hbc : (s.r.bytecodeCount s.r.pc - 1) % 2 ^ 32 = esBc s.es s.r.pc) :
    Eventually (step1 Host.exe) (fun st ↦
      PushPost c k s L m0 (emitOf c.prog s.mem s.r (.set o kv)) s'.mem st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 3955)⟩ := by
  set e := emitOf c.prog s.mem s.r (.set o kv) with he
  have hon := hP.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have htab : tableAddr c 2 = c.slot 1552 := tableAddr2 c
  obtain ⟨n, hn⟩ := hon.rowsAt (j := 2) (by decide)
  have hn' : RowsAt m.dmem (tableAddr c 2) (tableHdr s'.rh 2) n := hn
  have hmodn : n % chunkRows = 0 :=
    hmod n (by rw [show (1576 : Nat) = 1552 + 24 from rfl, c.slot_shift, ← htab]; exact hn'.2.1)
  set len := (tableHdr s'.rh 2).chunks.length
  set T := tableHdr s'.rh 2 with hT
  -- `malloc`'s GOT slot.
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hon.rt.2.2.2.2.1.1 "malloc" hmS
  set ret1 := (Host.addrOf (k + 3960)).toBitVec
  have hwf : (c.env m [(gotAddr "malloc", 8)] [5] ret1).WFRo := hon.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon.fixed_noWrap hr)
        (H.got r (List.mem_append_left _ hr) "malloc" hmS)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hm : Match (c.env m [(gotAddr "malloc", 8)] [5] ret1) s3955 m := hon.handler_match
    (fun l hl ↦ by simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5)
    (by simp) (by simp)
    (fun w hw i hi ↦ by
      simp only [List.mem_singleton] at hw; subst hw
      show m.dmem.get? ((c.env m [(gotAddr "malloc", 8)] [5] ret1).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [E1.env_base5, Nat.zero_add]
      dsimp only
      rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq'])
    (by simp)
  refine walk_then hpl wMalloc hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hsl1, hce1, hrdi1⟩ := malloc_call_premises hon hwf hm1
  have hs1 : SameOutside m.dmem st1.data.dmem
      (LeafW c m [(gotAddr "malloc", 8)] [5] ret1 [(0, 0, 8)]) :=
    hm1.sameOutside_within hwf malloc_leaf.2.1
  have h14_1 : reg st1.data .r14 = reg m .r14 := hm1.regs .r14 _ malloc_r14
  obtain ⟨i1, i2, hI⟩ : ∃ a b, ProverAsm.Model.Trace.insAt c.prog s.r.pc = .setConstant a b := by
    revert hins
    cases ProverAsm.Model.Trace.insAt c.prog s.r.pc <;> simp [OpIns]
  have hEins : e.ins = .setConstant i1 i2 := by rw [he]; simp only [emitOf]; exact hI
  have htabOf : tableOf e.ins = 2 := by rw [hEins]; rfl
  obtain ⟨hpre, hNC⟩ := newChunkPushOk c.rt c.S c s' L m st1.data 2 n e rfl rfl hon
    (by decide) htabOf hn' hmodn hsl1 hce1 hrdi1
  have hN : (reg st1.data .rdi).toNat = rowBytes.getD 2 0 * chunkRows := by rw [hrdi1]; decide
  refine call_leaf hpc1 (hmal s'.σ) ⟨hpre.1, by rw [hN]; decide, .of_push hon.align hce1.1 hpre.2⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  rw [hN] at hal
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce1.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hk2, hfr21⟩ := hon.malloc_frame hsl1 hce1 hal.1
  have hfrA : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr21 p hp).trans (hs1 p (not_leafW_ret hnw hp))
  have hsl2 : KeepsSlots c m st2.data := fun p hp ↦ hfrA p (local_above (hl := false) hnw (.inl hp))
  have h14_2 : reg st2.data .r14 = reg m .r14 := (hal.1.1.1 .r14 rfl).trans h14_1
  -- A machine of `st2`'s memory, RSP `R`: a walk's environment from it.
  have mk : ∀ (x : MachineData) (rt : BitVec 64), x.dmem = st2.data.dmem → rspOf x = c.R →
      (c.env x [] [] rt).WFRo ∧ Match (c.env x [] [] rt) sNone x := fun x rt hd hr ↦
    ⟨hon.env_wf_mapped (by rw [hd]; exact H.fixed_kept hk2) (by simp) (by simp) (by simp),
      hon.handler_match_at hr (fun p hp ↦ by rw [hd]; exact hsl2 p hp) (by simp) (by simp)
        (by simp) (by simp) (by simp)⟩
  -- The table's words at `st2`, as at `m`.
  have wk2 : ∀ {q N v : Nat}, q + 8 + N ≤ frameBytes → 0 < N →
      WordAt m.dmem (c.slot q) N v → WordAt st2.data.dmem (c.slot q) N v := fun hle hN hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hN hp)
  have hvO := hn'.1
  rw [htab] at hvO
  have hcapW := wk2 (q := 1552) (by decide) (by decide) hvO.1
  have hlenW := wk2 (q := 1568) (N := 8) (by decide) (by decide)
    (by rw [show (1568 : Nat) = 1552 + 16 from rfl, c.slot_shift]; exact hvO.2.2.1)
  have hcap64 : T.outer.cap.toNat < 2 ^ 64 := T.outer.cap.isLt
  have hlen64 : len < 2 ^ 64 := by have := E1.wordAt_lt hlenW; simpa using this
  obtain ⟨hwf2, hm2⟩ := mk st2.data (Host.addrOf (k + 3968)).toBitVec rfl hrsp2'
  obtain ⟨hmemR, hrspR, hbxR, h15R, h14R⟩ := mret_leaf
  have hl1576 : (c.env st2.data [] [] (Host.addrOf (k + 3968)).toBitVec).load 0 1576 8 =
      BitVec.ofNat 64 len := slot_load (o := 1568) hlenW
  have hl1560 : (c.env st2.data [] [] (Host.addrOf (k + 3968)).toBitVec).load 0 1560 8 =
      BitVec.ofNat 64 T.outer.cap.toNat := slot_load (o := 1552) hcapW
  have hfull := full_eval hl1576 hl1560 hlen64 hcap64
  -- Past `malloc`'s return, not null: the leaf's machine.
  have after : ∀ sX : MachineState,
      Match (c.env st2.data [] [] (Host.addrOf (k + 3968)).toBitVec) wMallocRet.S1 sX.data →
      sX.data.dmem = st2.data.dmem ∧ rspOf sX.data = c.R ∧ sX.data.df = false ∧
        reg sX.data .rbx = BitVec.ofNat 64 len ∧ reg sX.data .r15 = reg st2.data .rax ∧
        reg sX.data .r14 = reg m .r14 := fun sX hmX ↦
    ⟨hmX.dmem_eq_ro hwf2 hmemR, rsp_R hmX hrspR, hmX.df.trans hdf2,
      (hmX.regs .rbx _ hbxR).trans hl1576, hmX.regs .r15 _ h15R,
      (hmX.regs .r14 _ h14R).trans h14_2⟩
  refine walk_then hpl wMallocRet hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun sN ⟨hmN, hcN, hpcN⟩ ↦ ?_, fun sB ⟨hmB, hcB, hpcB⟩ ↦ ?_, fun sA ⟨hmA, hcA, hpcA⟩ ↦ ?_,
      trivial⟩
  · -- Null: `handle_error`, a stop.
    have hrax0 : reg st2.data .rax = 0 := null_eval_true hcN.1
    obtain ⟨hwfN, hmN'⟩ := mk sN.data (Host.addrOf (k + 8309)).toBitVec
      (hmN.dmem_eq_ro hwf2 null_leaf.1) (rsp_R hmN null_leaf.2)
    refine walk_then hpl wNull hwfN ⟨rfl, trivial⟩ hpcN hmN' ⟨fun st ⟨hmS, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨_, hv, hne⟩ := null_rdi
    exact .done _ (.inr (.of_raw hpc.1 (fun h0 ↦ hne ((hmS.regs .rdi _ hv).symm.trans h0))
      (ProverAsm.Runtime.cause_of_null hal.2.1 hrax0)))
  · -- The chunks' `Vec` has room: the header.
    have hrax : reg st2.data .rax ≠ 0 := null_eval hcB.2.1
    have hne : len ≠ T.outer.cap.toNat := by
      have h1 := hfull.symm.trans hcB.1
      simpa using h1
    obtain ⟨hdB, hrspB, hdfB, hbxB, h15B, h14B⟩ := after sB hmB
    have hcapB : len < T.outer.cap.toNat := lt_of_le_of_ne hvO.2.2.2 hne
    have hc0 : T.outer.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapB; simp at hcapB
    have hOb : (T.outer.ptr, 24 * T.outer.cap.toNat) ∈ s'.blocks := by
      have hj : 2 < s'.rh.length := by rw [H.rows.1]; decide
      have hT2 : T = s'.rh[2] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hj]
      exact LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1 (j := 2) (by decide)
        (by rw [← hT2]; exact List.mem_append_left _ (by
          rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc0)]
          exact List.mem_singleton_self _)))
    have hliveO := H.live _ hOb
    obtain ⟨-, -, hCm, -, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
    have hfixO : ∀ r ∈ c.fixedRegs, Apart T.outer.ptr (24 * T.outer.cap.toNat) r.1 r.2 := by
      intro r hr
      have hp := H.disj.2
      unfold LS.regions at hp
      exact ((List.pairwise_append.mp hp).2.2 r hr _ hOb).symm
    have hptrW : WordAt st2.data.dmem (c.slot 1552 + 8#64) 8 T.outer.ptr.toNat := by
      have h1 := wk2 (q := 1560) (N := 8) (by decide) (by decide)
        (by rw [show (1560 : Nat) = 1552 + 8 from rfl, c.slot_shift]; exact hvO.2.1)
      rwa [show (1560 : Nat) = 1552 + 8 from rfl, c.slot_shift] at h1
    rw [show sB = ⟨sB.data, Host.addrOf (k + 3968)⟩ by rw [← hpcB]]
    exact set_hdrFinish hpl hP hit hins hcs hbc hn' hmodn
      hsl1 hce1 hrdi1 hal hrax hrsp2' hdf2 (M5 := st2.data) (.inl rfl) hdB
      (by rw [hdB]; exact hCm) (by rw [hdB]; exact H.fixed_kept hk2)
      (fun p hp _ ↦ by rw [hdB]; exact hfrA p hp) hrspB hdfB (o' := T.outer)
      (by rw [hdB, htab]; exact ⟨hcapW, hptrW⟩)
      hcapB ⟨fun i hi ↦ by rw [hdB]; exact hk2 _ (H.notOwned _ ⟨_, List.mem_append_right _ hOb, Hints.inRange_off0 hi⟩) (hliveO.2.1 i hi), hliveO.2.2, hfixO,
        (hCap _ (List.mem_append_right _ hOb)).symm⟩ hbxB h15B h14B
  · -- The chunks' `Vec` full: `grow_one`.
    have hrax : reg st2.data .rax ≠ 0 := null_eval hcA.2.1
    have heq : T.outer.cap.toNat = len := by
      have h1 := hfull.symm.trans hcA.1
      have h2 : len = T.outer.cap.toNat := by simpa using h1
      exact h2.symm
    obtain ⟨hdA, hrspA, hdfA, hbxA, h15A, h14A⟩ := after sA hmA
    obtain ⟨hwfA, hmA'⟩ := mk sA.data (Host.addrOf (k + 3968)).toBitVec hdA hrspA
    obtain ⟨hrsp3, hw3, hok3, hrdi3, hbx3, h153, h143⟩ := outer_leaf
    refine walk_then hpl wOuter hwfA ⟨rfl, trivial⟩ hpcA hmA' ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨hsl3', hce3⟩ := hon.spillLeaf_of_match hwfA hm3 hrsp3 hw3 hok3
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm3.df.trans hdfA)
    have hsl3 : SpillLeaf c s' st2.data st3.data := by
      unfold SpillLeaf at hsl3' ⊢; rw [← hdA]; exact hsl3'
    have hb0 : (c.env sA.data [] [] (Host.addrOf (k + 3968)).toBitVec).regions[0]? =
        some (c.R - 8#64, frameBytes) := rfl
    have hrdi3' : reg st3.data .rdi = tableAddr c 2 := by
      rw [htab]
      exact (hm3.regs .rdi _ hrdi3).trans ((eval_ptr hb0 (1552 + 8)).trans (slot_eq c 1552))
    have hs3 : SameOutside sA.data.dmem st3.data.dmem
        (LeafW c sA.data [] [] (Host.addrOf (k + 3968)).toBitVec [(0, 0, 8)]) :=
      hm3.sameOutside_within hwfA hw3
    have hgpre := (hNC σ1 st2.data hal hrax hrsp2' hdf2).1 st3.data hsl3 hce3 hrdi3' heq
    refine call_leafS hpc3 (hgo σ1 T.outer) ⟨hgpre, hn'.outer_fits heq⟩ (fun st4 hpc4 hrsp4 hpost ↦ ?_)
      fun st h ↦ .done _ (.inr h)
    have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
    obtain ⟨hfr43, hfx4, hCm4, o', hraw, hcap', hOm, hOnw, hOfix, hOC⟩ :=
      hon.grow_ret hsl1 hal hrax (by decide) hsl3 hce3 hrdi3' hpost
    have hpost' := hpost
    obtain ⟨_, _, hrt2, -, -, -, -, -, -, -, -, -, -, -, hdf4⟩ := hpost'
    have hsv : ∀ r : Reg64, calleeSaved r = true → reg st4.data r = reg st3.data r :=
      fun r hr ↦ hrt2.1.1 r hr
    have heq' : (tableHdr s'.rh 2).outer.cap.toNat = (tableHdr s'.rh 2).chunks.length := heq
    rw [show st4 = ⟨st4.data, Host.addrOf (k + 3968)⟩ by rw [← hpc4]]
    exact set_hdrFinish hpl hP hit hins hcs hbc hn' hmodn
      hsl1 hce1 hrdi1 hal hrax hrsp2' hdf2 (M5 := st4.data)
      (.inr ⟨st3.data, hsl3, hce3, hrdi3', heq, hpost, hrsp4'⟩) rfl hCm4 hfx4
      (fun p hp hnt ↦ (hfr43 p hp hnt).trans ((hs3 p (not_leafW_ret hnw hp)).trans
        (by rw [hdA]; exact hfrA p hp)))
      hrsp4' hdf4 hraw (by rw [hcap']; exact lt_max_iff.mpr (by omega)) ⟨hOm, hOnw, hOfix, hOC⟩
      ((hsv .rbx rfl).trans ((hm3.regs .rbx _ hbx3).trans hbxA))
      ((hsv .r15 rfl).trans ((hm3.regs .r15 _ h153).trans h15A))
      ((hsv .r14 rfl).trans ((hm3.regs .r14 _ h143).trans h14A))

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
