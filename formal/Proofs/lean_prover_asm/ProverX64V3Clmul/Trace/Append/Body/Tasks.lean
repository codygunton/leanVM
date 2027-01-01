module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.Loop
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverAsm.Runtime.X64.CallRule
-- `PartsBytes` is not exposed.
import all ProverX64V3Clmul.Trace.Append.Tasks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A table's tasks' loop in `RowSet::append`'s body (x86-64)

`RowSet::append` first builds a table's tasks: for each part and each chunk of its table, 32 bytes in the tasks' `Vec` (the
chunk's `Vec`, the part's offsets, the row where the chunk's rows go), while `end` advances by the chunk's length. A full
`Vec` goes through `grow_one`, which reallocates: it can move the block, free the old one and unmap it.

`part_loop` proves the loop for any table whose code's walks do what `LoopCode` says: from a part's head (`TOut`) to the end
(`TEnd`), or to a stop entry (`grow_one`'s, its allocation failing). `append_tasks` is the `XOR` table's, from the body's
first cut (`AtStart`) to `AtTasksEnd`. Its only callee is `grow_one` (`GrowOneAllocFor eventGrowOneSym 32 8`, which
`GrowOneCopies.event_spec` proves of the pinned copy from `malloc`'s and `realloc`'s contracts).

These are the forms for all six tables. `Trace.Append.part_loop` and its lemmas, of the same names, are the `SET` table's and
keep less of the runtime (`Trace.Append.LoopRt`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The chunks' loop's registers and part word, at chunk `c` of part `p`. -/
structure TRegs (t : Tbl) (Q : Parts) (F : BitVec 64) (h : VecHdr) (p c : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = h.ptr
  rbp : reg m .rbp = BitVec.ofNat 64 (Q.idx p c)
  off : reg m t.rOff = BitVec.ofNat 64 (32 * Q.idx p c + 24)
  rbx : reg m .rbx = Q.op p
  r14 : reg m .r14 = BitVec.ofNat 64 (Q.ol p)
  vec : reg m t.rVec = Q.vec p c
  cend : reg m t.rEnd = Q.vec p (Q.nc p)
  part : WordAt m.dmem (slot F t.partSlot) 8 (Q.ent p).toNat

section
variable [Host]

/-- Chunk `c` of part `p`, at the push's capacity check. -/
def THead (t : Tbl) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64) (p c : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + t.iHead) ∧ p < Q.P ∧ c < Q.nc p ∧ ∃ σ h, LoopRt rt S m0 σL dS F K Z B σ h st.data.dmem ∧
    TFrame t Q F tls sf h (Q.idx p c) (start + Q.rowsBefore p c) st.data ∧ TRegs t Q F h p c st.data ∧
    DoneAt st.data.dmem h.ptr Q start p c

/-- Chunk `c` of part `p`, with room for its task. -/
def TBody (t : Tbl) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64) (p c : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + t.iBody) ∧ p < Q.P ∧ c < Q.nc p ∧ ∃ σ h, LoopRt rt S m0 σL dS F K Z B σ h st.data.dmem ∧
    TFrame t Q F tls sf h (Q.idx p c) (start + Q.rowsBefore p c) st.data ∧ TRegs t Q F h p c st.data ∧
    DoneAt st.data.dmem h.ptr Q start p c ∧ Q.idx p c < h.cap.toNat

/-- **The `XOR` table's tasks built**, for the caller's values `C` at `RowSet::append`'s entry `m`, the function placed at
`K0`. `dS` is the memory at the LOOP'S START, which differs from the entry's only in the frame. The memory at the end is the
machine's own: `TEnd` states `LoopRt` of it, for the runtime's state at the end, with the tasks and `end` the table's new
length. What stays mapped since the entry is only what `LoopRt.kept` (`KeptOff`) says: every byte but those that the runtime
owned at the entry, as `grow_one`'s `realloc` may unmap. The entry's callee-saved registers and return address are still in
the frame. -/
def AtTasksEnd (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS, SameOutside m.dmem dS (InRange (C.F - 8#64) 232) ∧
    TEnd .xor (K0 + b0Offset) rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor)
      ((C.ghost m.dmem).Bd .xor) (C.Q .xor) (C.start .xor) (tls0 C.F m) C.sf st ∧
    PSaved C.F m st.data.dmem

end

end

public section

/-! ## The frame and the stack below it (`low`) -/

/-- The frame's bytes are `low`. -/
theorem low_of_frame {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64} (hq : InRange (F - 8#64) 176 q) :
    low F S q := by
  have h1 := h.fb
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [Sym.inRange_iff (by omega)] at hq
  unfold low
  rw [Sym.inRange_iff (by omega)]
  omega

/-- A run of bytes none of which is `low` is apart from the frame. -/
theorem frame_apart {S : Nat} {F : BitVec 64} (h : FrameFit S F) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : ∀ i < n, ¬ low F S (b + BitVec.ofNat 64 i)) : Apart (F - 8#64) 176 b n :=
  apart_of_not_inRange (by decide) hn fun i hi hin ↦ hb i hi (low_of_frame h hin)

theorem slot_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {o i : Nat} (ho : o + i < 168) :
    low F S (slot F o + BitVec.ofNat 64 i) := by
  rw [← slot_add]
  exact low_of_frame h (inRange_off0 (by omega) (by decide))

/-- `grow_one`'s stack and return slot are `low`. -/
theorem stack_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64}
    (hq : InRange (F - 8#64 - BitVec.ofNat 64 S) (S + 8) q) : low F S q := by
  have h1 := h.stack_toNat
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [Sym.inRange_iff (by omega)] at hq
  unfold low
  rw [Sym.inRange_iff (by omega)]
  omega

/-- The tasks' `Vec` in the frame is `low`. -/
theorem vec_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64}
    (hq : InRange (slot F 56) 16 q) : low F S q := by
  have h1 := h.slot_toNat (o := 56) (by omega)
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [Sym.inRange_iff (by omega)] at hq
  unfold low
  rw [Sym.inRange_iff (by omega)]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {σL : RtState} {dS : DataMem} {F : BitVec 64}
  {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {fo : Nat} {Q : Parts} {start : Nat} {σ : RtState} {h : VecHdr}

/-! ## What the loop keeps -/

/-- The frame is data memory. -/
theorem LoopRt.frameMapped {d : DataMem} (hl : LoopRt rt S m0 σL dS F K Z B σ h d) (hF : FrameFit S F) :
    Mapped d (F - 8#64) 176 := fun _ hi ↦ (hl.lowOk _ (low_of_frame hF (inRange_off0 hi (by decide)))).1

/-- **What the loop keeps survives** a change of memory in the frame, `grow_one`'s stack and the tasks' block that keeps data
memory mapped. -/
theorem LoopRt.of_agree {d d' : DataMem} (hl : LoopRt rt S m0 σL dS F K Z B σ h d) (hk : Kept d d')
    (hgot : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 176)) (hKl : ∀ q, K q → ¬ low F S q)
    (hag : ∀ q, ¬ low F S q → ¬ InRegions (h.block 32) q → d'.get? q = d.get? q) :
    LoopRt rt S m0 σL dS F K Z B σ h d' := by
  obtain ⟨⟨hinv, hla, hgs⟩, hlive, hcap, hlow, hkeep, hkept, hll, hzl, hbl, hlaL, hlL, hoL, hgL, hfT, hth, hsm⟩ := hl
  have hown : ∀ q, σ.own q → d'.get? q = d.get? q := fun q hq ↦
    hag q (fun hq' ↦ (hlow q hq').2.1 hq) fun hb ↦ by
      obtain ⟨b, hb', hin⟩ := hb
      exact not_own_of_live hla (hlive b hb').1 hin hq
  refine ⟨⟨rt.inv_frame σ d d' hinv hown, ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgs.2⟩⟩,
    fun b hb ↦ ?_, hcap, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hn hq ↦ hk q (hkept q hn hq), hll, hzl, hbl, hlaL, hlL, hoL, hgL, hfT, hth,
    fun q hq ↦ (hag q (fun h ↦ hq (.inl h)) fun hb ↦ hq (.inr (hfT q hb))).trans (hsm q hq)⟩
  · obtain ⟨h1, h2, h3⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩
  · obtain ⟨hw, hnw, hno⟩ := hgs.1 l hl
    refine ⟨hw.of_agree fun i hi ↦ hag _ (hgot l hl i hi) fun hb ↦ ?_, hnw, hno⟩
    obtain ⟨b, hb', hin⟩ := hb
    exact hgs.2.1 b (hlive b hb').1 l hl i hi hin
  · obtain ⟨h1, h2, h3⟩ := hlive b hb
    exact ⟨h1, fun i hi ↦ hk _ (h2 i hi), h3⟩
  · obtain ⟨h1, h2, h3⟩ := hlow q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hkeep q hq
    exact ⟨(hag q (hKl q hq) h3).trans h1, h2, h3⟩

theorem THyp.partsAt (hy : THyp fo S m0 F K Z B Q start) {d : DataMem} (hl : LoopRt rt S m0 σL dS F K Z B σ h d) :
    PartsAt fo Q d :=
  hy.parts.of_agree fun q hq ↦ (hl.keep q (hy.keepParts q hq)).1

/-- What the loop keeps, after a walk that writes only the frame. -/
theorem LoopRt.after_frame (hy : THyp fo S m0 F K Z B Q start) {env : Env} {S' : SState} {m' : MachineData}
    (hl : LoopRt rt S m0 σL dS F K Z B σ h env.mem0) (hm' : Match env S' m') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (F - 8#64, 176)) (hwi : writesIn [0] S' = true) :
    LoopRt rt S m0 σL dS F K Z B σ h m'.dmem :=
  hl.of_agree (hm'.kept_ro hwf) hy.got hy.keepLow fun q hq _ ↦
    get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb] at hb'
      cases hb'
      exact hq (low_of_frame hy.frame hin)

/-- The tasks survive a walk that writes only the frame. -/
theorem doneAt_after_frame {p c : Nat} (hy : THyp fo S m0 F K Z B Q start) {env : Env} {S' : SState} {m' : MachineData}
    (hd : DoneAt env.mem0 h.ptr Q start p c)
    (hl : LoopRt rt S m0 σL dS F K Z B σ h env.mem0) (hle : Q.idx p c ≤ h.cap.toNat) (hm' : Match env S' m')
    (hwf : env.WFRo) (hb : env.regions[0]? = some (F - 8#64, 176)) (hwi : writesIn [0] S' = true) :
    DoneAt m'.dmem h.ptr Q start p c :=
  hd.of_agree fun p' c' hc hbf j hj ↦ get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    rw [hb] at hb'
    cases hb'
    have hlt := Q.idx_lt_of_before hc hbf
    exact (hl.lowOk _ (low_of_frame hy.frame hin)).2.2 (entry_inBlock (by omega) hj hl.cap)

omit [Kraken.Labels] in
theorem TFrame.of_same {t : Tbl} {Q : Parts} {F tls sf : BitVec 64} {h : VecHdr} {n e : Nat} {m m' : MachineData}
    (hf : TFrame t Q F tls sf h n e m) (hd : m'.dmem = m.dmem) (hrsp : reg m' .rsp = F) (hdf : m'.df = m.df) :
    TFrame t Q F tls sf h n e m' :=
  ⟨hrsp, hdf.trans hf.df, hd ▸ hf.cap, hd ▸ hf.ptr, hd ▸ hf.wn, hd ▸ hf.wend, hd ▸ hf.last,
    hd ▸ hf.wtls, hd ▸ hf.wsf, hf.le, fun hk ↦ hd ▸ hf.wpp hk, hd ▸ hf.wP⟩

omit [Kraken.Labels] in
theorem TRegs.of_same {t : Tbl} {Q : Parts} {F : BitVec 64} {h : VecHdr} {p c : Nat} {m m' : MachineData}
    (hr : TRegs t Q F h p c m) (hd : m'.dmem = m.dmem)
    (hk : ∀ r ∈ t.loopRegs, reg m' r = reg m r) :
    TRegs t Q F h p c m' :=
  ⟨(hk _ (by simp [Tbl.loopRegs])).trans hr.rax, (hk _ (by simp [Tbl.loopRegs])).trans hr.rbp,
    (hk _ (by simp [Tbl.loopRegs])).trans hr.off, (hk _ (by simp [Tbl.loopRegs])).trans hr.rbx,
    (hk _ (by simp [Tbl.loopRegs])).trans hr.r14, (hk _ (by simp [Tbl.loopRegs])).trans hr.vec,
    (hk _ (by simp [Tbl.loopRegs])).trans hr.cend, hd ▸ hr.part⟩

omit [Kraken.Labels] in
theorem loopRegs_saved : ∀ t : Tbl, ∀ r ∈ t.loopRegs.tail, calleeSaved r = true
  | .xor | .mul | .set | .deref | .jump | .kec => by decide

omit [Kraken.Labels] in
theorem partSlot_out (t : Tbl) : t.partSlot + 8 ≤ 56 ∨ 72 ≤ t.partSlot := by cases t <;> decide

omit [Kraken.Labels] in
theorem partSlot_le (t : Tbl) : t.partSlot + 16 ≤ 176 := by cases t <;> decide

/-! ## `grow_one` -/

/-- **`grow_one`'s precondition** at the call, RSP at the return slot `F - 8`, RDI the tasks' `Vec`. -/
theorem grow_pre (hy : THyp fo S m0 F K Z B Q start)
    {d : MachineData} (hl : LoopRt rt S m0 σL dS F K Z B σ h d.dmem) (hrsp : rspOf d = F - 8#64)
    (hrdi : reg d .rdi = slot F 56) (hdf : d.df = false) (hcap : WordAt d.dmem (slot F 56) 8 h.cap.toNat)
    (hptr : WordAt d.dmem (slot F 64) 8 h.ptr.toNat) : GrowOnePreFor 32 rt S σ h d := by
  have hF := hy.frame
  have hs := hF.stack_toNat
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have h56 := hF.slot_toNat (o := 56) (by omega)
  have hsr : stackRegion d S = (F - 8#64 - BitVec.ofNat 64 S, S + 8) := by
    unfold stackRegion
    rw [hrsp]
  have hsl : ∀ q, scratchRet d S q → low F S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrsp] at hq
    exact stack_low hF hq
  have hblk : ∀ b ∈ h.block 32, ∀ i < b.2, ¬ low F S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi hlw ↦ by
    obtain ⟨rfl, -⟩ := mem_block hb
    exact (hl.lowOk _ hlw).2.2 ⟨_, hb, inRange_off0 hi (by have := hl.cap; omega)⟩
  have hbpos : ∀ b ∈ h.block 32, 0 < b.2 := fun b hb ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have := cap_pos h0
    show 0 < 32 * h.cap.toNat
    omega
  refine ⟨.of_push hy.frame.al hrsp hdf, ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩, hl.rt.1, hl.rt.2.1,
    fun q hq ↦ (hl.lowOk q (hsl q hq)).2.1, hl.rt.2.2, fun l hl' i hi hin ↦ hy.got l hl' i hi ?_⟩,
    ⟨by rw [hrdi]; exact hcap, by rw [hrdi, show slot F 56 + 8#64 = slot F 64 by
      unfold slot; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]]; exact hptr⟩,
    hl.cap, hl.live, ?_, fun q hq ↦ ?_, ?_⟩
  · rw [hrsp]
    exact (hl.lowOk _ (stack_low hF (inRange_off0 hi (by have := F.isLt; omega)))).1
  · exact hsl _ hin
  · -- The tasks' `Vec`, the stack and the block are apart.
    rw [hsr, hrdi]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · unfold NoWrap; rw [h56]; omega
      · unfold NoWrap; rw [hs]; omega
      · exact (hl.live r hr).2.2
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · unfold Apart; rw [h56, hs]; omega
        · exact apart_of_not_inRange (Nat.zero_lt_succ _) (hbpos b hb) fun i hi hin ↦
            hblk b hb i hi (vec_low hF hin)
      · intro b hb
        exact apart_of_not_inRange (show 0 < S + 8 by omega) (hbpos b hb) fun i hi hin ↦
          hblk b hb i hi (stack_low hF hin)
      · unfold VecHdr.block
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
  · obtain ⟨r, hr, hin⟩ := hq
    rw [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hin
    exact (hl.lowOk q (vec_low hF hin)).2.1
  · intro l hl' i hi hin
    rw [hrdi] at hin
    exact hy.got l hl' i hi (vec_low hF hin)

/-- **After `grow_one`**: the runtime at some `σ'`, the tasks' `Vec` `h'` of capacity `max (2 cap) 4` holding the old block's
bytes, the rest of the frame as it was, what the loop keeps. The old block may be unmapped: it is the loop's own, of bytes that
the runtime owned or that were unmapped at the entry, so `LoopRt` does not count it. -/
theorem grow_post (hy : THyp fo S m0 F K Z B Q start) {d m2 : MachineData}
    (hl : LoopRt rt S m0 σL dS F K Z B σ h d.dmem) (hrsp : rspOf d = F - 8#64)
    (hrdi : reg d .rdi = slot F 56) (hpost : GrowOnePostFor 32 8 rt S σ h d m2) :
    ∃ σ' h', LoopRt rt S m0 σL dS F K Z B σ' h' m2.dmem ∧ RawVecAt m2.dmem (slot F 56) h' ∧
      h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧
      (∀ o v, o + 8 ≤ 168 → (o + 8 ≤ 56 ∨ 72 ≤ o) → WordAt d.dmem (slot F o) 8 v →
        WordAt m2.dmem (slot F o) 8 v) ∧
      (∀ j v, j + 8 ≤ 32 * h.cap.toNat → WordAt d.dmem (h.ptr + BitVec.ofNat 64 j) 8 v →
        WordAt m2.dmem (h'.ptr + BitVec.ofNat 64 j) 8 v) ∧
      (∀ r, calleeSaved r = true → reg m2 r = reg d r) ∧ m2.df = false := by
  obtain ⟨σ', h', ⟨⟨hsr, hkept⟩, hinv, hla, hso, hown, hgs, hth⟩, hraw, hP, hc63, -, hbl, hbytes, hlv, hmv,
    hno, -, -, hdf⟩ := hpost
  have hF := hy.frame
  rw [hrdi] at hraw hno hso hown
  -- What the growth may change, apart from the tasks' `Vec`, is no `low` and no kept byte.
  have hnotown : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome → ¬ InRegions (h.block 32) q →
      ¬ InRange (slot F 56) 16 q → ¬ σ'.own q := fun q hq hmq hqb hqv ho ↦ by
    rcases hown q ho with h1 | h1 | h1 | h1
    · exact hq h1
    · exact isSome_not_isNone hmq h1
    · exact hqv h1
    · exact hqb h1
  have hscr : ∀ q, scratch d S q → low F S q := fun q hq ↦
    stack_low hF (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  -- A byte of data memory that is neither the runtime's nor the old block's is in no new live block
  -- but the old live blocks.
  have hlive' : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome → ¬ InRegions (h.block 32) q →
      ¬ InLive σ q → ¬ InLive σ' q := fun q ho hm hqb hq ⟨b, hb, hin⟩ ↦ by
    rw [hlv, List.mem_append] at hb
    rcases hb with hb | hb
    · exact not_moved hmv ho hm hqb ⟨b, hb, hin⟩
    · exact hq ⟨b, mem_of_foldl_erase hb, hin⟩
  have hkeepq : ∀ q, K q → ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ InRegions (h.block 32) q := fun q hq ↦
    have h1 := hl.keep q hq
    ⟨h1.2.1, by rw [h1.1]; exact hy.keepMapped q hq, h1.2.2⟩
  -- A byte unmapped at `d` was the runtime's or unmapped at the entry.
  have hnone : ∀ q, (d.dmem.get? q).isNone → σL.own q ∨ (m0.dmem.get? q).isNone := fun q h ↦ by
    refine Classical.or_iff_not_imp_left.mpr fun ho ↦ ?_
    cases e : m0.dmem.get? q with
    | none => rfl
    | some v => exact absurd h (isSome_not_isNone (hl.kept q ho (by rw [e]; rfl)))
  have hfresh' : ∀ q, InRegions (h'.block 32) q → σL.own q ∨ (m0.dmem.get? q).isNone := fun q hq ↦ by
    rcases hmv with e | hh
    · rw [e] at hq; exact hl.freshT q hq
    · obtain ⟨b, hb, hin⟩ := hq
      obtain ⟨-, -, hby⟩ := hh b hb
      rw [addr_of_sub b.1 q]
      rcases (hby _ hin).1 with h1 | h1 | h1
      · exact hl.ownL _ h1
      · exact hnone _ h1
      · exact hl.freshT _ h1
  -- The old block is no block live at the entry (its bytes are fresh, a live block's are not).
  have hnotL : ∀ b ∈ h.block 32, b ∉ σL.live := fun b hb hbL ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have hpos : 0 < 32 * h.cap.toNat := by have := cap_pos h0; omega
    have hin : InRegions (h.block 32) h.ptr := ⟨_, hb, by simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]; omega⟩
    have h00 := hl.laL.1 _ hbL 0 hpos
    have hm := (hl.laL.2.2 _ hbL).1 0 hpos
    rw [add_ofNat_zero] at h00 hm
    rcases hl.freshT _ hin with h1 | h1
    · exact h00 h1
    · exact isSome_not_isNone hm h1
  refine ⟨σ', h', ⟨⟨hinv, hla, hgs⟩, hbl, hc63, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hn hm ↦ hkept q (fun ho ↦ ho.elim (fun ho ↦ ?_) fun hb ↦ ?_) (hl.kept q hn hm), fun q hq ↦ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_, hl.laL,
    fun b hb ↦ ?_, fun q ho ↦ ?_, fun b hb hbL q hq ↦ ?_, hfresh', ?_, fun q hq ↦ (hso q fun hw ↦ ?_).trans
      (hl.same q hq)⟩, hraw, hP, ?_, ?_,
    hsr, hdf⟩
  · obtain ⟨h1, h2, h3⟩ := hl.lowOk q hq
    refine ⟨hkept q (fun h ↦ h.elim h2 h3) h1, fun ho ↦ ?_, not_moved hmv h2 h1 h3⟩
    by_cases hv : InRange (slot F 56) 16 q
    · exact hno q ⟨_, List.mem_singleton_self _, hv⟩ ho
    · exact hnotown q h2 h1 h3 hv ho
  · obtain ⟨h1, h2, h3⟩ := hl.keep q hq
    have hlq := hy.keepLow q hq
    have hmq : (d.dmem.get? q).isSome := by rw [h1]; exact hy.keepMapped q hq
    have hqv : ¬ InRange (slot F 56) 16 q := fun hv ↦ hlq (vec_low hF hv)
    refine ⟨?_, hnotown q h2 hmq h3 hqv, not_moved hmv h2 hmq h3⟩
    rw [← h1]
    refine hso q ?_
    rintro (h4 | h4 | (h4 | h4) | h4)
    · exact h2 h4
    · exact hlq (hscr q h4)
    · exact hqv h4
    · exact h3 h4
    · exact isSome_not_isNone hmq h4
  · exact (hl.ownL q ho).elim hn (isSome_not_isNone hm)
  · exact (hl.freshT q hb).elim hn (isSome_not_isNone hm)
  · obtain ⟨h1, h2, h3⟩ := hl.lowOk q hq
    exact hlive' q h2 h1 h3 (hl.lowLive q hq)
  · obtain ⟨h1, h2, h3⟩ := hkeepq q (hy.zKeep q hq)
    exact hlive' q h1 h2 h3 (hl.zLive q hq)
  · rw [hlv]
    refine List.mem_append_right _ (mem_foldl_erase (hl.bLive b hb) fun hbo ↦ ?_)
    obtain ⟨hpos, hk⟩ := hy.bKeep b hb
    have hk0 := hk 0 hpos
    rw [BitVec.add_zero] at hk0
    exact (hkeepq _ hk0).2.2 ⟨b, hbo, by simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]; omega⟩
  · rw [hlv]
    exact List.mem_append_right _ (mem_foldl_erase (hl.liveL b hb) fun hbo ↦ hnotL b hbo hb)
  · rcases hown q ho with h1 | h1 | h1 | h1
    · exact hl.ownL q h1
    · exact hnone q h1
    · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, h1⟩)
    · exact hl.freshT q h1
  · rw [hlv, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hfresh' q ⟨b, hb, hq⟩
    · exact hl.growL b (mem_of_foldl_erase hb) hbL q hq
  · exact ⟨hth.1.trans hl.threads.1, hth.2.trans hl.threads.2⟩
  · -- What the growth writes is the frame, the stack, the runtime's or fresh.
    rcases hw with h4 | h4 | (h4 | h4) | h4
    · exact hq (.inr (hl.ownL q h4))
    · exact hq (.inl (hscr q h4))
    · exact hq (.inl (vec_low hF h4))
    · exact hq (.inr (hl.freshT q h4))
    · exact hq (.inr (hnone q h4))
  · intro o v ho hv hw
    refine hw.of_agree fun i hi ↦ hso _ ?_
    have hoff := hF.slot_off (o := o) (i := i) (by omega) (by omega)
    have hlq := slot_low hF (o := o) (i := i) (by omega)
    obtain ⟨-, h2, h3⟩ := hl.lowOk _ hlq
    rintro (h4 | h4 | (h4 | h4) | h4)
    · exact h2 h4
    · unfold scratch at h4
      rw [hrsp] at h4
      exact hoff.1 h4
    · exact hoff.2 h4
    · exact h3 h4
    · exact isSome_not_isNone (hw.1 i hi) h4
  · intro j v hj hw
    refine WordAt.moved hw fun i hi ↦ ?_
    have := hbytes (j + i) (by simp [NativeRustcX64.bytesOf]; omega)
    rw [← add_ofNat_add_ofNat] at this
    rw [this, add_ofNat_add_ofNat]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hm := hw.1 i hi
    rw [add_ofNat_add_ofNat] at hm
    cases e : d.dmem.get? (h.ptr + BitVec.ofNat 64 (j + i)) with
    | none => rw [e] at hm; cases hm
    | some x => rfl

end

theorem add_ofNat_ofInt_neg (a : BitVec 64) (n : Nat) : a + BitVec.ofNat 64 n + BitVec.ofInt 64 (-(n : Int)) = a := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.add_zero]

theorem retOk_at [Host] {env : Env} {k i : Nat} {lf : Leaf} (h : lf.stop = .at i) : lf.stop.RetOk env k := by
  rw [h]; trivial

theorem retOk_call [Host] {env : Env} {k i : Nat} {l : Label} {lf : Leaf} (h : lf.stop = .call l i)
    (hr : env.ret = (Host.addrOf (k + i)).toBitVec) : lf.stop.RetOk env k := by
  rw [h]; exact hr

section
variable [Host] {rt : Runtime} {S : Nat} {m0 : MachineData} {σL : RtState} {dS : DataMem} {F : BitVec 64}
  {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat}
  {t : Tbl} {seg : List Directive} {k : Nat} {tls sf : BitVec 64}
  (W : LoopCode t seg)
include W

/-! ## The walks -/


/-- **A part's head**: with no chunks, to the next part or the end; else to its first chunk's head. -/
theorem out_spec (hp : Placed seg k) (hy : THyp t.H S m0 F K Z B Q start)
    {p : Nat} {st : MachineState} (h : TOut t k rt S m0 σL dS F K Z B Q start tls sf p st) :
    Eventually (step1 Host.exe) (fun st' ↦ (if p + 1 = Q.P then TEnd t k rt S m0 σL dS F K Z B Q start tls sf st'
      else TOut t k rt S m0 σL dS F K Z B Q start tls sf (p + 1) st') ∨
      THead t k rt S m0 σL dS F K Z B Q start tls sf p 0 st') st := by
  obtain ⟨hpc, hpP, σ, hv, hl, hfr, hrax, hrbp, hr14, hdone⟩ := h
  obtain ⟨L0, L1, L2, hw, ⟨e0c, e0s, e0p⟩, ⟨e1c, e1s, e1p, e1ax, e1bp, e1rp⟩, e2c, e2s, e2p, e2ax, e2bp, e2off, e2bx,
    e2r14, e2vec, e2end⟩ := W.out
  have hF := hy.frame
  have hf := hy.fit
  have hQ := hy.partsAt hl
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (Q.ent p, 24),
    (Q.rs p + BitVec.ofNat 64 (t.H + 8), 16)] with roRegions := [1, 2] }
  have hnc' : Q.rs p + BitVec.ofNat 64 (t.H + 8) + 8#64 = Q.rs p + BitVec.ofNat 64 (t.H + 16) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
  have hkl : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, PartsBytes t.H Q (a + BitVec.ofNat 64 i)) →
      ∀ i < n, ¬ low F S (a + BitVec.ofNat 64 i) := fun ha i hi ↦
    hy.keepLow _ (hy.keepParts _ (ha i hi))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hl.frameMapped hF, hF.noWrap⟩,
      ⟨mapped24 (hQ.rs p hpP).1 (hQ.op p hpP).1 (hQ.ol p hpP).1, Q.ent_noWrap hf hpP⟩,
      ⟨mapped16 (hQ.cp p hpP).1 (by rw [hnc']; exact (hQ.nc p hpP).1), hf.rs p hpP⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact frame_apart hF (by decide) (hkl fun i hi ↦ .inl ⟨p, hpP, inRange_off0 hi (by decide)⟩)
    · exact frame_apart hF (by decide) (hkl fun i hi ↦ .inr (.inl ⟨p, hpP, inRange_off0 hi (by decide)⟩))
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hb1 : env.base 1 = Q.ent p := rfl
  have hb2 : env.base 2 = Q.rs p + BitVec.ofNat 64 (t.H + 8) := rfl
  have hrs : env.load 1 0 8 = Q.rs p := by
    rw [eval_load (v := (Q.rs p).toNat) (by rw [hb1, add_ofNat_zero]; exact hQ.rs p hpP), ofNat_toNat']
  have hop : env.load 1 8 8 = Q.op p := by
    rw [eval_load (v := (Q.op p).toNat) (by rw [hb1]; exact hQ.op p hpP), ofNat_toNat']
  have hol : env.load 1 16 8 = BitVec.ofNat 64 (Q.ol p) := eval_load (by rw [hb1]; exact hQ.ol p hpP)
  have hcp : env.load 2 0 8 = Q.cp p := by
    rw [eval_load (v := (Q.cp p).toNat) (by rw [hb2, add_ofNat_zero]; exact hQ.cp p hpP), ofNat_toNat']
  have hnc : env.load 2 8 8 = BitVec.ofNat 64 (Q.nc p) :=
    eval_load (by rw [hb2, show BitVec.ofNat 64 8 = 8#64 from rfl, hnc']; exact hQ.nc p hpP)
  have hnc64 : Q.nc p < 2 ^ 64 := lt_of_wordAt (hQ.nc p hpP)
  have hlast : env.load 0 136 8 = Q.ent Q.P := by
    rw [frame_load rfl rfl hfr.last, ofNat_toNat']
  have hm0 : Match env t.outS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hfr.rsp, fb_add8]
    · show reg st.data t.rPart = Q.ent p + BitVec.ofInt 64 0
      rw [hr14, add_ofInt_zero]
    · show env.load 1 0 8 = Q.rs p + BitVec.ofNat 64 (t.H + 8) + BitVec.ofInt 64 (-((t.H + 8 : Nat) : Int))
      rw [hrs, add_ofNat_ofInt_neg]
  have hcz : outZ.eval env = decide (Q.nc p = 0) := by
    simp only [outZ, SBool.eval, Sym.eval]
    rw [hnc]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hnc64 (by decide)
  have hcl : outL.eval env = decide (p + 1 = Q.P) := by
    simp only [outL, SBool.eval, Sym.eval]
    rw [hb1, hlast, Q.ent_succ]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact Q.ent_eq_last hf hpP
  -- After the part's head: the part's word written, the rest of the frame as it was.
  have hfr0 : ∀ {S' : SState} {d : MachineData}, Match env S' d → OutPost t S' →
      LoopRt rt S m0 σL dS F K Z B σ hv d.dmem ∧ TFrame t Q F tls sf hv (Q.idx p 0) (start + Q.rowsBefore p 0) d ∧
        WordAt d.dmem (slot F t.partSlot) 8 (Q.ent p).toNat := by
    intro S' d hm' ⟨hwi, hsp, h32, hno, hno88⟩
    refine ⟨LoopRt.after_frame hy hl hm' hwf hb0 hwi, ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 F),
      hm'.df.trans hfr.df, frame_keep hm' hb0 (by omega) (hno 56 (by simp)) hfr.cap,
      frame_keep hm' hb0 (by omega) (hno 64 (by simp)) hfr.ptr,
      frame_keep hm' hb0 (by omega) (hno 72 (by simp)) hfr.wn,
      frame_keep hm' hb0 (by omega) (hno 16 (by simp)) hfr.wend,
      frame_keep hm' hb0 (by omega) (hno 128 (by simp)) hfr.last,
      frame_keep hm' hb0 (by omega) (hno 8 (by simp)) hfr.wtls,
      frame_keep hm' hb0 (by omega) (hno 80 (by simp)) hfr.wsf, hfr.le,
      fun hk ↦ frame_keep hm' hb0 (by omega) (hno88 hk) (hfr.wpp hk),
      frame_keep hm' hb0 (by omega) (hno 152 (by simp)) hfr.wP⟩, ?_⟩
    have := frame_write hm' hb0 (o := t.partSlot) (partSlot_le t) h32
    rwa [show (Sym.ptr 1 0).eval env = Q.ent p from add_ofInt_zero _] at this
  refine walk_then hp hw hwf ⟨retOk_at e0s, retOk_at e1s, retOk_at e2s,
    trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- An empty part, the last.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e0c] at hcs
    rw [e0s] at hpc'
    obtain ⟨hc1, hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcl] at hc1
    rw [hcz] at hc2
    have hlst : p + 1 = Q.P := of_decide_eq_true hc1
    have h0 : Q.nc p = 0 := of_decide_eq_true hc2
    obtain ⟨hl', hfr', -⟩ := hfr0 hm' e0p
    refine .done _ (.inl ?_)
    simp only [hlst, ↓reduceIte]
    refine ⟨rfl, σ, hv, hl', ?_, ?_⟩
    · rw [← hlst, ← Q.idx_last, ← Q.rowsBefore_last, h0]
      exact hfr'
    · rw [← hlst]
      refine DoneAt.next_part ?_
      rw [h0]
      exact doneAt_after_frame hy hdone hl hfr.le hm' hwf hb0 e0p.1
  · -- An empty part, not the last.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e1c] at hcs
    rw [e1s] at hpc'
    obtain ⟨hc1, hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcl] at hc1
    rw [hcz] at hc2
    have hlst : ¬ p + 1 = Q.P := of_decide_eq_false hc1
    have h0 : Q.nc p = 0 := of_decide_eq_true hc2
    obtain ⟨hl', hfr', -⟩ := hfr0 hm' e1p
    refine .done _ (.inl ?_)
    simp only [hlst, ↓reduceIte]
    refine ⟨rfl, by omega, σ, hv, hl', ?_, (hm'.regs .rax _ e1ax).trans hrax, ?_, ?_, ?_⟩
    · rw [← Q.idx_last, ← Q.rowsBefore_last, h0]
      exact hfr'
    · rw [← Q.idx_last, h0]
      exact (hm'.regs .rbp _ e1bp).trans hrbp
    · exact (hm'.regs t.rPart (.ptr 1 24) e1rp).trans (Q.ent_succ p)
    · refine DoneAt.next_part ?_
      rw [h0]
      exact doneAt_after_frame hy hdone hl hfr.le hm' hwf hb0 e1p.1
  · -- A part with chunks.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e2c] at hcs
    rw [e2s] at hpc'
    obtain ⟨hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcz] at hc2
    have h0 : Q.nc p ≠ 0 := of_decide_eq_false hc2
    obtain ⟨hl', hfr', hpart⟩ := hfr0 hm' e2p
    have hidx : 32 * Q.idx p 0 + 24 < 2 ^ 64 := by
      have := Q.idx_lt hpP (Nat.pos_of_ne_zero h0)
      have := hf.tasks
      omega
    refine .done _ (.inr ⟨rfl, hpP, Nat.pos_of_ne_zero h0, σ, hv, hl', hfr', ⟨
      (hm'.regs .rax _ e2ax).trans hrax, (hm'.regs .rbp _ e2bp).trans hrbp, ?_,
      (hm'.regs .rbx _ e2bx).trans hop, (hm'.regs .r14 _ e2r14).trans hol, ?_, ?_, hpart⟩, ?_⟩)
    · refine (hm'.regs t.rOff _ e2off).trans ?_
      simp only [offSym, Sym.eval]
      rw [show env.regs .rbp = _ from hrbp]
      exact r15_eq hidx
    · refine (hm'.regs t.rVec _ e2vec).trans ?_
      show env.load 2 0 8 = _
      rw [hcp]
      simp [Parts.vec]
    · refine (hm'.regs t.rEnd _ e2end).trans ?_
      simp only [endSym, Sym.eval]
      rw [hcp, hnc, show (2 : Nat) = 2 from rfl, mul_apply, add_ofNat_apply, mul_apply, add_apply]
      unfold Parts.vec
      congr 2
      omega
    · exact doneAt_after_frame hy hdone hl hfr.le hm' hwf hb0 e2p.1
/-- **The chunks' head**: with room in the tasks' `Vec`, to the body; full, through `grow_one` (or to
one of its stops) to the body with the `Vec` grown. -/
theorem head_spec {Stp : MachineState → Prop} [AllocEnds Stp] (hp : Placed seg k) (hy : THyp t.H S m0 F K Z B Q start)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) {p c : Nat} {st : MachineState}
    (h : THead t k rt S m0 σL dS F K Z B Q start tls sf p c st) :
    Eventually (step1 Host.exe) (fun st' ↦ TBody t k rt S m0 σL dS F K Z B Q start tls sf p c st' ∨ Stp st') st := by
  obtain ⟨hpc, hpP, hcn, σ, hv, hl, hfr, hrg, hdone⟩ := h
  obtain ⟨L0, L1, hw, ⟨e0c, e0s, e0m, e0sp, e0r⟩, e1c, e1s, e1w, e1sp, e1di, e1no, e1r⟩ := W.head
  obtain ⟨P0, hwp, p0s, p0m, p0sp, p0ax, p0r⟩ := W.post
  have hF := hy.frame
  have hps := (partSlot_le t)
  set n := Q.idx p c with hn
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + t.iPost)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hl.frameMapped hF, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hm0 : Match env frameS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hfr.rsp, fb_add8]
  have hcap64 := lt_of_wordAt hfr.cap
  have hn64 : n < 2 ^ 64 := by have := hfr.le; omega
  have hc : headC.eval env = !decide (n = hv.cap.toNat) := by
    simp only [headC, SBool.eval, Sym.eval]
    rw [show env.regs .rbp = _ from hrg.rbp, frame_load rfl rfl hfr.cap, eq_apply hn64 hcap64]
  refine walk_then hp hw hwf.toWFRo ⟨retOk_at e0s, retOk_call e1s rfl, trivial⟩ hpc hm0
    ⟨?_, ?_, trivial⟩
  · -- Room for the task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e0c] at hcs
    rw [e0s] at hpc'
    obtain ⟨hc1, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have hne : n ≠ hv.cap.toNat := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf e0m
    exact .done _ (.inl ⟨rfl, hpP, hcn, σ, hv, hdm ▸ hl,
      hfr.of_same hdm ((hm'.regs .rsp _ e0sp).trans (fb_add8 F)) hm'.df,
      hrg.of_same hdm fun r hr ↦ hm'.regs r (.reg r) (e0r r hr), hdm ▸ hdone, by have := hfr.le; omega⟩)
  · -- Full: `grow_one`.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hst⟩
    rw [e1c] at hcs
    rw [e1s] at hst
    obtain ⟨hc1, -⟩ := hcs
    obtain ⟨hpc', hret⟩ := hst
    rw [hc] at hc1
    have he : n = hv.cap.toNat := by simpa using hc1
    have hl1 : LoopRt rt S m0 σL dS F K Z B σ hv d.dmem := LoopRt.after_frame hy hl hm' hwf.toWFRo hb0 e1w
    have hrsp1 : rspOf d = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) e1sp).trans (add_ofInt_zero _)
    have hrdi1 : reg d .rdi = slot F 56 := (hm'.regs .rdi (.ptr 0 64) e1di).trans (fb_add64 F)
    have hdf1 : d.df = false := hm'.df.trans hfr.df
    have hcap1 := frame_keep hm' hb0 (o := 56) (by omega) (e1no 56 (by simp)) hfr.cap
    have hptr1 := frame_keep hm' hb0 (o := 64) (by omega) (e1no 64 (by simp)) hfr.ptr
    have hwn1 := frame_keep hm' hb0 (o := 72) (by omega) (e1no 72 (by simp)) hfr.wn
    have hwend1 := frame_keep hm' hb0 (o := 16) (by omega) (e1no 16 (by simp)) hfr.wend
    have hlast1 := frame_keep hm' hb0 (o := 128) (by omega) (e1no 128 (by simp)) hfr.last
    have htls1 := frame_keep hm' hb0 (o := 8) (by omega) (e1no 8 (by simp)) hfr.wtls
    have hsf1 := frame_keep hm' hb0 (o := 80) (by omega) (e1no 80 (by simp)) hfr.wsf
    have hpp1 := fun hk ↦ frame_keep hm' hb0 (o := 88) (by omega) (e1no 88 (by simp)) (hfr.wpp hk)
    have hP1 := frame_keep hm' hb0 (o := 152) (by omega) (e1no 152 (by simp)) hfr.wP
    have hpart1 := frame_keep hm' hb0 (o := t.partSlot) hps (e1no t.partSlot (by simp)) hrg.part
    have hdone1 : DoneAt d.dmem hv.ptr Q start p c :=
      doneAt_after_frame hy hdone hl hfr.le hm' hwf.toWFRo hb0 e1w
    have hk1 : ∀ r ∈ t.loopRegs.tail, reg d r = reg st.data r := fun r hr ↦ hm'.regs r (.reg r) (e1r r hr)
    have hpre := grow_pre hy hl1 hrsp1 hrdi1 hdf1 hcap1 hptr1
    have hpc1 : pc = Kraken.label! eventGrowOneSym := hpc'
    subst hpc1
    have hfit : ProverX64V3Clmul.Runtime.GrowFits 32 hv := by
      have h1 := Q.idx_lt hpP hcn
      have h2 := hy.fit.tasks
      unfold ProverX64V3Clmul.Runtime.GrowFits
      omega
    refine Eventually.bind (hgrow σ hv d hpre hfit) fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
    · obtain ⟨σ', h', hl2, hraw, hcap', hfw, hmw, hsv, hdf2⟩ := grow_post hy hl1 hrsp1 hrdi1 hpost
      have hrsp2' : reg st2.data .rsp = F := by
        show rspOf st2.data = F
        rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
      have hcs : ∀ r ∈ t.loopRegs.tail, reg st2.data r = reg st.data r :=
        fun r hr ↦ (hsv r (loopRegs_saved t r hr)).trans (hk1 r hr)
      have hptr2 : WordAt st2.data.dmem (slot F 64) 8 h'.ptr.toNat := by
        have := hraw.2
        rwa [show slot F 56 + 8#64 = slot F 64 by
          unfold slot; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]] at this
      let env2 : Env := Env.ofMachine st2.data [(F - 8#64, 176)]
      have hwf2 : env2.WF := Env.wf_of ⟨⟨hl2.frameMapped hF, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
      have hm2 : Match env2 frameS st2.data := by
        refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
        show reg st2.data .rsp = F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      refine walk_then hp hwp hwf2.toWFRo ⟨retOk_at p0s, trivial⟩ (hpc2.trans hret) hm2
        ⟨?_, trivial⟩
      rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
      rw [p0s] at hpc3
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 p0m
      have hle' : n < h'.cap.toNat := by rw [hcap']; omega
      have hr3 : ∀ r ∈ t.loopRegs.tail, reg d3 r = reg st.data r := fun r hr ↦
        (hm3.regs r (.reg r) (p0r r hr)).trans (hcs r hr)
      refine .done _ (.inl ⟨rfl, hpP, hcn, σ', h', hdm ▸ hl2, ⟨(hm3.regs .rsp _ p0sp).trans (fb_add8 F),
        hm3.df.trans hdf2, hdm ▸ hraw.1, hdm ▸ hptr2, hdm ▸ hfw 72 _ (by omega) (by omega) hwn1,
        hdm ▸ hfw 16 _ (by omega) (by omega) hwend1, hdm ▸ hfw 128 _ (by omega) (by omega) hlast1,
        hdm ▸ hfw 8 _ (by omega) (by omega) htls1, hdm ▸ hfw 80 _ (by omega) (by omega) hsf1,
        Nat.le_of_lt hle', fun hk ↦ hdm ▸ hfw 88 _ (by omega) (by omega) (hpp1 hk),
        hdm ▸ hfw 152 _ (by omega) (by omega) hP1⟩, ⟨?_, (hr3 .rbp (by simp [Tbl.loopRegs])).trans hrg.rbp,
        (hr3 t.rOff (by simp [Tbl.loopRegs])).trans hrg.off, (hr3 .rbx (by simp [Tbl.loopRegs])).trans hrg.rbx,
        (hr3 .r14 (by simp [Tbl.loopRegs])).trans hrg.r14, (hr3 t.rVec (by simp [Tbl.loopRegs])).trans hrg.vec,
        (hr3 t.rEnd (by simp [Tbl.loopRegs])).trans hrg.cend,
        hdm ▸ hfw t.partSlot _ (by omega) (partSlot_out t) hpart1⟩, ?_, hle'⟩)
      · refine (hm3.regs .rax (.load 0 72 8) p0ax).trans ?_
        show env2.load 0 72 8 = _
        rw [frame_load (o := 64) rfl rfl hptr2, ofNat_toNat']
      · rw [hdm]
        intro p' c' hc hb
        have hlt := Q.idx_lt_of_before hc hb
        obtain ⟨w0, w8, w16, w24⟩ := hdone1 p' c' hc hb
        exact ⟨hmw _ _ (by omega) w0, hmw _ _ (by omega) w8, hmw _ _ (by omega) w16,
          hmw _ _ (by omega) w24⟩
    · exact .done _ (.inr hstop)

/-- **A chunk's body**: the task written; to the next chunk's head, or after the part's last chunk to the next part or the
end. -/
theorem body_spec (hp : Placed seg k) (hy : THyp t.H S m0 F K Z B Q start)
    {p c : Nat} {st : MachineState} (h : TBody t k rt S m0 σL dS F K Z B Q start tls sf p c st) :
    Eventually (step1 Host.exe) (fun st' ↦ if c + 1 = Q.nc p then
      (if p + 1 = Q.P then TEnd t k rt S m0 σL dS F K Z B Q start tls sf st' else TOut t k rt S m0 σL dS F K Z B Q start tls sf (p + 1) st')
      else THead t k rt S m0 σL dS F K Z B Q start tls sf p (c + 1) st') st := by
  obtain ⟨hpc, hpP, hcn, σ, hv, hl, hfr, hrg, hdone, hncap⟩ := h
  obtain ⟨L0, L1, L2, hw, ⟨e0c, e0s, e0p⟩, ⟨e1c, e1s, e1p, e1ax, e1bp, e1rp⟩, e2c, e2s, e2p, e2ax, e2bp, e2off, e2bx,
    e2r14, e2vec, e2end⟩ := W.body
  have hF := hy.frame
  have hf := hy.fit
  have hQ := hy.partsAt hl
  set n := Q.idx p c with hn
  obtain ⟨hsm, hsnw, hsT, hbnw⟩ := block_slot hl.live hncap
  have hcap := hl.cap
  -- The slot's bytes are in the block.
  have hsb : ∀ i < 32, InRegions (hv.block 32) (hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact entry_inBlock hncap hi hcap
  have hsl : ∀ i < 32, ¬ low F S (hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 i) :=
    fun i hi hlw ↦ (hl.lowOk _ hlw).2.2 (hsb i hi)
  have hvk : ∀ i < 8, K (Q.vec p c + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦
    hy.keepParts _ (.inr (.inr ⟨p, hpP, c, hcn, inRange_off0 hi (by decide)⟩))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (hv.ptr + BitVec.ofNat 64 (32 * n), 32),
    (Q.vec p c + 16#64, 8)] with roRegions := [2] }
  have hvnw : NoWrap (Q.vec p c + 16#64) 8 := by
    have hn : 0 < Q.nc p := Nat.lt_of_le_of_lt (Nat.zero_le _) hcn
    have := hf.vec p hpP
    have e := Q.vec_toNat hf hpP (Nat.le_of_lt hcn)
    unfold NoWrap at this ⊢
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat _ _ (by omega)]
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hl.frameMapped hF, hF.noWrap⟩, ⟨hsm, hsnw⟩,
      ⟨(hQ.cl p hpP c hcn).1, hvnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) hsl
      · exact frame_apart hF (by decide) fun i hi ↦ hy.keepLow _ (hvk i hi)
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) hsl)
      · refine apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_
        refine (hl.keep _ (hvk i hi)).2.2 ?_
        rw [addr_of_sub (hv.ptr + BitVec.ofNat 64 (32 * n)) (Q.vec p c + 16#64 + BitVec.ofNat 64 i)]
        exact hsb _ hin
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hb1r : env.regions[1]? = some (hv.ptr + BitVec.ofNat 64 (32 * n), 32) := rfl
  have hb2 : env.base 2 = Q.vec p c + 16#64 := rfl
  have hnlt := Q.idx_lt hpP hcn
  have hn32 : 32 * n + 32 ≤ 32 * hv.cap.toNat := by omega
  have hrows : start + Q.rowsBefore p (c + 1) < 2 ^ 64 := by
    have := Q.rowsBefore_succ_le hpP hcn
    have := hf.rows
    omega
  have hrs : Q.rowsBefore p (c + 1) = Q.rowsBefore p c + Q.cl p c := Q.rowsBefore_succ p c
  have hcl : env.load 2 0 8 = BitVec.ofNat 64 (Q.cl p c) :=
    eval_load (by rw [hb2, add_ofNat_zero]; exact hQ.cl p hpP c hcn)
  have hend : env.load 0 24 8 = BitVec.ofNat 64 (start + Q.rowsBefore p c) := frame_load rfl rfl hfr.wend
  have hpart : env.load 0 (t.partSlot + 8) 8 = Q.ent p := by rw [frame_load rfl rfl hrg.part, ofNat_toNat']
  have hlast : env.load 0 136 8 = Q.ent Q.P := by rw [frame_load rfl rfl hfr.last, ofNat_toNat']
  have hol64 : Q.ol p < 2 ^ 64 := lt_of_wordAt (hQ.ol p hpP)
  have hvec : (Sym.ptr 2 (-16)).eval env = Q.vec p c := by
    show Q.vec p c + 16#64 + BitVec.ofInt 64 (-16) = _
    rw [BitVec.add_assoc, show 16#64 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env t.bodyS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hfr.rsp, fb_add8]
    · show reg st.data t.rVec = Q.vec p c + 16#64 + BitVec.ofInt 64 (-16)
      rw [hrg.vec]
      exact hvec.symm
    · show BinOp.apply .add .W64 (env.regs .rax) (env.regs t.rOff) =
        hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofInt 64 24
      rw [show env.regs .rax = _ from hrg.rax, show env.regs t.rOff = _ from hrg.off, add_apply,
        show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, add_ofNat_add_ofNat]
  have hcA : (bodyA t).eval env = decide (c + 1 = Q.nc p) := by
    simp only [bodyA, SBool.eval, Sym.eval]
    rw [hb2, Q.vec_succ, show env.regs t.rEnd = _ from hrg.cend]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      have hn : 0 < Q.nc p := Nat.lt_of_le_of_lt (Nat.zero_le _) hcn
      rw [Q.vec_toNat hf hpP (by omega), Q.vec_toNat hf hpP (Nat.le_refl _)] at this
      omega
    · intro e
      rw [e]
  have hcB : (bodyB t).eval env = decide (p + 1 = Q.P) := by
    simp only [bodyB, SBool.eval, Sym.eval]
    rw [hpart, hlast, add_apply, BitVec.add_comm, show BitVec.ofNat 64 24 = BitVec.ofInt 64 24 by decide,
      Q.ent_succ]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact Q.ent_eq_last hf hpP
  -- After the body: the task written, `end` and the count advanced.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → BodyPost t S' →
      LoopRt rt S m0 σL dS F K Z B σ hv d.dmem ∧
        TFrame t Q F tls sf hv (Q.idx p (c + 1)) (start + Q.rowsBefore p (c + 1)) d ∧
        DoneAt d.dmem hv.ptr Q start p (c + 1) ∧ WordAt d.dmem (slot F t.partSlot) 8 (Q.ent p).toNat := by
    intro S' d hm' ⟨hwi, hsp, h24, h80, hno, h0, h8, h16, h24'⟩
    have hag : ∀ q, ¬ low F S q → ¬ InRegions (hv.block 32) q → d.dmem.get? q = st.data.dmem.get? q :=
      fun q hq hqb ↦ get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb'
          cases hb'
          exact hq (low_of_frame hF hin)
        · rw [hb1r] at hb'
          cases hb'
          refine hqb ?_
          rw [addr_of_sub (hv.ptr + BitVec.ofNat 64 (32 * n)) q]
          exact hsb _ hin
    have hw1 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 32 → (∀ i < 8, findWrite 1 (o + i) S'.mem = some (v, i)) →
        WordAt d.dmem (hv.ptr + BitVec.ofNat 64 (32 * n + o)) 8 (v.eval env).toNat := fun ho hw ↦ by
      have := hm'.bytesAt_write hb1r ho hw
      rw [add_ofNat_add_ofNat] at this
      exact wordAt_of_bytesAt this
    have hentry : EntryAt d.dmem hv.ptr Q start p c := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hw1 (o := 0) (by omega) h0
        rwa [Nat.add_zero, hvec] at this
      · have := hw1 (o := 8) (by omega) h8
        rwa [show (Sym.reg .rbx).eval env = Q.op p from hrg.rbx] at this
      · have := hw1 (o := 16) (by omega) h16
        rwa [show (Sym.reg .r14).eval env = BitVec.ofNat 64 (Q.ol p) from hrg.r14, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hol64] at this
      · have := hw1 (o := 24) (by omega) h24'
        rwa [show (Sym.load 0 24 8).eval env = _ from hend, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at this
    have hdone' : DoneAt d.dmem hv.ptr Q start p c :=
      hdone.of_agree fun p' c' hc hbf j hj ↦ by
        have hlt := Q.idx_lt_of_before hc hbf
        have hin := entry_inBlock (h := hv) (show Q.idx p' c' < hv.cap.toNat by omega) hj hcap
        refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin' ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb'
          cases hb'
          exact (hl.lowOk _ (low_of_frame hF hin')).2.2 hin
        · rw [hb1r] at hb'
          cases hb'
          rw [Sym.inRange_iff hsnw, hsT, toNat_add_ofNat _ _ (by unfold NoWrap at hbnw; omega)] at hin'
          omega
    refine ⟨hl.of_agree (hm'.kept_ro hwf) hy.got hy.keepLow hag, ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 F),
      hm'.df.trans hfr.df, frame_keep hm' hb0 (by omega) (hno 56 (by simp)) hfr.cap,
      frame_keep hm' hb0 (by omega) (hno 64 (by simp)) hfr.ptr, ?_, ?_,
      frame_keep hm' hb0 (by omega) (hno 128 (by simp)) hfr.last,
      frame_keep hm' hb0 (by omega) (hno 8 (by simp)) hfr.wtls,
      frame_keep hm' hb0 (by omega) (hno 80 (by simp)) hfr.wsf, by rw [Q.idx_succ]; omega,
      fun hk ↦ frame_keep hm' hb0 (by omega) (hno 88 (by simp)) (hfr.wpp hk),
      frame_keep hm' hb0 (by omega) (hno 152 (by simp)) hfr.wP⟩,
      hdone'.next_chunk hentry, frame_keep hm' hb0 (partSlot_le t) (hno t.partSlot (by simp)) hrg.part⟩
    · have := frame_write hm' hb0 (o := 72) (by omega) h80
      rwa [show (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval env = BitVec.ofNat 64 (n + 1) by
        simp only [Sym.eval]; rw [show env.regs .rbp = _ from hrg.rbp, add_ofNat_apply],
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Q.idx_succ] at this
    · have := frame_write hm' hb0 (o := 16) (by omega) h24
      rwa [show (Sym.bin .add .W64 (.load 2 0 8) (.load 0 24 8)).eval env =
          BitVec.ofNat 64 (start + Q.rowsBefore p (c + 1)) by
        simp only [Sym.eval]; rw [hcl, hend, add_ofNat_apply, hrs]; congr 1; omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrows] at this
  have hrbp' : (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval env = BitVec.ofNat 64 (Q.idx p (c + 1)) := by
    simp only [Sym.eval]
    rw [show env.regs .rbp = _ from hrg.rbp, add_ofNat_apply, Q.idx_succ]
  have hr14' : (Sym.bin .add .W64 (.lit 24) (.load 0 (t.partSlot + 8) 8)).eval env = Q.ent (p + 1) := by
    simp only [Sym.eval]
    rw [hpart, add_apply, BitVec.add_comm, show BitVec.ofNat 64 24 = BitVec.ofInt 64 24 by decide, Q.ent_succ]
  refine walk_then hp hw hwf ⟨retOk_at e0s, retOk_at e1s, retOk_at e2s,
    trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- The part's last chunk, the last part.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e0c] at hcs
    rw [e0s] at hpc'
    obtain ⟨hc1, hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hlst : p + 1 = Q.P := of_decide_eq_true hc1
    have hcl' : c + 1 = Q.nc p := of_decide_eq_true hc2
    obtain ⟨hl', hfr', hd', -⟩ := post hm' e0p
    refine .done _ ?_
    simp only [hlst, hcl', ↓reduceIte]
    refine ⟨rfl, σ, hv, hl', ?_, ?_⟩
    · rw [← hlst, ← Q.idx_last, ← Q.rowsBefore_last, ← hcl']
      exact hfr'
    · rw [← hlst]
      refine DoneAt.next_part ?_
      rw [← hcl']
      exact hd'
  · -- The part's last chunk, another part.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e1c] at hcs
    rw [e1s] at hpc'
    obtain ⟨hc1, hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hlst : ¬ p + 1 = Q.P := of_decide_eq_false hc1
    have hcl' : c + 1 = Q.nc p := of_decide_eq_true hc2
    obtain ⟨hl', hfr', hd', -⟩ := post hm' e1p
    refine .done _ ?_
    simp only [hlst, hcl', ↓reduceIte]
    refine ⟨rfl, by omega, σ, hv, hl', ?_, (hm'.regs .rax _ e1ax).trans hrg.rax, ?_,
      (hm'.regs t.rPart _ e1rp).trans hr14', ?_⟩
    · rw [← Q.idx_last, ← Q.rowsBefore_last, ← hcl']
      exact hfr'
    · rw [← Q.idx_last, ← hcl']
      exact (hm'.regs .rbp _ e1bp).trans hrbp'
    · refine DoneAt.next_part ?_
      rw [← hcl']
      exact hd'
  · -- Another chunk.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [e2c] at hcs
    rw [e2s] at hpc'
    obtain ⟨hc2, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc2
    have hcl' : ¬ c + 1 = Q.nc p := of_decide_eq_false hc2
    obtain ⟨hl', hfr', hd', hpart'⟩ := post hm' e2p
    refine .done _ ?_
    simp only [hcl', ↓reduceIte]
    refine ⟨rfl, hpP, by omega, σ, hv, hl', hfr', ⟨(hm'.regs .rax _ e2ax).trans hrg.rax,
      (hm'.regs .rbp _ e2bp).trans hrbp', ?_, (hm'.regs .rbx _ e2bx).trans hrg.rbx,
      (hm'.regs .r14 _ e2r14).trans hrg.r14, ?_, (hm'.regs t.rEnd _ e2end).trans hrg.cend, hpart'⟩, hd'⟩
    · refine (hm'.regs t.rOff _ e2off).trans ?_
      simp only [Sym.eval]
      rw [show env.regs t.rOff = _ from hrg.off, add_ofNat_apply, Q.idx_succ]
      congr 1
      omega
    · refine (hm'.regs t.rVec _ e2vec).trans ?_
      show env.base 2 + BitVec.ofInt 64 8 = _
      rw [hb2, Q.vec_succ]

/-! ## The loops -/

/-- **The chunks' loop** of part `p`, from chunk `c`: to the next part, or the end, or a stop. -/
theorem chunk_loop {Stp : MachineState → Prop} [AllocEnds Stp] (hp : Placed seg k) (hy : THyp t.H S m0 F K Z B Q start)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) {p : Nat} :
    ∀ j c, Q.nc p - c = j → ∀ st, THead t k rt S m0 σL dS F K Z B Q start tls sf p c st →
      Eventually (step1 Host.exe) (fun st' ↦ (if p + 1 = Q.P then TEnd t k rt S m0 σL dS F K Z B Q start tls sf st'
        else TOut t k rt S m0 σL dS F K Z B Q start tls sf (p + 1) st') ∨ Stp st') st := by
  intro j
  induction j with
  | zero => intro c hj st h; exact absurd h.2.2.1 (by omega)
  | succ j ih =>
    intro c hj st h
    refine Eventually.bind (head_spec (Stp := Stp) W hp hy hgrow h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · refine Eventually.bind (body_spec W hp hy h1) fun st2 h2 ↦ ?_
      by_cases hc : c + 1 = Q.nc p
      · simp only [hc, ↓reduceIte] at h2
        exact .done _ (.inl h2)
      · simp only [hc, ↓reduceIte] at h2
        exact ih (c + 1) (by omega) st2 h2
    · exact .done _ (.inr h1)

/-- **The parts' loop**, from part `p`: to the end, or a stop. -/
theorem part_loop {Stp : MachineState → Prop} [AllocEnds Stp] (hp : Placed seg k) (hy : THyp t.H S m0 F K Z B Q start)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) :
    ∀ j p, Q.P - p = j → ∀ st, TOut t k rt S m0 σL dS F K Z B Q start tls sf p st →
      Eventually (step1 Host.exe) (fun st' ↦ TEnd t k rt S m0 σL dS F K Z B Q start tls sf st' ∨ Stp st') st := by
  intro j
  induction j with
  | zero => intro p hj st h; exact absurd h.2.1 (by omega)
  | succ j ih =>
    intro p hj st h
    have next : ∀ st', (if p + 1 = Q.P then TEnd t k rt S m0 σL dS F K Z B Q start tls sf st'
        else TOut t k rt S m0 σL dS F K Z B Q start tls sf (p + 1) st') →
        Eventually (step1 Host.exe) (fun st' ↦ TEnd t k rt S m0 σL dS F K Z B Q start tls sf st' ∨ Stp st') st' :=
      fun st' h' ↦ by
        by_cases hl : p + 1 = Q.P
        · simp only [hl, ↓reduceIte] at h'
          exact .done _ (.inl h')
        · simp only [hl, ↓reduceIte] at h'
          exact ih (p + 1) (by omega) st' h'
    refine Eventually.bind (out_spec W hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact next st1 h1
    · refine Eventually.bind (chunk_loop (Stp := Stp) W hp hy hgrow _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact next st2 h2
      · exact .done _ (.inr h2)

end

/-! ## The `XOR` table's, from the body's first cut -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

omit [Host] in
/-- The saved registers and the return address are above the frame's words, off what the loop changes. -/
theorem PSaved.of_same {F : BitVec 64} {d d' : DataMem} (h : PSaved F m d)
    (hs : ∀ q, upper F q → d'.get? q = d.get? q) : PSaved F m d' := by
  have hb : ∀ {o i : Nat}, 168 ≤ o → o + i < 224 → d'.get? (slot F o + BitVec.ofNat 64 i) = d.get? (slot F o + BitVec.ofNat 64 i) := by
    intro o i ho hi
    refine hs _ ?_
    unfold upper slot
    rw [add_ofNat_add_ofNat, show o + i = 168 + (o + i - 168) by omega, ← add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  have hw : ∀ {o v : Nat}, 168 ≤ o → o + 8 ≤ 224 → WordAt d (slot F o) 8 v → WordAt d' (slot F o) 8 v :=
    fun ho h8 hv ↦ hv.of_agree fun i hi ↦ hb ho (by omega)
  exact ⟨hw (by decide) (by decide) h.rbx, hw (by decide) (by decide) h.r12, hw (by decide) (by decide) h.r13,
    hw (by decide) (by decide) h.r14, hw (by decide) (by decide) h.r15, hw (by decide) (by decide) h.rbp,
    fun i hi ↦ (hb (by decide) (by omega)).trans (h.ret i hi)⟩

/-- **`RowSet::append`'s `XOR` tasks** (x86-64): from the body's first cut (`AtStart`), for a call with `AppendCallPre`, the
pinned code, placed at `K0`, reaches the end of the `XOR` table's tasks' loop with the tasks of all the parts' chunks
(`AtTasksEnd`), or an allocation failure's entry (`Stp`: `grow_one`'s allocation fails).

`hgrow` is the contract of the `grow_one` that the loop calls; `GrowOneCopies.event_spec` proves it from the placement
of the pinned copy and `finish_grow`'s contract at `Sf` bytes of stack, `Sf + 48 ≤ S`; `FinishGrow.fg_spec` proves that one from
its placement and `malloc`'s and `realloc`'s contracts at `Sr` bytes, `Sr + 80 ≤ Sf`. So `S` must be at least `Sr + 128`. -/
theorem append_tasks {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : AtStart K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtTasksEnd K0 rt S C m st' ∨ Stp st') st := by
  obtain ⟨hcut, hsv, -, -, hso⟩ := hs
  -- The saved registers at the loop's end: their bytes are none that the loop changes.
  have fin : ∀ st', TEnd .xor (K0 + b0Offset) rt S m C.σ st.data.dmem C.F ((C.ghost m.dmem).Kd .xor)
      ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) (C.Q .xor) (C.start .xor) (tls0 C.F m) C.sf st' →
      AtTasksEnd K0 rt S C m st' := fun st' ht ↦ by
    refine ⟨_, hso, ht, hsv.of_same fun q hq ↦ ?_⟩
    obtain ⟨-, σ, hv, hl, -⟩ := ht
    have hscr := h.upper_scr hq
    refine hl.same q fun hw ↦ hw.elim (fun hlw ↦ ?_) fun hw ↦ hw.elim (h.pre.2.2.2.1 q hscr) fun hn ↦
      isSome_not_isNone (BarFix.mapped h.pre.1.2.2 hscr) hn
    have h1 := (upper_nums h.frameHi hq).1
    have h2 := (low_nums h.frameFit hlw).2
    omega
  rcases hcut with hcut | hcut
  · exact (part_loop (Stp := Stp) xor_loopCode (xorTSeg_placed hcode) ((append_call_pre h).thyp .xor) hgrow _ 0 rfl st hcut).mono
      fun st' h' ↦ h'.imp_left (fin st')
  · exact .done _ (.inl (fin st hcut))

/-- With two threads or more, what the pool's contract needs of the way from the entry holds at the loop's end. -/
theorem AtTasksEnd.way {st : MachineState} (h : AtTasksEnd K0 rt S C m st) (hc : AppendCallSite rt S Sw Sd C m)
    (hT : 2 ≤ C.T) : ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, hso, ⟨-, σ, hv, hl, -⟩, -⟩ := h
  exact ⟨σ, hl.way hc hT hso⟩

end

end

#guard_axioms part_loop
#guard_axioms append_tasks
#guard_axioms AtTasksEnd.way

end ProverX64V3Clmul.Trace.Append.Body
