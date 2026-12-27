module

public import ProverX64V3Clmul.Trace.Append.Body.XLoop

/-!
# The `XOR` table's job and its invariant, at the head of its publication (x86-64)

The job the `XOR` table's dispatch hands its tasks (`xLayout`): the environment at `F + 96`, its chain through the frame (the
tasks' `Vec` at `F + 56`, `dst`'s at `F + 104`), the tasks' buffer `hv.ptr`, task `t` the chunk `Q.task t` of its part, from row
`Q.tpos start t`, `dst` at `dp`, the table's chunks at `cp`, the parts' sources, the rows' bytes. The tasks are the parts'
chunks in order (`Parts.task`, `Parts.tlen`, `Parts.tpos`).

`tabCtx`: for a `.drow` table `tb` (`XOR`, `MUL`), the job `tLayout tb` meets the inline loop's context (`XCtx`) from the job's
facts in the state (`JobSt`). `XHead.ctx`: at the `XOR` table's head's end (`XHead`), for a call with `AppendCallPre`, the job's
invariant holds (`AppendInv`, as `XCtx` takes it with the frame's facts): `tabCtx` on `XHead.jobSt`. Every fact is the state's or
the entry's:

- the frame's words (`TFrame`, `XWords`), the tasks (`DoneAt`) and `dst`'s pointers (`DstOk.copied`) are the state's;
- the sources (each chunk's `Vec`'s words, its rows, its part's offsets, each row's pc below its part's offsets' count) are the
  entry's (`AppendCallPre.srcW`, `parts`, `rows`): their bytes are in the parts' blocks, live and none the runtime's, the stack's,
  the `RowSet`'s, the old chunks' buffer's or `IN_TASK`, so the run kept them (`EntrySince`);
- the rows are in the table's chunks, live blocks (`AState.chunks`); a chunk holds none of the bytes the job reads: not the frame's
  (in no live block), not `dst`'s (`DstOk.noChunk`), not the tasks' or the parts' (an old chunk is a block of the entry, other
  than theirs; a new one was not live before the resize).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

/-! ## The tasks, in order -/

namespace Parts

variable (Q : Parts)

/-- Every task below part `p`'s is some chunk's. -/
theorem idx_surj {t : Nat} : ∀ {p : Nat}, t < Q.chunksBefore p → ∃ p' c', p' < p ∧ c' < Q.nc p' ∧ Q.idx p' c' = t
  | 0, h => by simp [chunksBefore] at h
  | p + 1, h => by
    rw [chunksBefore_succ] at h
    by_cases h' : t < Q.chunksBefore p
    · obtain ⟨p', c', h1, h2, h3⟩ := idx_surj h'
      exact ⟨p', c', by omega, h2, h3⟩
    · exact ⟨p, t - Q.chunksBefore p, by omega, by omega, by unfold idx; omega⟩

/-- Two chunks' tasks are different. -/
theorem idx_inj {p c p' c' : Nat} (hc : c < Q.nc p) (hc' : c' < Q.nc p') (h : Q.idx p c = Q.idx p' c') :
    p = p' ∧ c = c' := by
  rcases Nat.lt_trichotomy p p' with hp | rfl | hp
  · exact absurd h (Nat.ne_of_lt (Q.idx_lt_of_before hc (.inl hp)))
  · unfold idx at h
    exact ⟨rfl, by omega⟩
  · exact absurd h (Nat.ne_of_gt (Q.idx_lt_of_before hc' (.inl hp)))

/-- A chunk's task is below the tasks' count. -/
theorem idx_lt_count {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.idx p c < Q.idx Q.P 0 :=
  Q.idx_lt_of_before hc (.inl hp)

end Parts

end

@[expose] public section

namespace Parts

variable (Q : Parts)

open Classical in
/-- Task `t`'s part and chunk. -/
noncomputable def task (t : Nat) : Nat × Nat :=
  if h : ∃ pc : Nat × Nat, pc.1 < Q.P ∧ pc.2 < Q.nc pc.1 ∧ Q.idx pc.1 pc.2 = t then Classical.choose h else (0, 0)

/-- Task `t`'s rows, none past the last task. -/
noncomputable def tlen (t : Nat) : Nat :=
  if t < Q.idx Q.P 0 then Q.cl (Q.task t).1 (Q.task t).2 else 0

/-- Task `t`'s first row, from `start`. -/
noncomputable def tpos (start t : Nat) : Nat := start + ((List.range t).map Q.tlen).sum

end Parts

end

public section

namespace Parts

variable (Q : Parts)

theorem task_idx {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.task (Q.idx p c) = (p, c) := by
  have h : ∃ pc : Nat × Nat, pc.1 < Q.P ∧ pc.2 < Q.nc pc.1 ∧ Q.idx pc.1 pc.2 = Q.idx p c := ⟨(p, c), hp, hc, rfl⟩
  unfold task
  split
  · next h' =>
    obtain ⟨-, h2, h3⟩ := Classical.choose_spec h'
    obtain ⟨e1, e2⟩ := Q.idx_inj h2 hc h3
    exact Prod.ext e1 e2
  · next h' => exact absurd h h'

/-- A task below the tasks' count is a chunk's. -/
theorem task_of_lt {t : Nat} (ht : t < Q.idx Q.P 0) :
    ∃ p c, p < Q.P ∧ c < Q.nc p ∧ t = Q.idx p c ∧ Q.task t = (p, c) := by
  obtain ⟨p, c, hp, hc, rfl⟩ := Q.idx_surj (show t < Q.chunksBefore Q.P from ht)
  exact ⟨p, c, hp, hc, rfl, Q.task_idx hp hc⟩

theorem tlen_idx {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.tlen (Q.idx p c) = Q.cl p c := by
  unfold tlen
  simp only [Q.idx_lt_count hp hc, ↓reduceIte, Q.task_idx hp hc]

theorem tpos_consecutive (start : Nat) : Consecutive (Q.tpos start) Q.tlen := fun t ↦ by
  unfold tpos
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem tpos_chunk (start : Nat) {p : Nat} (hp : p < Q.P) (h0 : Q.tpos start (Q.idx p 0) = start + Q.rowsBefore p 0) :
    ∀ c ≤ Q.nc p, Q.tpos start (Q.idx p c) = start + Q.rowsBefore p c
  | 0, _ => h0
  | c + 1, hc => by
    rw [Q.idx_succ, Q.tpos_consecutive start, tpos_chunk start hp h0 c (by omega), Q.tlen_idx hp (by omega),
      Q.rowsBefore_succ]
    omega

/-- **A chunk's task starts at its rows**: `tpos` agrees with `rowsBefore`. -/
theorem tpos_idx0 (start : Nat) : ∀ p ≤ Q.P, Q.tpos start (Q.idx p 0) = start + Q.rowsBefore p 0
  | 0, _ => by simp [tpos, idx, chunksBefore, rowsBefore]
  | p + 1, hp => by
    rw [← Q.idx_last, ← Q.rowsBefore_last]
    exact Q.tpos_chunk start (by omega) (tpos_idx0 start p (by omega)) _ (Nat.le_refl _)

theorem tpos_idx (start : Nat) {p c : Nat} (hp : p < Q.P) (hc : c ≤ Q.nc p) :
    Q.tpos start (Q.idx p c) = start + Q.rowsBefore p c :=
  Q.tpos_chunk start hp (Q.tpos_idx0 start p (Nat.le_of_lt hp)) c hc

theorem tpos_zero (start : Nat) : Q.tpos start 0 = start := by simp [tpos]

end Parts

end

namespace Body

open NativeRustcX64.Sym ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- **What an inline loop takes**, for rows of kind `k`, memory `m0`'s: the job's layout `L` and its invariant
(`AppendInv k`, its environment at `F + 96`), the tasks' ranges consecutive, the frame data memory, not wrapping around,
16-aligned, its spill bytes (`F + 32` to `F + 56`) none of the job's bytes. `XCtx` is its `.drow` form. -/
structure KCtx (k : RowKind) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv k L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  align : F.toNat % 16 = 0
  spillJ : ∀ q, InRange (slot F 32) 24 q → ¬ L.J k q

/-- **Table `tb`'s job**, for the caller's values `C`, the tasks' `Vec` `hv`, `dst` at `dp`, the table's chunks `cp`: the
environment at `F + 96`, `F + 136`, the tasks' `Vec` at `F + 56` and `dst`'s at `F + 104`; task `t` the chunk `Q.task t` of its
part, from row `Q.tpos start t`; the table's `chunksOf E` chunks. -/
noncomputable def tLayout (tb : Tbl) (C : CallG) (hv : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64) : AppendLayout where
  data := slot C.F 96
  e := slot C.F 136
  tv := slot C.F 56
  dv := slot C.F 104
  tp := hv.ptr
  dp := dp
  cv t := (C.Q tb).vec ((C.Q tb).task t).1 ((C.Q tb).task t).2
  n := (C.Q tb).idx (C.Q tb).P 0
  pos := (C.Q tb).tpos (C.start tb)
  len := (C.Q tb).tlen
  src t := C.src tb ((C.Q tb).task t).1 ((C.Q tb).task t).2
  offs t := C.op ((C.Q tb).task t).1
  m t := C.ol ((C.Q tb).task t).1
  chunks := chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)
  chunkPtr := cp
  bytes := C.bytes tb

/-- **The `XOR` table's job** (`tLayout .xor`). -/
noncomputable abbrev xLayout (C : CallG) (hv : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64) : AppendLayout :=
  tLayout .xor C hv dp cp

end

public section

theorem inRange_of_add {a q : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (hon : o + n ≤ N)
    (hN : N ≤ 2 ^ 64) : InRange a N q := by
  unfold InRange at h ⊢
  have e : q - a = q - (a + BitVec.ofNat 64 o) + BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem inRange_le {a q : BitVec 64} {n N : Nat} (h : InRange a n q) (hle : n ≤ N) : InRange a N q :=
  Nat.lt_of_lt_of_le h hle

/-- A byte of the frame's words from `F + 56` to `F + 152` is not in the spill slot, `F + 32` to `F + 56`. -/
theorem frame_spill_apart {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h1 : InRange (slot F 56) 96 q)
    (h2 : InRange (slot F 32) 24 q) : False := by
  have hh := hF.hi
  have e56 := hF.slot_toNat (o := 56) (by omega)
  have e32 := hF.slot_toNat (o := 32) (by omega)
  rw [Sym.inRange_iff (by omega)] at h1 h2
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **What the inline loop's context takes of table `tb`'s job**, the runtime at `σ`, the machine `md`: the live blocks apart and
mapped; the frame's bytes (`low`) mapped and in no live block; the parts' blocks' bytes as at the entry, live; the tasks' `Vec`
`hv` (its length, its capacity's bound, its words at `F + 64`, `F + 72`, its entries, its live block); the table's chunks `cp`
live; the job's words; `dst` (live, off the chunks, the chunks' pointers); no byte of a chunk in the tasks' block or a parts'
block. -/
structure JobSt (S : Nat) (C : CallG) (m : MachineData) (tb : Tbl) (hv : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64)
    (σ : RtState) (md : MachineData) : Prop where
  la : LiveApart σ md.dmem
  lowOk : ∀ q, low C.F S q → (md.dmem.get? q).isSome ∧ ¬ InLive σ q
  parts : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ q
  le : (C.Q tb).idx (C.Q tb).P 0 ≤ hv.cap.toNat
  cap : 32 * hv.cap.toNat < 2 ^ 63
  ptr : WordAt md.dmem (slot C.F 64) 8 hv.ptr.toNat
  wn : WordAt md.dmem (slot C.F 72) 8 ((C.Q tb).idx (C.Q tb).P 0)
  tasks : DoneAt md.dmem hv.ptr (C.Q tb) (C.start tb) (C.Q tb).P 0
  tlive : BlocksLive σ md.dmem (hv.block 32)
  chunks : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), (cp c, tb.cb) ∈ σ.live
  words : XWords C.F (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) dp md.dmem
  dlive : 0 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) →
    (dp, 8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ∈ σ.live
  dnoChunk : ∀ q, InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q →
    ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), ¬ InRange (cp c) tb.cb q
  dcopied : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0),
    WordAt md.dmem (dp + BitVec.ofNat 64 (8 * c)) 8 (cp c).toNat
  rowOff : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), ∀ q, InRange (cp c) tb.cb q →
    ¬ InRegions (hv.block 32) q ∧ ∀ b ∈ C.Bp, ¬ InRange b.1 b.2 q

/-- **Table `tb`'s job's invariant**, its rows of kind `k` (a row's pc and `bytecode_read` inside it): for a call with
`AppendCallPre`, the job `tLayout tb` meets an inline loop's context (`KCtx k`: `AppendInv` and the frame's facts) in the memory
of `md`, from the job's facts there (`JobSt`). -/
theorem tabCtxK {tb : Tbl} {k : RowKind} (hk : tb.kind = k) (hpcO : k.pcOff + 4 ≤ k.size) (hbrO : k.brOff + 4 ≤ k.size)
    (h : AppendCallPre rt S Sw Sd C m) {hv : VecHdr} {dp : BitVec 64} {cp : Nat → BitVec 64} {σ' : RtState}
    {md : MachineData} (J : JobSt S C m tb hv dp cp σ' md) : KCtx k (tLayout tb C hv dp cp) C.F md := by
  have hF : FrameFit S C.F := h.frameFit
  have hla : LiveApart σ' md.dmem := J.la
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hn : (C.Q tb).idx (C.Q tb).P 0 ≤ hv.cap.toNat := J.le
  have hcap := J.cap
  have hEn : C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0 < 2 ^ 62 := h.rowsLt tb
  have ecb : tb.cb = k.size * 16384 := by unfold Tbl.cb; rw [hk, Nat.mul_comm]
  have srcB' : ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp, InBlock b (C.src tb p c) (k.size * C.cl tb p c) := by
    rw [← hk]; exact h.srcB tb
  have rows' : ∀ p < C.P, ∀ c < C.nc tb p, ∀ j < C.cl tb p c,
      SrcRow k (C.Q tb) (C.start tb) (C.src tb) (C.bytes tb) m.dmem p c j := by
    rw [← hk]; exact h.rows tb
  -- The parts' blocks, live at the entry.
  have hlive0 : ∀ b ∈ C.sfBlks ++ C.Bp, b ∈ C.σ.live := fun b hb ↦ (h.live b hb).1
  -- A byte of a parts' block: as at the entry, live at `σ'`.
  have hBp : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ' q := J.parts
  -- Bytes in a parts' block.
  have hIn : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ C.Bp, InBlock b a n) → ∀ {q}, InRange a n q →
      ∃ b ∈ C.Bp, InRange b.1 b.2 q := fun ⟨b, hb, hi⟩ _ hq ↦
    ⟨b, hb, inBlock_inRange hi (hla0.2.2 b (hlive0 b (List.mem_append_right _ hb))).2.1 hq⟩
  have hBlt : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ C.Bp, InBlock b a n) → n < 2 ^ 64 ∧ NoWrap a n :=
    fun ⟨b, hb, hi⟩ ↦ have hm := hla0.2.2 b (hlive0 b (List.mem_append_right _ hb))
      ⟨hi.lt hm.2.1 hm.2.2.1, hi.noWrap hm.2.1⟩
  have hBk : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ C.Bp, InBlock b a n) → ∀ {o : Nat}, o < n →
      md.dmem.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := fun {_ _} hb {_} ho ↦ by
    obtain ⟨b, hbB, hq⟩ := hIn hb (inRange_off0 ho (hBlt hb).1)
    exact (hBp b hbB _ hq).1
  have hBm : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ C.Bp, InBlock b a n) → Mapped md.dmem a n := fun hb i hi ↦ by
    obtain ⟨b, hbB, hi'⟩ := hb
    rw [hBk ⟨b, hbB, hi'⟩ hi]
    exact (hi'.mapped (hla0.2.2 b (hlive0 b (List.mem_append_right _ hbB))).1) i hi
  -- The tasks, each its chunk's.
  have hent : ∀ {t : Nat}, t < (C.Q tb).idx (C.Q tb).P 0 →
      ∃ p c, p < C.P ∧ c < C.nc tb p ∧ t = (C.Q tb).idx p c ∧ (C.Q tb).task t = (p, c) :=
    fun ht ↦ (C.Q tb).task_of_lt ht
  -- The chunks: live blocks at `σ'`; the rows in them.
  have hchunk : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0),
      (cp c, k.size * 16384) ∈ σ'.live := fun c hc ↦ ecb ▸ J.chunks c hc
  have hposn : (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) =
      C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0 := (C.Q tb).tpos_idx0 _ _ (Nat.le_refl _)
  have hrowc : ∀ i, i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) →
      i / 16384 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := fun i hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hrowIn : ∀ i, i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) → ∀ q,
      rowReg k cp i q → InRange (cp (i / 16384)) tb.cb q ∧ InLive σ' q := fun i hi q hq ↦ by
    have hc := hchunk _ (hrowc i hi)
    have hw := (hla.2.2 _ hc).2.1
    have hin := inBlock_inRange (row_inBlock k cp i hw) hw hq
    exact ⟨ecb ▸ hin, ⟨_, hc, hin⟩⟩
  -- What the job reads: the frame's words, `dst`'s, the tasks' or the parts'.
  have hcap0 : ∀ {t : Nat}, t < (C.Q tb).idx (C.Q tb).P 0 → hv.cap ≠ 0 := fun ht e ↦ by
    rw [e] at hn; simp at hn; omega
  have htask : ∀ {t o : Nat}, t < (C.Q tb).idx (C.Q tb).P 0 → o + 8 ≤ 32 → ∀ {q},
      InRange (hv.ptr + BitVec.ofNat 64 (32 * t + o)) 8 q → InRegions (hv.block 32) q := fun {t o} ht ho {q} hq ↦
    ⟨(hv.ptr, 32 * hv.cap.toNat), by simp only [VecHdr.block, hcap0 ht, ↓reduceIte, List.mem_singleton],
      inRange_of_add hq (by omega) (by omega)⟩
  have hfw : ∀ {o : Nat}, o + 8 ≤ 96 → ∀ {q}, InRange (slot C.F 56 + BitVec.ofNat 64 o) 8 q →
      InRange (slot C.F 56) 96 q := fun ho _ hq ↦ inRange_of_add hq ho (by decide)
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  have hsl : ∀ o o', o' + 56 = o → slot C.F o = slot C.F 56 + BitVec.ofNat 64 o' := fun o o' e ↦ by
    unfold slot
    rw [add_ofNat_add_ofNat, ← e, Nat.add_comm]
  have hdl : 0 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) →
      (dp, 8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ∈ σ'.live := J.dlive
  have hdst : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), ∀ {q},
      InRange (dp + BitVec.ofNat 64 (8 * c)) 8 q →
      InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q := fun c hc _ hq ↦
    inRange_of_add hq (by omega) (by have := (hla.2.2 _ (hdl (by omega))).2.2.2.1; omega)
  have hReads : ∀ q, (tLayout tb C hv dp cp).Reads k q → InRange (slot C.F 56) 96 q ∨
      InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∨
      InRegions (hv.block 32) q ∨ ∃ b ∈ C.Bp, InRange b.1 b.2 q := by
    intro q hq
    rcases hq with ⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩
    · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
      · refine .inl (hfw (o := 40) (by omega) ?_)
        rw [← hsl 96 40 rfl]; exact hqa
      · refine .inl (hfw (o := 80) (by omega) ?_)
        rw [← hsl 136 80 rfl]; exact hqa
      · refine .inl (hfw (o := 88) (by omega) ?_)
        rw [← hsl 144 88 rfl]
        have : slot C.F 136 + 8#64 = slot C.F 144 := by unfold slot; bv_omega
        rw [← this]; exact hqa
      · exact .inl (hfw (o := 8) (by omega) hqa)
      · exact .inl (hfw (o := 16) (by omega) hqa)
      · refine .inl (hfw (o := 56) (by omega) ?_)
        have : slot C.F 104 + 8#64 = slot C.F 56 + BitVec.ofNat 64 56 := by unfold slot; bv_omega
        rw [← this]; exact hqa
      · refine .inl (hfw (o := 64) (by omega) ?_)
        have : slot C.F 104 + 16#64 = slot C.F 56 + BitVec.ofNat 64 64 := by unfold slot; bv_omega
        rw [← this]; exact hqa
      · exact .inr (.inl (hdst c hc hqa))
      · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · refine .inr (.inr (.inl (htask (o := 0) ht (by omega) ?_)))
          rw [Nat.add_zero]; exact hqa
        · refine .inr (.inr (.inl (htask (o := 8) ht (by omega) ?_)))
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c) + 8#64) 8 q := hqa
          rwa [e8, add_ofNat_add_ofNat] at hqa'
        · refine .inr (.inr (.inl (htask (o := 16) ht (by omega) ?_)))
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c) + 16#64) 8 q := hqa
          rwa [e16, add_ofNat_add_ofNat] at hqa'
        · refine .inr (.inr (.inl (htask (o := 24) ht (by omega) ?_)))
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c) + 24#64) 8 q := hqa
          rwa [e24, add_ofNat_add_ofNat] at hqa'
        · have hqa' : InRange ((C.Q tb).vec p c + 8#64) 8 q := by
            simp only [tLayout, htk] at hqa
            exact hqa
          exact .inr (.inr (.inr (hIn (h.vecB tb p hp c hc) (inRange_le hqa' (by omega)))))
        · have hqa' : InRange ((C.Q tb).vec p c + 16#64) 8 q := by
            simp only [tLayout, htk] at hqa
            exact hqa
          rw [show (C.Q tb).vec p c + 16#64 = (C.Q tb).vec p c + 8#64 + BitVec.ofNat 64 8 by bv_omega] at hqa'
          exact .inr (.inr (.inr (hIn (h.vecB tb p hp c hc) (inRange_of_add hqa' (by omega) (by omega)))))
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      have hq' : InRange (C.src tb p c) (k.size * C.cl tb p c) q := by
        simp only [tLayout, htk, (C.Q tb).tlen_idx hp hc] at hq
        exact hq
      exact .inr (.inr (.inr (hIn (srcB' p hp c hc) hq')))
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      have hq' : InRange (C.op p) (4 * C.ol p) q := by
        simp only [tLayout, htk] at hq
        exact hq
      exact .inr (.inr (.inr (hIn (h.offsB tb p hp c hc) hq')))
  -- The environment.
  have henv : AppendEnvAt k (tLayout tb C hv dp cp) md.dmem := by
    refine
      { data := J.words.data
        tasks := J.words.tasks
        dst := by
          show WordAt md.dmem (slot C.F 136 + 8#64) 8 (slot C.F 104).toNat
          rw [show slot C.F 136 + 8#64 = slot C.F 144 by unfold slot; bv_omega]
          exact J.words.dst
        tasksBuf := by
          show WordAt md.dmem (slot C.F 56 + 8#64) 8 hv.ptr.toNat
          rw [show slot C.F 56 + 8#64 = slot C.F 64 by unfold slot; bv_omega]
          exact J.ptr
        tasksLen := by
          show WordAt md.dmem (slot C.F 56 + 16#64) 8 ((C.Q tb).idx (C.Q tb).P 0)
          rw [show slot C.F 56 + 16#64 = slot C.F 72 by unfold slot; bv_omega]
          exact J.wn
        dstBuf := by
          show WordAt md.dmem (slot C.F 104 + 8#64) 8 dp.toNat
          rw [show slot C.F 104 + 8#64 = slot C.F 112 by unfold slot; bv_omega]
          exact J.words.dptr
        dstLen := by
          show WordAt md.dmem (slot C.F 104 + 16#64) 8 (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))
          rw [show slot C.F 104 + 16#64 = slot C.F 120 by unfold slot; bv_omega]
          exact J.words.dlen
        chunk := fun c hc ↦ J.dcopied c hc
        taskChunk := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨w, -, -, -⟩ := J.tasks p c hc (.inl hp)
          simp only [tLayout, AppendLayout.te, htk]
          exact w
        taskOffs := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, w, -, -⟩ := J.tasks p c hc (.inl hp)
          simp only [tLayout, AppendLayout.te, htk]
          rw [e8, add_ofNat_add_ofNat]
          exact w
        taskM := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, -, w, -⟩ := J.tasks p c hc (.inl hp)
          simp only [tLayout, AppendLayout.te, htk]
          rw [e16, add_ofNat_add_ofNat]
          exact w
        taskPos := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, -⟩ := hent ht
          obtain ⟨-, -, -, w⟩ := J.tasks p c hc (.inl hp)
          simp only [tLayout, AppendLayout.te]
          rw [e24, add_ofNat_add_ofNat, (C.Q tb).tpos_idx _ hp (Nat.le_of_lt hc)]
          exact w
        srcBuf := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [tLayout, htk]
          exact (h.srcW tb p hp c hc).of_agree fun i hi ↦ hBk (o := i) (h.vecB tb p hp c hc) (by omega)
        srcLen := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [tLayout, htk, (C.Q tb).tlen_idx hp hc]
          have hw := (h.parts tb).cl p hp c hc
          rw [show (C.Q tb).vec p c + 16#64 = (C.Q tb).vec p c + 8#64 + BitVec.ofNat 64 8 by bv_omega] at hw ⊢
          refine hw.of_agree fun i hi ↦ ?_
          rw [add_ofNat_add_ofNat]
          exact hBk (o := 8 + i) (h.vecB tb p hp c hc) (by omega)
        rows := fun t ht j hj' ↦ ?_ }
    obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    have hj2 : j < C.cl tb p c := by
      simp only [tLayout, (C.Q tb).tlen_idx hp hc] at hj'
      exact hj'
    obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := rows' p hp c hc j hj2
    have hsrw : ∀ {o : Nat}, o < k.size →
        md.dmem.get? (C.src tb p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 o) =
          m.dmem.get? (C.src tb p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 o) := fun {o} ho ↦ by
      rw [add_ofNat_add_ofNat]
      exact hBk (o := k.size * j + o) (srcB' p hp c hc)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj2))
    simp only [tLayout, AppendLayout.srcRow, htk]
    rw [(C.Q tb).tpos_idx _ hp (Nat.le_of_lt hc)]
    refine ⟨pc, br, off, hpc.of_agree fun i hi ↦ ?_, hbr.of_agree fun i hi ↦ ?_, hlt, hoff.of_agree fun i hi ↦ ?_,
      fun b hb2 ↦ ?_⟩
    · rw [add_ofNat_add_ofNat (C.src tb p c + BitVec.ofNat 64 (k.size * j))]
      exact hsrw (o := k.pcOff + i) (by omega)
    · rw [add_ofNat_add_ofNat (C.src tb p c + BitVec.ofNat 64 (k.size * j))]
      exact hsrw (o := k.brOff + i) (by omega)
    · show md.dmem.get? (C.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i) =
        m.dmem.get? (C.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i)
      have hlt' : pc < C.ol p := hlt
      rw [add_ofNat_add_ofNat]
      exact hBk (o := 4 * pc + i) (h.offsB tb p hp c hc) (by show 4 * pc + i < 4 * C.ol p; omega)
    · rw [hb b hb2, hsrw hb2]
  -- No byte the job reads is a row's.
  have hnotrow : ∀ q, (tLayout tb C hv dp cp).Reads k q → ∀ i, i < (C.Q tb).tpos (C.start tb)
      ((C.Q tb).idx (C.Q tb).P 0) → ¬ rowReg k cp i q := by
    intro q hq i hi hr
    obtain ⟨hin, hlive⟩ := hrowIn i hi q hr
    have hc := hrowc i hi
    rcases hReads q hq with h1 | h1 | h1 | ⟨b, hb, h1⟩
    · exact (J.lowOk q (slot_range_low hF (by omega) h1)).2 hlive
    · exact J.dnoChunk q h1 _ hc hin
    · exact (J.rowOff _ hc q hin).1 h1
    · exact (J.rowOff _ hc q hin).2 b hb h1
  have hfit : ∀ {o n : Nat}, o + n ≤ 168 → NoWrap (slot C.F o) n := fun {o n} h' ↦ by
    unfold NoWrap
    rw [hF.slot_toNat (by omega)]
    have := hF.hi
    omega
  refine ⟨(C.Q tb).tpos_consecutive _, ⟨henv, fun i _ hi ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    ⟨hfit (by omega), hfit (by omega), ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun c hc ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun i _ hi ↦ ?_, fun i _ hi ↦ hrowc i hi, ?_⟩, fun q hq i _ hi ↦ hnotrow q hq i hi⟩,
    rfl, fun i hi ↦ (J.lowOk _ (frame_low hF hi)).1, hF.noWrap, h.align, fun q hq hJ ↦ ?_⟩
  · have hc := hchunk _ (hrowc i hi)
    exact (row_inBlock k cp i (hla.2.2 _ hc).2.1).mapped (hla.2.2 _ hc).1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tLayout, htk, (C.Q tb).tlen_idx hp hc]
    exact hBm (srcB' p hp c hc)
  · obtain ⟨p, c, hp, hc, rfl, -⟩ := hent ht
    simp only [tLayout, (C.Q tb).tlen_idx hp hc]
    exact (hBlt (srcB' p hp c hc)).1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tLayout, htk]
    exact (hBlt (h.offsB tb p hp c hc)).1
  · show NoWrap (slot C.F 56 + 8#64) 16
    rw [show slot C.F 56 + 8#64 = slot C.F 64 by unfold slot; bv_omega]
    exact hfit (by omega)
  · show NoWrap (slot C.F 104 + 8#64) 16
    rw [show slot C.F 104 + 8#64 = slot C.F 112 by unfold slot; bv_omega]
    exact hfit (by omega)
  · exact (block_slot J.tlive (show t < hv.cap.toNat by have : t < (C.Q tb).idx (C.Q tb).P 0 := ht; omega)).2.1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tLayout, htk]
    exact (hBlt (h.vecB tb p hp c hc)).2
  · have hc' : c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := hc
    have hw : NoWrap dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) :=
      (hla.2.2 _ (hdl (by omega))).2.1
    unfold NoWrap at hw ⊢
    show (dp + BitVec.ofNat 64 (8 * c)).toNat + 8 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tLayout, htk, (C.Q tb).tlen_idx hp hc]
    exact (hBlt (srcB' p hp c hc)).2
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tLayout, htk]
    exact (hBlt (h.offsB tb p hp c hc)).2
  · have hc := hchunk _ (hrowc i hi)
    exact (row_inBlock k cp i (hla.2.2 _ hc).2.1).noWrap (hla.2.2 _ hc).2.1
  · show (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) < 2 ^ 64
    rw [hposn]
    omega
  · -- The spill slot: frame bytes, in no live block, none of the frame's words.
    have hlow := slot_range_low hF (o := 32) (n := 24) (by omega) hq
    have hnl := (J.lowOk q hlow).2
    rcases hJ with hR | ⟨i, _, hi, hr⟩
    · rcases hReads q hR with h1 | h1 | h1 | ⟨b, hb, h1⟩
      · exact frame_spill_apart hF h1 hq
      · have hC : 0 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := by
          have : (q - dp).toNat < _ := h1
          omega
        exact hnl ⟨_, hdl hC, h1⟩
      · exact hnl (inLive_of_block J.tlive h1)
      · exact hnl (hBp b hb q h1).2
    · exact hnl (hrowIn i hi q hr).2


/-- **Table `tb`'s job's invariant**, for a `.drow` table: the inline loop's context (`XCtx`), `tabCtxK` for `.drow`. -/
theorem tabCtx {tb : Tbl} (hk : tb.kind = .drow) (h : AppendCallPre rt S Sw Sd C m) {hv : VecHdr} {dp : BitVec 64}
    {cp : Nat → BitVec 64} {σ' : RtState} {md : MachineData} (J : JobSt S C m tb hv dp cp σ' md) :
    XCtx (tLayout tb C hv dp cp) C.F md :=
  have K := tabCtxK hk (by decide) (by decide) h J
  ⟨K.hc, K.inv, K.data, K.frameMapped, K.frameNw, K.align, K.spillJ⟩

/-- **The `XOR` table's job's facts at the head's end** (`JobSt .xor`): the head's state's (`XHead`) and the entry's. -/
theorem XHead.jobSt {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md : MachineData} (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    JobSt S C m .xor hv dp cp σ' md := by
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  -- The blocks of the `RowSet` and of the parts, live at the entry.
  have hlive0 : ∀ b ∈ C.sfBlks ++ C.Bp, b ∈ C.σ.live := fun b hb ↦ (h.live b hb).1
  have hsfX : ∀ b ∈ C.sfBlk .xor, b ∈ C.sfBlks := fun b hb ↦ List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], hb⟩
  have hbufX : ∀ b ∈ (C.hc0 .xor).block 24, b ∈ C.sfBlk .xor := fun b hb ↦ List.mem_append_left _ hb
  have hchX : ∀ c < C.c0 .xor, (C.cp0 .xor c, Tbl.xor.cb) ∈ C.sfBlk .xor := fun c hc ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  have hK : ∀ b ∈ C.sfBlk .xor, ∀ q, InRange b.1 b.2 q → (C.ghost m.dmem).Kd .xor q :=
    fun b hb q hq ↦ ⟨.xor, Nat.le_refl _, .inr (.inl ⟨b, List.mem_append_left _ hb, hq⟩)⟩
  -- A byte of a parts' block: as at the entry, live at `σ'`.
  have hBp : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ' q := by
    intro b hb q hq
    have hl0 := hlive0 b (List.mem_append_right _ hb)
    have hq0 : InLive C.σ q := ⟨b, hl0, hq⟩
    refine ⟨hE.same q (hq0.mapped hla0) (hq0.not_own hla0) (fun hs ↦ h.stackLive q hs hq0)
      (fun hh ↦ (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.1 hq0)
      (fun ⟨b', hb', hq'⟩ ↦ inRange_live_apart hla0 hl0 (hlive0 b' (List.mem_append_left _ (hsfX b' (hbufX b' hb'))))
        (fun e ↦ h.bpOther b hb (e ▸ hsfX b' (hbufX b' hb'))) hq hq')
      (fun hi ↦ (h.fixed q (.inl (.inr (.inr (.inl hi))))).2.2.1 hq0), ⟨b, ?_, hq⟩⟩
    rw [r.call.live]
    exact r.rsz.blk b (r.loop.liveL b hl0) fun hb' ↦ h.bpOther b hb (hsfX b (hbufX b hb'))
  refine ⟨r.rs.rt.2.1, fun q hq ↦ ⟨(r.rs.lowOk q hq).1, (r.rs.lowOk q hq).2.2⟩, hBp, r.frame.le, r.loop.cap, r.frame.ptr,
    r.frame.wn, r.tasks, r.tlive, fun c hc ↦ by rw [r.call.live]; exact r.rsz.chunks c hc, r.words, r.dst.live,
    r.dst.noChunk, r.dst.copied, fun c hc q hin ↦ ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩⟩
  · by_cases hc0 : c < C.c0 .xor
    · have e : cp c = C.cp0 .xor c := r.rsz.old _ hc0
      rw [e] at hin
      exact (r.loop.keep q (hK _ (hchX _ hc0) q hin)).2.2 h1
    · obtain ⟨b', hb', hq'⟩ := r.rsz.new _ (by show C.c0 .xor ≤ _; omega) hc q hin (inLive_of_block r.loop.live h1)
      exact (r.loop.keep q (hK b' (hbufX b' hb') q hq')).2.2 h1
  · have hl0 := hlive0 b (List.mem_append_right _ hb)
    by_cases hc0 : c < C.c0 .xor
    · have e : cp c = C.cp0 .xor c := r.rsz.old _ hc0
      rw [e] at hin
      have hmem := hsfX _ (hchX _ hc0)
      exact inRange_live_apart hla0 hl0 (hlive0 _ (List.mem_append_left _ hmem))
        (fun e ↦ h.bpOther b hb (e ▸ hmem)) h1 hin
    · obtain ⟨b', hb', hq'⟩ := r.rsz.new _ (by show C.c0 .xor ≤ _; omega) hc q hin ⟨b, r.loop.liveL b hl0, h1⟩
      have hmem := hsfX b' (hbufX b' hb')
      exact inRange_live_apart hla0 hl0 (hlive0 _ (List.mem_append_left _ hmem))
        (fun e ↦ h.bpOther b hb (e ▸ hmem)) h1 hq'

/-- **The `XOR` table's job's invariant at the head's end**: for a call with `AppendCallPre`, the job `xLayout` meets the inline
loop's context (`XCtx`: `AppendInv` and the frame's facts) in the head's memory (`tabCtx` on `XHead.jobSt`). -/
theorem XHead.ctx {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md : MachineData} (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    XCtx (xLayout C hv dp cp) C.F md :=
  tabCtx rfl h (r.jobSt h)

/-- **The job's rows are in live blocks** at the head's end: the table's chunks. -/
theorem XHead.rowLive {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) {i : Nat}
    (hi : i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0)) {q : BitVec 64}
    (hq : rowReg .drow cp i q) : InLive σ' q := by
  have hla : LiveApart σ' md.dmem := r.rs.rt.2.1
  have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
  have hc : i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := by
    rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
    exact r.rsz.chunks _ hc
  have hw := (hla.2.2 _ hl).2.1
  exact ⟨_, hl, inBlock_inRange (row_inBlock .drow cp i hw) hw hq⟩

/-- **`IN_TASK` at the head's end**: in no live block (it was in none at the entry, and a block live since is made of bytes the
runtime owned, unmapped bytes or the old chunks' buffer's), and not in the spill slot (it is off the stack). -/
theorem XHead.itOff {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md : MachineData} (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : InRange C.it 1 q) : ¬ InLive σ' q ∧ ¬ InRange (slot C.F 32) 24 q := by
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hfx := h.fixed q (.inl (.inr (.inr (.inl hq))))
  refine ⟨fun ⟨b, hb, hin⟩ ↦ ?_, fun hs ↦ hfx.2.2.2.1 (h.low_scr (slot_range_low h.frameFit (by omega) hs))⟩
  by_cases hb0 : b ∈ C.σ.live
  · exact hfx.2.2.1 ⟨b, hb0, hin⟩
  · rcases hE.grow b hb hb0 q hin with ho | hn | ⟨b', hb', hin'⟩
    · exact hfx.2.1 ho
    · exact isSome_not_isNone hfx.1 hn
    · have hmem : b' ∈ C.sfBlks := List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], List.mem_append_left _ hb'⟩
      exact hfx.2.2.1 ⟨b', (h.live b' (List.mem_append_left _ hmem)).1, hin'⟩

/-- **`IN_TASK` through the inline loop**: memory that is the head's with rows written, outside the spill slot, holds `IN_TASK`
as the head's memory `m0` does. -/
theorem XHead.itKept {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {m0 : MachineData} (h : AppendCallPre rt S Sw Sd C m)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0) {t : Nat} {d : DataMem}
    (hm : MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 t 0 m0.dmem) d) {q : BitVec 64}
    (hq : InRange C.it 1 q) : d.get? q = m0.dmem.get? q := by
  obtain ⟨hl, hs⟩ := r.itOff h hq
  rw [hm q fun hsc ↦ hs (inRange_le (xSpillM_scratch.mp hsc) (by omega))]
  exact doneTo_out (r.ctx h).hc (fun i _ hi hr ↦ hl (r.rowLive hi hr)) 0 t 0 m0.dmem

end

end

#guard_axioms tabCtxK
#guard_axioms tabCtx
#guard_axioms XHead.jobSt
#guard_axioms XHead.ctx
#guard_axioms XHead.rowLive
#guard_axioms XHead.itOff
#guard_axioms XHead.itKept

end Body

end ProverX64V3Clmul.Trace.Append
