module

public import ProverX64V3Clmul.Trace.Append.Body.XLoop

/-!
# The `XOR` table's job and its invariant, at the head of its publication (x86-64)

The job the `XOR` table's dispatch hands its tasks (`xLayout`): the environment at `F + 96`, its chain through the frame (the
tasks' `Vec` at `F + 56`, `dst`'s at `F + 104`), the tasks' buffer `hv.ptr`, task `t` the chunk `Q.task t` of its part, from row
`Q.tpos start t`, `dst` at `dp`, the table's chunks at `cp`, the parts' sources, the rows' bytes. The tasks are the parts'
chunks in order (`Parts.task`, `Parts.tlen`, `Parts.tpos`).

`XHead.ctx`: at the head's end (`XHead`), for a call with `AppendCallPre`, the job's invariant holds (`AppendInv`, as `XCtx` takes
it with the frame's facts). Every fact is the state's or the entry's:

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

/-- **The `XOR` table's job**, for the caller's values `C`, the tasks' `Vec` `hv`, `dst` at `dp`, the table's chunks `cp`: the
environment at `F + 96`, `F + 136`, the tasks' `Vec` at `F + 56` and `dst`'s at `F + 104`; task `t` the chunk `Q.task t` of its
part, from row `Q.tpos start t`; the table's `chunksOf E` chunks. -/
noncomputable def xLayout (C : CallG) (hv : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64) : AppendLayout where
  data := slot C.F 96
  e := slot C.F 136
  tv := slot C.F 56
  dv := slot C.F 104
  tp := hv.ptr
  dp := dp
  cv t := (C.Q .xor).vec ((C.Q .xor).task t).1 ((C.Q .xor).task t).2
  n := (C.Q .xor).idx (C.Q .xor).P 0
  pos := (C.Q .xor).tpos (C.start .xor)
  len := (C.Q .xor).tlen
  src t := C.src .xor ((C.Q .xor).task t).1 ((C.Q .xor).task t).2
  offs t := C.op ((C.Q .xor).task t).1
  m t := C.ol ((C.Q .xor).task t).1
  chunks := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)
  chunkPtr := cp
  bytes := C.bytes .xor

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

/-- **The `XOR` table's job's invariant at the head's end**: for a call with `AppendCallPre`, the job `xLayout` meets the inline
loop's context (`XCtx`: `AppendInv` and the frame's facts) in the head's memory. -/
theorem XHead.ctx {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md : MachineData} (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    XCtx (xLayout C hv dp cp) C.F md := by
  have hF : FrameFit S C.F := h.frameFit
  have hla : LiveApart σ' md.dmem := r.rs.rt.2.1
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hrf := r.frame
  have hn : (C.Q .xor).idx (C.Q .xor).P 0 ≤ hv.cap.toNat := hrf.le
  have hcap := r.loop.cap
  have hEn : C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0 < 2 ^ 62 := h.rowsLt .xor
  have ecb : Tbl.xor.cb = RowKind.drow.size * 16384 := rfl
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
  have hent : ∀ {t : Nat}, t < (C.Q .xor).idx (C.Q .xor).P 0 →
      ∃ p c, p < C.P ∧ c < C.nc .xor p ∧ t = (C.Q .xor).idx p c ∧ (C.Q .xor).task t = (p, c) :=
    fun ht ↦ (C.Q .xor).task_of_lt ht
  -- The chunks: live blocks at `σ'`; the rows in them.
  have hchunk : ∀ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0),
      (cp c, RowKind.drow.size * 16384) ∈ σ'.live := fun c hc ↦ by
    rw [r.call.live, ← ecb]
    exact r.rsz.chunks c hc
  have hposn : (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) =
      C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0 := (C.Q .xor).tpos_idx0 _ _ (Nat.le_refl _)
  have hrowc : ∀ i, i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) →
      i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := fun i hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hrowIn : ∀ i, i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) → ∀ q,
      rowReg .drow cp i q → InRange (cp (i / 16384)) Tbl.xor.cb q ∧ InLive σ' q := fun i hi q hq ↦ by
    have hc := hchunk _ (hrowc i hi)
    have hw := (hla.2.2 _ hc).2.1
    have hin := inBlock_inRange (row_inBlock .drow cp i hw) hw hq
    exact ⟨ecb ▸ hin, ⟨_, hc, hin⟩⟩
  -- What the job reads: the frame's words, `dst`'s, the tasks' or the parts'.
  have hcap0 : ∀ {t : Nat}, t < (C.Q .xor).idx (C.Q .xor).P 0 → hv.cap ≠ 0 := fun ht e ↦ by
    rw [e] at hn; simp at hn; omega
  have htask : ∀ {t o : Nat}, t < (C.Q .xor).idx (C.Q .xor).P 0 → o + 8 ≤ 32 → ∀ {q},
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
  have hdl : 0 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) →
      (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) ∈ σ'.live := r.dst.live
  have hdst : ∀ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0), ∀ {q},
      InRange (dp + BitVec.ofNat 64 (8 * c)) 8 q →
      InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q := fun c hc _ hq ↦
    inRange_of_add hq (by omega) (by have := (hla.2.2 _ (hdl (by omega))).2.2.2.1; omega)
  have hReads : ∀ q, (xLayout C hv dp cp).Reads .drow q → InRange (slot C.F 56) 96 q ∨
      InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q ∨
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
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c) + 8#64) 8 q := hqa
          rwa [e8, add_ofNat_add_ofNat] at hqa'
        · refine .inr (.inr (.inl (htask (o := 16) ht (by omega) ?_)))
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c) + 16#64) 8 q := hqa
          rwa [e16, add_ofNat_add_ofNat] at hqa'
        · refine .inr (.inr (.inl (htask (o := 24) ht (by omega) ?_)))
          have hqa' : InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c) + 24#64) 8 q := hqa
          rwa [e24, add_ofNat_add_ofNat] at hqa'
        · have hqa' : InRange ((C.Q .xor).vec p c + 8#64) 8 q := by
            simp only [xLayout, htk] at hqa
            exact hqa
          exact .inr (.inr (.inr (hIn (h.vecB .xor p hp c hc) (inRange_le hqa' (by omega)))))
        · have hqa' : InRange ((C.Q .xor).vec p c + 16#64) 8 q := by
            simp only [xLayout, htk] at hqa
            exact hqa
          rw [show (C.Q .xor).vec p c + 16#64 = (C.Q .xor).vec p c + 8#64 + BitVec.ofNat 64 8 by bv_omega] at hqa'
          exact .inr (.inr (.inr (hIn (h.vecB .xor p hp c hc) (inRange_of_add hqa' (by omega) (by omega)))))
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      have hq' : InRange (C.src .xor p c) (Tbl.xor.kind.size * C.cl .xor p c) q := by
        simp only [xLayout, htk, (C.Q .xor).tlen_idx hp hc] at hq
        exact hq
      exact .inr (.inr (.inr (hIn (h.srcB .xor p hp c hc) hq')))
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      have hq' : InRange (C.op p) (4 * C.ol p) q := by
        simp only [xLayout, htk] at hq
        exact hq
      exact .inr (.inr (.inr (hIn (h.offsB .xor p hp c hc) hq')))
  -- The environment.
  have henv : AppendEnvAt .drow (xLayout C hv dp cp) md.dmem := by
    refine
      { data := r.words.data
        tasks := r.words.tasks
        dst := by
          show WordAt md.dmem (slot C.F 136 + 8#64) 8 (slot C.F 104).toNat
          rw [show slot C.F 136 + 8#64 = slot C.F 144 by unfold slot; bv_omega]
          exact r.words.dst
        tasksBuf := by
          show WordAt md.dmem (slot C.F 56 + 8#64) 8 hv.ptr.toNat
          rw [show slot C.F 56 + 8#64 = slot C.F 64 by unfold slot; bv_omega]
          exact hrf.ptr
        tasksLen := by
          show WordAt md.dmem (slot C.F 56 + 16#64) 8 ((C.Q .xor).idx (C.Q .xor).P 0)
          rw [show slot C.F 56 + 16#64 = slot C.F 72 by unfold slot; bv_omega]
          exact hrf.wn
        dstBuf := by
          show WordAt md.dmem (slot C.F 104 + 8#64) 8 dp.toNat
          rw [show slot C.F 104 + 8#64 = slot C.F 112 by unfold slot; bv_omega]
          exact r.words.dptr
        dstLen := by
          show WordAt md.dmem (slot C.F 104 + 16#64) 8 (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0))
          rw [show slot C.F 104 + 16#64 = slot C.F 120 by unfold slot; bv_omega]
          exact r.words.dlen
        chunk := fun c hc ↦ r.dst.copied c hc
        taskChunk := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨w, -, -, -⟩ := r.tasks p c hc (.inl hp)
          simp only [xLayout, AppendLayout.te, htk]
          exact w
        taskOffs := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, w, -, -⟩ := r.tasks p c hc (.inl hp)
          simp only [xLayout, AppendLayout.te, htk]
          rw [e8, add_ofNat_add_ofNat]
          exact w
        taskM := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, -, w, -⟩ := r.tasks p c hc (.inl hp)
          simp only [xLayout, AppendLayout.te, htk]
          rw [e16, add_ofNat_add_ofNat]
          exact w
        taskPos := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, -⟩ := hent ht
          obtain ⟨-, -, -, w⟩ := r.tasks p c hc (.inl hp)
          simp only [xLayout, AppendLayout.te]
          rw [e24, add_ofNat_add_ofNat, (C.Q .xor).tpos_idx _ hp (Nat.le_of_lt hc)]
          exact w
        srcBuf := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [xLayout, htk]
          exact (h.srcW .xor p hp c hc).of_agree fun i hi ↦ hBk (o := i) (h.vecB .xor p hp c hc) (by omega)
        srcLen := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [xLayout, htk, (C.Q .xor).tlen_idx hp hc]
          have hw := (h.parts .xor).cl p hp c hc
          rw [show (C.Q .xor).vec p c + 16#64 = (C.Q .xor).vec p c + 8#64 + BitVec.ofNat 64 8 by bv_omega] at hw ⊢
          refine hw.of_agree fun i hi ↦ ?_
          rw [add_ofNat_add_ofNat]
          exact hBk (o := 8 + i) (h.vecB .xor p hp c hc) (by omega)
        rows := fun t ht j hj' ↦ ?_ }
    obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    have hj2 : j < C.cl .xor p c := by
      simp only [xLayout, (C.Q .xor).tlen_idx hp hc] at hj'
      exact hj'
    obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := h.rows .xor p hp c hc j hj2
    have hsrw : ∀ {o : Nat}, o < 24 → md.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) =
        m.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) := fun {o} ho ↦ by
      rw [add_ofNat_add_ofNat]
      exact hBk (o := 24 * j + o) (h.srcB .xor p hp c hc) (by show 24 * j + o < 24 * C.cl .xor p c; omega)
    have hb' : ∀ b < 24, C.bytes .xor (C.start .xor + (C.Q .xor).rowsBefore p c + j) b =
        if 20 ≤ b ∧ b < 20 + 4 then u32Byte ((br + off) % 2 ^ 32) (b - 20)
        else (m.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 b)).getD 0 := hb
    simp only [xLayout, AppendLayout.srcRow, htk]
    show ∃ pc br off : Nat, WordAt md.dmem (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0) 4 pc ∧
      WordAt md.dmem (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 20) 4 br ∧ pc < C.ol p ∧
      WordAt md.dmem (C.op p + BitVec.ofNat 64 (4 * pc)) 4 off ∧
      ∀ b < 24, C.bytes .xor ((C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx p c) + j) b =
        if 20 ≤ b ∧ b < 20 + 4 then u32Byte ((br + off) % 2 ^ 32) (b - 20)
        else (md.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 b)).getD 0
    rw [(C.Q .xor).tpos_idx _ hp (Nat.le_of_lt hc)]
    refine ⟨pc, br, off, hpc.of_agree fun i hi ↦ ?_, hbr.of_agree fun i hi ↦ ?_, hlt, hoff.of_agree fun i hi ↦ ?_,
      fun b hb2 ↦ ?_⟩
    · show md.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) =
        m.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)
      rw [add_ofNat_add_ofNat (C.src .xor p c + BitVec.ofNat 64 (24 * j))]
      exact hsrw (o := 0 + i) (by omega)
    · show md.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 20 + BitVec.ofNat 64 i) =
        m.dmem.get? (C.src .xor p c + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 20 + BitVec.ofNat 64 i)
      rw [add_ofNat_add_ofNat (C.src .xor p c + BitVec.ofNat 64 (24 * j))]
      exact hsrw (o := 20 + i) (by omega)
    · show md.dmem.get? (C.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i) =
        m.dmem.get? (C.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i)
      have hlt' : pc < C.ol p := hlt
      rw [add_ofNat_add_ofNat]
      exact hBk (o := 4 * pc + i) (h.offsB .xor p hp c hc) (by show 4 * pc + i < 4 * C.ol p; omega)
    · rw [hb' b hb2, hsrw hb2]
  -- No byte the job reads is a row's.
  have hnotrow : ∀ q, (xLayout C hv dp cp).Reads .drow q → ∀ i, i < (C.Q .xor).tpos (C.start .xor)
      ((C.Q .xor).idx (C.Q .xor).P 0) → ¬ rowReg .drow cp i q := by
    intro q hq i hi hr
    obtain ⟨hin, hlive⟩ := hrowIn i hi q hr
    have hc := hrowc i hi
    rcases hReads q hq with h1 | h1 | h1 | ⟨b, hb, h1⟩
    · exact (r.rs.lowOk q (slot_range_low hF (by omega) h1)).2.2 hlive
    · exact r.dst.noChunk q h1 _ hc hin
    · by_cases hc0 : i / 16384 < C.c0 .xor
      · have e : cp (i / 16384) = C.cp0 .xor (i / 16384) := r.rsz.old _ hc0
        rw [e] at hin
        exact (r.loop.keep q (hK _ (hchX _ hc0) q hin)).2.2 h1
      · have hbuf := r.rsz.new _ (by show C.c0 .xor ≤ _; omega) hc q hin (inLive_of_block r.loop.live h1)
        obtain ⟨b', hb', hq'⟩ := hbuf
        exact (r.loop.keep q (hK b' (hbufX b' hb') q hq')).2.2 h1
    · have hl0 := hlive0 b (List.mem_append_right _ hb)
      by_cases hc0 : i / 16384 < C.c0 .xor
      · have e : cp (i / 16384) = C.cp0 .xor (i / 16384) := r.rsz.old _ hc0
        rw [e] at hin
        have hmem := hsfX _ (hchX _ hc0)
        exact inRange_live_apart hla0 hl0 (hlive0 _ (List.mem_append_left _ hmem))
          (fun e ↦ h.bpOther b hb (e ▸ hmem)) h1 hin
      · obtain ⟨b', hb', hq'⟩ := r.rsz.new _ (by show C.c0 .xor ≤ _; omega) hc q hin ⟨b, r.loop.liveL b hl0, h1⟩
        have hmem := hsfX b' (hbufX b' hb')
        exact inRange_live_apart hla0 hl0 (hlive0 _ (List.mem_append_left _ hmem))
          (fun e ↦ h.bpOther b hb (e ▸ hmem)) h1 hq'
  have hfit : ∀ {o n : Nat}, o + n ≤ 168 → NoWrap (slot C.F o) n := fun {o n} h' ↦ by
    unfold NoWrap
    rw [hF.slot_toNat (by omega)]
    have := hF.hi
    omega
  refine ⟨(C.Q .xor).tpos_consecutive _, ⟨henv, fun i _ hi ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    ⟨hfit (by omega), hfit (by omega), ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun c hc ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun i _ hi ↦ ?_, fun i _ hi ↦ hrowc i hi, ?_⟩, fun q hq i _ hi ↦ hnotrow q hq i hi⟩,
    rfl, fun i hi ↦ (r.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap, h.align, fun q hq hJ ↦ ?_⟩
  · have hc := hchunk _ (hrowc i hi)
    exact (row_inBlock .drow cp i (hla.2.2 _ hc).2.1).mapped (hla.2.2 _ hc).1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [xLayout, htk, (C.Q .xor).tlen_idx hp hc]
    exact hBm (h.srcB .xor p hp c hc)
  · obtain ⟨p, c, hp, hc, rfl, -⟩ := hent ht
    simp only [xLayout, (C.Q .xor).tlen_idx hp hc]
    exact (hBlt (h.srcB .xor p hp c hc)).1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [xLayout, htk]
    exact (hBlt (h.offsB .xor p hp c hc)).1
  · show NoWrap (slot C.F 56 + 8#64) 16
    rw [show slot C.F 56 + 8#64 = slot C.F 64 by unfold slot; bv_omega]
    exact hfit (by omega)
  · show NoWrap (slot C.F 104 + 8#64) 16
    rw [show slot C.F 104 + 8#64 = slot C.F 112 by unfold slot; bv_omega]
    exact hfit (by omega)
  · exact (block_slot r.tlive (show t < hv.cap.toNat by have : t < (C.Q .xor).idx (C.Q .xor).P 0 := ht; omega)).2.1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [xLayout, htk]
    exact (hBlt (h.vecB .xor p hp c hc)).2
  · have hc' : c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := hc
    have hw : NoWrap dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) :=
      (hla.2.2 _ (hdl (by omega))).2.1
    unfold NoWrap at hw ⊢
    show (dp + BitVec.ofNat 64 (8 * c)).toNat + 8 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [xLayout, htk, (C.Q .xor).tlen_idx hp hc]
    exact (hBlt (h.srcB .xor p hp c hc)).2
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [xLayout, htk]
    exact (hBlt (h.offsB .xor p hp c hc)).2
  · have hc := hchunk _ (hrowc i hi)
    exact (row_inBlock .drow cp i (hla.2.2 _ hc).2.1).noWrap (hla.2.2 _ hc).2.1
  · show (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) < 2 ^ 64
    rw [hposn]
    omega
  · -- The spill slot: frame bytes, in no live block, none of the frame's words.
    have hlow := slot_range_low hF (o := 32) (n := 24) (by omega) hq
    have hnl := (r.rs.lowOk q hlow).2.2
    rcases hJ with hR | ⟨i, _, hi, hr⟩
    · rcases hReads q hR with h1 | h1 | h1 | ⟨b, hb, h1⟩
      · exact frame_spill_apart hF h1 hq
      · have hC : 0 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := by
          have : (q - dp).toNat < _ := h1
          omega
        exact hnl ⟨_, hdl hC, h1⟩
      · exact hnl (inLive_of_block r.tlive h1)
      · exact hnl (hBp b hb q h1).2
    · exact hnl (hrowIn i hi q hr).2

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

#guard_axioms XHead.ctx
#guard_axioms XHead.rowLive
#guard_axioms XHead.itOff
#guard_axioms XHead.itKept

end Body

end ProverX64V3Clmul.Trace.Append
