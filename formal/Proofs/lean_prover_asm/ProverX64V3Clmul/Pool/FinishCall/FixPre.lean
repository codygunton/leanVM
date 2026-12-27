module

public import ProverX64V3Clmul.Pool.FinishCall.CallSite
public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverAsm.Runtime.FixupsTable

/-!
# What the first pass of `finish` needs at `L567` besides `FinPre` (x86-64)

`FinG.FixPre`: INPUT facts about the memory `F.d` at `finish`'s first block, all in one structure. They are not a proved real entry: each
field's docstring says where it is expected from, and names a supplier only where a theorem or a contract on this base states the fact.

`FinG.Near`: a memory of the pass before the claims run, against `F.d`: it differs only on `run`'s stack and frame, `IN_TASK` and, with two
threads or more, the `Pool`. `Near.inv` gives the job's invariant (`FixupsInv`) there, once the head has written the environment's words.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

/-- What the fixups read besides the environment's words: the outputs, the bytes `sb` (the fixups' buffers, the overlays' tables, the rows'
chunk entries), the trampoline's jump table. -/
def FixReads (sb : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange F.base (584 * F.L) q ∨ sb q ∨ InRange (addrOf fixupsJT) 24 q

omit [Kraken.Labels] in
/-- What the fixups write: the counts that they add to. -/
def FixWrites (q : BitVec 64) : Prop := ∃ k < F.L, segReg F.fx k q

/-- **What the fixups' pass needs at `L567`** besides `FinPre`. INPUT facts, not a proved real entry; NO THEOREM ON THIS BASE STATES ANY OF THEM.
Where each is expected from:
- `wIt`: the frame's word at `64` is `IN_TASK`'s address. No supplier on this base; expected from `run`'s code before `L567`, which stores
  `__tls_get_addr`'s result there;
- `rLow`, `outLow`, `low`: user addresses (below `2 ^ 63`). No supplier on this base; expected from the host's address space;
- `segs`: each output holds a segment's fixups and an overlay table, and `F.fx` lists the counts' addresses and the deltas (`SegFixupsAt`); the bytes
  that the trampoline reads for it are among `FixReads`. No supplier on this base; expected from the segments' run;
- `jt`: the trampoline's jump table holds its arms. No supplier on this base; expected from the link;
- `apart`, `reads`: no count is a count of another segment, or a byte that the fixups read. No supplier on this base; expected from the segments' run
  and the allocator's separation of blocks;
- `still`: the job's bytes are data memory at `L567` and none of the runtime's, a scratch's, the stack's, `IN_TASK`'s, the pool's or its threads'. No
  supplier on this base; expected from the allocator, the link and the threads' layout;
- `pool`: with two threads or more, none of them is a static that a dispatch reads, a `WORKER_ID` or a started worker's record either. The same;
- `vt`, `vtNw`, `vtOff`: the fixups' vtable's `call` slot holds the trampoline, and is off all of these and off what the passes write. No supplier
  on this base; expected from the link. -/
structure FixPre (sb : BitVec 64 → Prop) : Prop where
  wIt : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat
  rLow : F.R.toNat + 2448 ≤ 2 ^ 63
  outLow : F.base.toNat + 584 * F.L < 2 ^ 63
  segs : ∀ k < F.L, ∃ s fp ctrl t cp nch addr, SegFixupsAt F.d (F.base + BitVec.ofNat 64 (584 * k)) s fp ctrl t cp nch addr (F.fx k) ∧
    ∀ q, SegFixupsReads (F.base + BitVec.ofNat 64 (584 * k)) fp ctrl s.fixups.size t.mask cp nch q → F.FixReads sb q
  jt : ∀ i < 6, JTEntryAt F.d i
  apart : ∀ k k', k < F.L → k' < F.L → k ≠ k' → ∀ q, segReg F.fx k q → ¬ segReg F.fx k' q
  reads : ∀ q, F.FixReads sb q → ¬ F.FixWrites q
  still : ∀ q, F.FixReads sb q ∨ F.FixWrites q → F.Still q
  low : ∀ q, F.FixReads sb q ∨ F.FixWrites q → q.toNat < 2 ^ 63
  pool : 2 ≤ F.T → ∀ q, F.FixReads sb q ∨ F.FixWrites q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  vt : WordAt F.d (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! finishFixupsTrampoline).toBitVec.toNat
  vtNw : NoWrap (addrOf Fix.fixVt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ F.PassW q ∧ ¬ scratchRet F.m0 F.S0 q

/-- The fixups' job's layout, as the head publishes it. -/
abbrev fixF (sb : BitVec 64 → Prop) : FixupsLayout := Fix.fixLayout F.R F.base F.L F.T (F.FixReads sb)

/-- What the pass writes before its claims run: `run`'s stack and frame, `IN_TASK`, the `Pool`. -/
def NearW (q : BitVec 64) : Prop := stk F.R F.S q ∨ InRange F.it 1 q ∨ (2 ≤ F.T ∧ InRange F.p poolBytes q)

/-- **A memory of the pass before its claims run.** -/
structure Near (d : DataMem) : Prop where
  kept : Kept F.d d
  same : SameOutside F.d d F.NearW

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {d d' : DataMem}

/-! ## The bytes -/

theorem Near.trans (h : F.Near d) (hk : Kept d d') (hs : SameOutside d d' F.NearW) : F.Near d' :=
  ⟨fun q hq ↦ hk q (h.kept q hq), fun q hq ↦ (hs q hq).trans (h.same q hq)⟩

theorem Still.not_near {q : BitVec 64} (h : F.Still q) : ¬ F.NearW q := fun hn ↦
  hn.elim h.stk fun hn ↦ hn.elim h.it fun hn ↦ (h.pool hn.1).1 ⟨hn.1, .inl hn.2⟩

theorem Near.still (N : F.Near d) {q : BitVec 64} (h : F.Still q) : d.get? q = F.d.get? q := N.same q h.not_near

/-- A word of `Still` bytes. -/
theorem Near.word (N : F.Near d) {a : BitVec 64} {n v : Nat} (hq : ∀ i < n, F.Still (a + BitVec.ofNat 64 i)) (hw : WordAt F.d a n v) :
    WordAt d a n v := hw.of_agree fun i hi ↦ N.still (hq i hi)

/-- The statics, `WORKER_ID` and the words that only the threads read. -/
theorem FinPre.stat_still (h : F.FinPre rt) {q : BitVec 64} (hq : Statics q ∨ InRange F.cell 8 q) : F.Still q := (h.stat hq).1.toStill

theorem FinPre.ro_still (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : ThreadRo q) : F.Still q := by
  have E := h.pool.entry .xor
  obtain ⟨h1, h2, h3, h4, h5⟩ := E.shared.2.2.2.2.1 hT q hq
  have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
  obtain ⟨-, -, c3, c4⟩ := h.clean hm h1 h2 h4 fun ⟨r, hr, hin⟩ ↦ absurd (h5 r hr hin) List.not_mem_nil
  exact ⟨hm, ⟨h2, h3, fun i hi hin ↦ h4 (inScratch_regions (sc := F.sc) hi hin)⟩, c3, c4, fun hT ↦ (E.ready.2.2.2 hT).2.2 q hq⟩

theorem FinPre.poolPre (h : F.FinPre rt) (hT : 2 ≤ F.T) : PoolPre F.p F.wp F.T F.it F.cell F.σ F.d := (h.pool.entry .xor).ready.1.2.1 hT

/-- What the pass writes before its claims is none of the runtime's memory, of its GOT slots or of a scratch, and is data memory at `L567`. -/
theorem FinPre.near_off (h : F.FinPre rt) {q : BitVec 64} (hq : F.NearW q) : (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  rcases hq with hq | hq | ⟨hT, hq⟩
  · exact h.stk_off hq
  · have e : F.it = q := (BarFix.one hq).symm
    exact e ▸ ⟨h.pool.itM, h.pool.itOff⟩
  · have E := h.pool.entry .xor
    have hp : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := .inl (.inl ⟨hT, .inl hq⟩)
    obtain ⟨-, h2, h3, h4⟩ := E.shared.2.2.2.1 q hp
    exact ⟨E.poolBytes_mapped hT hp, h2, h3, fun i hi hin ↦ h4
      ⟨_, List.mem_append_left _ (inScratch_regions (sc := F.sc) hi hin).choose_spec.1, (inScratch_regions (sc := F.sc) hi hin).choose_spec.2⟩⟩

theorem FinPre.rtAt (h : F.FinPre rt) : RtAt rt F.σ F.d := have E := h.pool.entry .xor; ⟨E.rt.2.1, E.rt.2.2.1, E.rt.2.2.2.2.1⟩

/-- **The runtime's state is kept.** -/
theorem Near.rtAt (h : F.FinPre rt) (N : F.Near d) : RtAt rt F.σ d :=
  RtAt.of_same h.rtAt N.kept N.same (fun _ hq ↦ (h.near_off hq).2.1) fun l hl i hi hq ↦ (h.near_off hq).2.2.1 l hl i hi (BarFix.self _)

/-- **The workers' scratches are kept.** -/
theorem Near.tls (h : F.FinPre rt) (N : F.Near d) : TlsScratch F.σ F.T F.tbs F.off F.lines d := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tls i hi
  exact ⟨scratchAt_keep h1 (fun q hq ↦ N.same q fun hn ↦ (h.near_off hn).2.2.2 i hi (.inl hq))
      fun q hq ↦ N.kept q (live_mapped h.live (h2 (linePos hq)) hq), h2, h3, h4, h5, fun q hq ↦ ⟨N.kept q (h6 q hq).1, (h6 q hq).2⟩, h7⟩

theorem Near.topo (h : F.FinPre rt) (N : F.Near d) : TopologyAt F.T d :=
  TopologyAt.of_agree h.pool.pub.topo fun _ hi ↦ N.still (h.stat_still (.inl (.inl (inRange_ofLt hi))))

theorem Near.rtMem (N : F.Near d) {q : BitVec 64} (hq : RtMem F.σ F.T F.lines d q) : RtMem F.σ F.T F.lines F.d q := by
  rcases hq with hq | hq | hq
  · exact .inl hq
  · refine .inr (.inl ?_)
    cases e : F.d.get? q with
    | none => rfl
    | some _ =>
      have := N.kept q (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      exact absurd this (by simp)
  · exact .inr (.inr hq)

/-- `T` is below `2 ^ 59`: with two threads or more the workers' array is a live block of `24 T` bytes, below `2 ^ 63`. -/
theorem FinPre.T59 (h : F.FinPre rt) : F.T < 2 ^ 59 := by
  rcases Nat.lt_or_ge F.T 2 with hT | hT
  · omega
  · have hl := (h.pool.entry .xor).ready.1.2.2.2.2.2.2.1 hT
    have := (h.live.2.2 _ hl.2.1).2.2.2.1
    unfold workerBytes at this
    omega

/-! ## The job's bytes -/

/-- The environment's words are in `run`'s frame, at the offsets `704` to `1048`. -/
theorem env_in {a q : BitVec 64} (ha : a = (F.fixF sb).data ∨ a = (F.fixF sb).e + 8#64 ∨ a = (F.fixF sb).v ∨ a = (F.fixF sb).v + 8#64 ∨
    a = (F.fixF sb).v + 16#64) (hq : InRange a 8 q) : InRange (F.R + BitVec.ofNat 64 704) 344 q := by
  have key : ∀ {o : Nat}, 704 ≤ o → o + 8 ≤ 1048 → InRange (F.R + BitVec.ofNat 64 o) 8 q → InRange (F.R + BitVec.ofNat 64 704) 344 q :=
    fun {o} h1 h2 h ↦ inRange_sub (m := o - 704) (n := 8)
      (by rwa [ProverAsm.Runtime.add_ofNat_add_ofNat, show 704 + (o - 704) = o by omega]) (by omega) (by decide)
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact key (o := 704) (by decide) (by decide) hq
  · refine key (o := 808) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 808 = F.R + 800#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  · exact key (o := 1024) (by decide) (by decide) hq
  · refine key (o := 1032) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 1032 = F.R + 1024#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  · refine key (o := 1040) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 1040 = F.R + 1024#64 + 16#64 by rw [BitVec.add_assoc]; rfl]

/-- The environment's words survive a change of memory off them. -/
theorem env_keep (h : FinishFixupsEnvAt (F.fixF sb) d) (hs : ∀ q, InRange (F.R + BitVec.ofNat 64 704) 344 q → d'.get? q = d.get? q) :
    FinishFixupsEnvAt (F.fixF sb) d' := by
  have hw : ∀ {a v}, (a = (F.fixF sb).data ∨ a = (F.fixF sb).e + 8#64 ∨ a = (F.fixF sb).v ∨ a = (F.fixF sb).v + 8#64 ∨
      a = (F.fixF sb).v + 16#64) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hs _ (env_in ha (inRange_add (by decide) hi))
  exact ⟨hw (.inl rfl) h.data, hw (.inr (.inl rfl)) h.view, hw (.inr (.inr (.inl rfl))) h.base, hw (.inr (.inr (.inr (.inl rfl)))) h.width,
    hw (.inr (.inr (.inr (.inr rfl)))) h.len⟩

theorem fixF_reads {q : BitVec 64} (hq : (F.fixF sb).Reads q) : InRange (F.R + BitVec.ofNat 64 704) 344 q ∨ F.FixReads sb q := by
  rcases hq with ⟨a, ha, hq⟩ | hq | hq | hq
  · exact .inl (env_in ha hq)
  · exact .inr (.inl hq)
  · exact .inr hq
  · exact .inr (.inr (.inr hq))

theorem fixF_J {q : BitVec 64} (hq : (F.fixF sb).J F.fx q) :
    InRange (F.R + BitVec.ofNat 64 704) 344 q ∨ F.FixReads sb q ∨ F.FixWrites q :=
  hq.elim (fun hq ↦ (fixF_reads hq).imp_right .inl) fun hq ↦ .inr (.inr hq)

theorem FinPre.env_stk (h : F.FinPre rt) {q : BitVec 64} (hq : InRange (F.R + BitVec.ofNat 64 704) 344 q) : stk F.R F.S q :=
  h.stack.frame.win_stk (by decide) (by decide) hq

/-- A byte of the environment's words is above the calls' stack and the return slot. -/
theorem FinPre.env_above (h : F.FinPre rt) {q : BitVec 64} (hq : InRange (F.R + BitVec.ofNat 64 704) 344 q) :
    F.R.toNat + 704 ≤ q.toNat ∧ q.toNat < F.R.toNat + 1048 := by
  have hh := h.stack.frame.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by decide)]; omega), h.stack.frame.off_toNat (by decide)] at hq
  omega

/-- **The job's invariant before the claims.** -/
theorem Near.inv (h : F.FinPre rt) (hx : F.FixPre sb) (N : F.Near d) (henv : FinishFixupsEnvAt (F.fixF sb) d) : FixupsInv F.fx (F.fixF sb) d := by
  have hout : ∀ i < 584 * F.L, F.FixReads sb (F.base + BitVec.ofNat 64 i) := fun i hi ↦ .inl (inRange_add (by have := hx.outLow; omega) hi)
  refine ⟨henv, fun k hk ↦ ?_, fun k hk x hxm i hi ↦ ?_, fun q hq k hk hs ↦ ?_, fun i hi ↦ ?_, hx.outLow, fun i hi ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := hx.segs k hk
    exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun q hq ↦ N.still (hx.still q (.inl (hr q hq))), fun q hq ↦ .inr (.inr (.inl (hr q hq)))⟩
  · have hq : F.FixWrites (x.1 + BitVec.ofNat 64 i) := ⟨k, hk, x, hxm, inRange_add (by decide) hi⟩
    exact N.kept _ (hx.still _ (.inr hq)).m
  · rcases fixF_reads hq with hq | hq
    · exact (hx.still q (.inr ⟨k, hk, hs⟩)).stk (h.env_stk hq)
    · exact hx.reads q hq ⟨k, hk, hs⟩
  · exact N.kept _ (hx.still _ (.inl (hout i hi))).m
  · obtain ⟨v, hv, he⟩ := hx.jt i hi
    refine ⟨v, N.word (fun j hj ↦ hx.still _ (.inl (.inr (.inr ?_)))) hv, he⟩
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact inRange_add (by decide) (by omega)
  · rcases fixF_J hq with hq | hq
    · have := h.env_above hq
      have := hx.rLow
      omega
    · exact hx.low q hq

/-- The counts of different segments are apart, and none is of the dispatcher's `WORKER_ID`. -/
theorem FixPre.fixApart (hx : F.FixPre sb) (hcell : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i)) : FixupsApart F.fx F.L F.cell :=
  ⟨hx.apart, fun k hk i hi hs ↦ hcell i hi ⟨k, hk, hs⟩⟩

theorem FinPre.cell_fix (h : F.FinPre rt) : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i) := fun _ hi hw ↦
  (h.stat (.inr (inRange_ofLt hi))).2 (.inl hw)

/-- **`EntryOk` for the fixups' vtable**, with no region that the pass gives back. -/
theorem FixPre.entry (hx : F.FixPre sb) (h : F.FinPre rt) :
    EntryOk rt F.S0 F.σ F.T F.p F.wp F.cell F.sc [] (addrOf Fix.fixVt) F.m0 := by
  have E := h.pool.entry .xor
  refine ⟨E.rt, E.ready, SharedApart.of_sub E.shared (rs' := []) (fun _ hr ↦ absurd hr List.not_mem_nil) (fun _ hr ↦ absurd hr List.not_mem_nil), E.scr,
    fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun q hq ↦ ?_⟩
  obtain ⟨hs, -, h0⟩ := hx.vtOff q hq
  refine ⟨hs.m, hs.off.1, h0, ?_⟩
  rintro ⟨r, hr, hin⟩
  rw [List.append_nil] at hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hs.off.2.2 i (List.mem_range.1 hi) (.inl hin)
  · exact hs.off.2.2 i (List.mem_range.1 hi) (.inr hin)

/-! ## The pass's effect -/

/-- **The fixups' bytes at the end**: memory is the tasks run in order from a memory of the pass, but for what a pass leaves unstated. -/
theorem Near.bytes (hx : F.FixPre sb) (hcell : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i)) (N : F.Near d) {w : Nat} (hw : 0 < w)
    (h : ∀ q, ¬ F.FixG F.σ F.lines F.d q → d'.get? q = (tasksRun (fixupsTask F.fx w F.L) ((F.L + w - 1) / w) d).get? q) :
    FixupsBytes F.fx F.L (F.FixG F.σ F.lines F.d) F.d d' := by
  have hb := fixupsBytes_of_tasksRun hw (hx.fixApart hcell) h
  have hR := segs_taskRegions (hx.fixApart hcell)
  intro q hq
  refine ⟨fun k hk hs ↦ ((hb q hq).1 k hk hs).trans (hR.reads k hk _ _ (fun p hp ↦ N.still (hx.still p (.inr ⟨k, hk, hp⟩))) q hs),
    fun hn ↦ ((hb q hq).2 hn).trans (N.same q ?_)⟩
  rintro (h' | h' | ⟨hT, h'⟩)
  · exact hq (.inl h')
  · exact hq (.inr (.inl h'))
  · exact hq (.inr (.inr (.inl ⟨hT, .inl ⟨hT, .inl h'⟩⟩)))

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
