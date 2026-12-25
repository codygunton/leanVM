module

public import ProverX64V3Clmul.Trace.Append.Copy
public import ProverX64V3Clmul.Trace.Append.PubWalks
public import ProverX64V3Clmul.Runtime.Join

/-!
# `Rows::append`'s job published, in `RowSet::append` (x86-64)

After the chunk pointers (`Copy.lean`), a table's dispatch hands its job to the pool
(`ProverX64V3Clmul.Runtime.Publish` lists the sequence). The tables' publications are one code but
for a few places (`PubTbl.lean`); a step's proof is stated for a table `t` about `t`'s walks' leaves
(`PubLeaves.lean`), each fact it reads off a leaf checked for each table (`Tbl.pub_ok`, ...). The
job's head is proved here for all but `XOR`'s, which calls `__tls_get_addr` (`PubXor.lean`); the
rest of the publication from `POOL` (`pub_pool`) for all. For the `SET` table
(`setPSeg`, from `.LBB507_254`):

- `pub` (0): `dst`'s `Vec` `{C, dp, C}` at `F + 104`, the closure's environment `e` at `F + 136`
  (the tasks' `Vec`'s address `F + 56`, then `dst`'s `F + 104`) and its address at `F + 96`, the
  task count `n` at `F + 24` (`Tbl.nSlot`); `IN_TASK` (R12, `ItAt`) checked and set;
  `TOPOLOGY`; fewer than two tasks or threads to the inline path (`Tbl.lInline`), else to `POOL`
  (`Tbl.pPool`).
- `lock` (`Tbl.pPool`): `POOL`, the dispatch lock (its address kept at `Tbl.lockSlot`, `LockAt`),
  `GLOBAL_PANIC_COUNT`, the poison byte, the job's words (`data` `F + 96`, the vtable `Tbl.vt`, `n`
  tasks), the counters, `lock inc`, the workers' count, to the wake loop (`Tbl.lWake`, the segment
  `Tbl.wseg`).
- the wake loop: `wset` (its setup), `wake` (a worker's head, 11), `park` (a parked started worker,
  18: the `xchg` and the futex wake's call), `woke` (after the call, 30); out to `drain`'s call's
  block (`Tbl.lCall`). Its registers are the table's (`WRegs`, `Tbl.wkeep`).
- `call` (`Tbl.pCall`): `drain(p)`.

**`pub_spec`**: from the job (`PStart`), under `FutexWakeSpec`, the machine reaches `drain`'s
call with `drain`'s precondition (`PCall`), or the inline path (`PInline`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

public section

/-! ## The frame's bytes -/

/-- A byte of the frame's region is in the frame's word at `o` exactly when its offset in the
region is in `[o + 8, o + 8 + n)`. -/
theorem frame_off_iff {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat} (hon : o + 8 + n ≤ 176)
    (hq : InRange (F - 8#64) 176 q) :
    InRange (slot F o) n q ↔ o + 8 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < o + 8 + n := by
  have h1 := hF.fb
  have h2 := hF.hi
  have h3 := hF.lo
  have hs : (slot F o).toNat = F.toNat + o := hF.slot_toNat (by omega)
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hs]
  unfold InRange at hq
  rw [BitVec.toNat_sub, h1] at hq ⊢
  constructor <;> intro h <;> omega

/-- `F - 8 + o` as a frame word's address. -/
theorem fb_ofInt (F : BitVec 64) {x : Int} (o : Nat) (h : BitVec.ofInt 64 x = 8#64 + BitVec.ofNat 64 o) :
    F - 8#64 + BitVec.ofInt 64 x = slot F o := by
  rw [h, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rfl

theorem slot_add_eq (F : BitVec 64) (o i : Nat) : slot F o + BitVec.ofNat 64 i = slot F (o + i) := by
  unfold slot
  rw [add_ofNat_add_ofNat]

/-- A byte written reads back as a 1-byte word. -/
theorem wordAt1_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 1).map (Sym.byteOf x))) (hx : x.toNat < 256) : WordAt d a 1 x.toNat :=
  wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simp; omega)
    obtain rfl : i = 0 := by omega
    rw [this, List.getElem_map, List.getElem_range, Sym.byteOf]

/-! ## The site's hypotheses and states -/

section
variable [Kraken.Labels]

/-- The table's closure's vtable's address. -/
abbrev Tbl.vt (t : Tbl) : BitVec 64 := (Kraken.label! t.vtLabel).toBitVec

/-- What the publication takes, at the job's memory `d`, the runtime at `σ`: the frame's place
(`grow_one`'s and the calls' stack `S` below it, `F` 16-byte aligned), the futex wake's stack `Sw`
and `drain`'s `Sd` within it; the frame and the stack data memory the runtime does not own, its GOT
slots apart; the runtime's state; the dispatching thread (`PubPre`), its bytes apart from the frame;
table `t`'s vtable's `call` slot holding its trampoline, apart from the frame and `IN_TASK`. -/
structure PHyp (t : Tbl) (rt : Runtime) (S Sw Sd : Nat) (F it cell : BitVec 64) (T w0 : Nat) (σ : RtState)
    (d : DataMem) : Prop where
  frame : FrameFit S F
  align : F.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 176)
  rt : RtAt rt σ d
  pub : PubPre T it cell w0 σ d
  tlt : T < 2 ^ 64
  lowPub : ∀ q, low F S q → ¬ PubBytes it cell q
  vt : WordAt d (t.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! t.kind.trampoline).toBitVec.toNat
  vtNw : NoWrap t.vt (vtableCall + 8)
  vtOff : ∀ i < 8, ¬ low F S (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ¬ InRange it 1 (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The pool at `p` (workers at `wp`) for the dispatch, apart from the frame and the vtable's slot. -/
structure PPool (t : Tbl) (S : Nat) (F it cell p wp : BitVec 64) (T : Nat) (σ : RtState) (d : DataMem) : Prop where
  pre : PoolPre p wp T it cell σ d
  lowPool : ∀ q, PoolMem p wp T d q → ¬ low F S q
  vtPool : ∀ i < 8, ¬ PoolMem p wp T d (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The frame's words that the publication writes and `drain`'s job reads: the closure's environment
at `F + 136` (the tasks' `Vec` at `F + 56`, `dst`'s at `F + 104`), its address at `F + 96`; `dst`'s
`Vec` `{C, dp, C}` at `F + 104`. -/
structure PFrame (F : BitVec 64) (C : Nat) (dp : BitVec 64) (d : DataMem) : Prop where
  data : WordAt d (slot F 96) 8 (slot F 136).toNat
  dcap : WordAt d (slot F 104) 8 C
  dptr : WordAt d (slot F 112) 8 dp.toNat
  dlen : WordAt d (slot F 120) 8 C
  tasks : WordAt d (slot F 136) 8 (slot F 56).toNat
  dst : WordAt d (slot F 144) 8 (slot F 104).toNat

/-- The frame's bytes the publication writes (`Tbl.fws`): the job's words at `F + 96` to `F + 152`
(but the parts' end at `F + 128`, which only `KECCAK` writes), the task count's, the lock's
address's, ... -/
def frameW (t : Tbl) (F : BitVec 64) (q : BitVec 64) : Prop :=
  ∃ w ∈ t.fws, InRange (slot F w.1) w.2 q

/-- The job's task count `n` where the lock reads it: R15, or a frame word (`Tbl.nSlot`). -/
def PNAt (t : Tbl) (F : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  match t.nSlot with
  | some o => WordAt m.dmem (slot F o) 8 n
  | none => reg m .r15 = BitVec.ofNat 64 n ∧ n < 2 ^ 64

/-- `IN_TASK`'s address `it` at the job: R12, or the frame's word at `F + 8` (`KECCAK`); `XOR`'s job
computes it (`__tls_get_addr`). -/
def ItAt (t : Tbl) (F it : BitVec 64) (m : MachineData) : Prop :=
  if t = .kec then WordAt m.dmem (slot F 8) 8 it.toNat else if t = .xor then True else reg m .r12 = it

/-- The dispatch lock's address `p + 536`: in the frame's word at `Tbl.lockSlot`, or RBX (`KECCAK`). -/
def LockAt (t : Tbl) (F p : BitVec 64) (m : MachineData) : Prop :=
  if t = .kec then reg m .rbx = p + BitVec.ofNat 64 poolDispatchLock
  else WordAt m.dmem (slot F t.lockSlot) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat

end

section
variable [Host]

/-- The job (`.LBB507_254` for `SET`): RSP the frame, `IN_TASK`'s address (`ItAt`), the chunks `C`
(`Tbl.rC`), RAX `dst`; the tasks' count `n` at `F + 72`; memory `d0`. -/
def PStart (t : Tbl) (k : Nat) (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 0) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧ ItAt t F it st.data ∧
    reg st.data t.rC = BitVec.ofNat 64 C ∧ C < 2 ^ 64 ∧ reg st.data .rax = dp ∧ st.data.dmem = d0 ∧
    WordAt d0 (slot F 72) 8 n

/-- `IN_TASK` at `it` set in memory `d`; for `XOR`, whose job computes `IN_TASK`'s address, that
address in the frame's word at `F + 8`. -/
def ItSet (t : Tbl) (F it : BitVec 64) (d : DataMem) : Prop :=
  WordAt d it 1 1 ∧ (t = .xor → WordAt d (slot F 8) 8 it.toNat)

/-- What the publication's states share, memory `d` from `d0`: RSP the frame, the direction flag
clear, the frame's words written, `IN_TASK` set (`ItSet`), memory kept and changed only in the
frame's words, `IN_TASK` and `W`. -/
def PAt (t : Tbl) (F it : BitVec 64) (C : Nat) (dp : BitVec 64) (d0 : DataMem) (W : BitVec 64 → Prop)
    (m : MachineData) : Prop :=
  reg m .rsp = F ∧ m.df = false ∧ PFrame F C dp m.dmem ∧ ItSet t F it m.dmem ∧
    Kept d0 m.dmem ∧ SameOutside d0 m.dmem (fun q ↦ frameW t F q ∨ InRange it 1 q ∨ W q)

/-- With fewer than two tasks or threads, to the inline path (`Tbl.lInline`). -/
def PInline (t : Tbl) (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! t.lInline ∧ (n < 2 ∨ T < 2) ∧ PAt t F it C dp d0 (fun _ ↦ False) st.data ∧
    PNAt t F n st.data

/-- At `POOL` (`Tbl.pPool`): two tasks and two threads at least. -/
def P25 (t : Tbl) (k : Nat) (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + t.pPool) ∧ 2 ≤ n ∧ 2 ≤ T ∧ PAt t F it C dp d0 (fun _ ↦ False) st.data ∧
    PNAt t F n st.data

/-- The `Pool` at `p` after the publication, in memory `d` from `d0`: `entry` and `exited` `0`, the
dispatch lock taken (`1`), its bytes but at the publication's offsets (`PubOff`) as in `d0`. -/
def PoolPub (p : BitVec 64) (d0 d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolEntry) 8 0 ∧ WordAt d (p + BitVec.ofNat 64 poolExited) 8 0 ∧
    WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1 ∧
    ∀ i < poolBytes, ¬ PubOff i → d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)

/-- The job's words in the `Pool` at `p`: the environment `data`, table `t`'s vtable, `n` tasks,
the counter `0`. -/
def PJob [Kraken.Labels] (t : Tbl) (p data : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 t.vt.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n ∧ WordAt d (p + BitVec.ofNat 64 poolCounter) 8 0

/-- At the wake loop (`Tbl.lWake`): the job published in the `Pool` at `p` (`Tbl.rPool`), `24 T`
(`Tbl.rWEnd`), the dispatch lock's address (`LockAt`), the `Pool` as the publication leaves it. -/
def PWake0 (t : Tbl) (F it : BitVec 64) (n C : Nat) (dp p wp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! t.lWake ∧ 2 ≤ T ∧
    PAt t F it C dp d0 (InRange p poolBytes) st.data ∧ reg st.data t.rPool = p ∧
    reg st.data t.rWEnd = BitVec.ofNat 64 (24 * T) ∧ PJob t p (slot F 96) n st.data.dmem ∧
    WordAt st.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    LockAt t F p st.data ∧ PoolPub p d0 st.data.dmem

end

/-! ## The frame's words -/

theorem Tbl.lockSlot_le (t : Tbl) : t.lockSlot + 8 ≤ 168 := by cases t <;> decide

theorem Tbl.fws_le (t : Tbl) : ∀ w ∈ t.fws, w.1 + w.2 ≤ 168 := by
  cases t <;> simp [Tbl.fws]

theorem Tbl.nSlot_le : ∀ {t : Tbl} {o : Nat}, t.nSlot = some o → o + 16 ≤ 176
  | .set, _, h | .kec, _, h => by cases h; decide
  | .xor, _, h | .mul, _, h | .deref, _, h | .jump, _, h => by cases h

/-- A byte of the frame's region at an offset the table's writes cover is one of them. -/
def Tbl.FwOff (t : Tbl) (i : Nat) : Prop := ∃ w ∈ t.fws, w.1 + 8 ≤ i ∧ i < w.1 + 8 + w.2

instance (t : Tbl) (i : Nat) : Decidable (t.FwOff i) :=
  inferInstanceAs (Decidable (∃ w ∈ t.fws, w.1 + 8 ≤ i ∧ i < w.1 + 8 + w.2))

/-- The frame's written bytes are the frame's. -/
theorem frameW_frame {t : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : frameW t F q) :
    InRange F 168 q := by
  have hs : ∀ {o n : Nat}, o + n ≤ 168 → InRange (slot F o) n q → InRange F 168 q := fun {o n} hon hin ↦ by
    rw [← addr_of_sub' (slot F o) q]
    exact slot_inRange (by unfold InRange at hin; omega) hF.hi
  obtain ⟨w, hw, h⟩ := h
  exact hs (t.fws_le w hw) h

theorem frameW_low {t : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : frameW t F q) : low F S q :=
  hF.low_of_frame (frame_of_inRange hF (frameW_frame hF h))

theorem frameW_of_off {t : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F)
    (hq : InRange (F - 8#64) 176 q) (h : t.FwOff (q - (F - 8#64)).toNat) : frameW t F q := by
  obtain ⟨w, hw, h⟩ := h
  have := t.fws_le w hw
  exact ⟨w, hw, (frame_off_iff hF (by omega) hq).mpr (by omega)⟩

theorem off_of_frameW {t : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F)
    (h : frameW t F q) : InRange (F - 8#64) 176 q ∧ t.FwOff (q - (F - 8#64)).toNat := by
  have hq := frame_of_inRange hF (frameW_frame hF h)
  refine ⟨hq, ?_⟩
  obtain ⟨w, hw, h⟩ := h
  have := t.fws_le w hw
  exact ⟨w, hw, (frame_off_iff hF (by omega) hq).mp h⟩

/-- The frame's words survive a change of memory that keeps the frame's bytes from `F + 96` to
`F + 152`. -/
theorem PFrame.of_agree {F : BitVec 64} {C : Nat} {dp : BitVec 64} {d d' : DataMem}
    (h : PFrame F C dp d)
    (hag : ∀ o i, 96 ≤ o → o + i < 152 →
      d'.get? (slot F o + BitVec.ofNat 64 i) = d.get? (slot F o + BitVec.ofNat 64 i)) :
    PFrame F C dp d' :=
  ⟨h.data.of_agree fun i hi ↦ hag _ _ (by omega) (by omega),
    h.dcap.of_agree fun i hi ↦ hag _ _ (by omega) (by omega), h.dptr.of_agree fun i hi ↦ hag _ _ (by omega) (by omega),
    h.dlen.of_agree fun i hi ↦ hag _ _ (by omega) (by omega), h.tasks.of_agree fun i hi ↦ hag _ _ (by omega) (by omega),
    h.dst.of_agree fun i hi ↦ hag _ _ (by omega) (by omega)⟩

/-! ## The job's head -/

/-- A condition of a walk's leaf, by its place in the leaf's conditions. -/
theorem condsOk_get [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} {i : Nat} {c : SBool × Bool}
    (h : CondsOk env cs) (hc : cs[i]? = some c) : c.1.eval env = c.2 :=
  mem_of_allOf h (List.mem_of_getElem? hc)

/-- `IN_TASK` set: a nested dispatch. -/
def pubIt : SBool := .not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))

/-- `TOPOLOGY` not yet initialized. -/
def pubTopo : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0))

/-- Fewer than two tasks. -/
def pubN : SBool := .cmp .ult .W64 (.load 0 80 8) (.lit 2)

/-- Fewer than two threads. -/
def pubT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

/-- The task count as the job's head leaves it: at `Tbl.nSlot`, or R15. -/
def NPost (t : Tbl) (S' : SState) : Prop :=
  match t.nSlot with
  | some o => wroteAt 0 (o + 8) 8 (.load 0 80 8) S'.mem = true
  | none => S'.reg .r15 = some (.load 0 80 8)

instance (t : Tbl) (S' : SState) : Decidable (NPost t S') := by
  unfold NPost; split <;> infer_instance

/-- The job's head's state after its three live leaves: the frame's words and `IN_TASK` written,
RSP the frame; the task count (`NPost`). -/
abbrev PubPost (t : Tbl) (S' : SState) : Prop :=
  writesIn [0, 1] S' = true ∧ keepsOff 0 176 t.headRanges S'.mem = true ∧
    wroteAt 0 (96 + 8) 8 (.ptr 0 144) S'.mem = true ∧ wroteAt 0 (104 + 8) 8 (.reg t.rC) S'.mem = true ∧
    wroteAt 0 (112 + 8) 8 (.reg .rax) S'.mem = true ∧ wroteAt 0 (120 + 8) 8 (.reg t.rC) S'.mem = true ∧
    wroteAt 0 (136 + 8) 8 (.ptr 0 64) S'.mem = true ∧ wroteAt 0 (144 + 8) 8 (.ptr 0 112) S'.mem = true ∧
    wroteAt 1 0 1 (.lit 1) S'.mem = true ∧ S'.reg .rsp = some (.ptr 0 8) ∧ NPost t S'

/-- The job's head's writes are the publication's. -/
theorem Tbl.head_sub (t : Tbl) (i : Nat) (h : ∃ ab ∈ t.headRanges, ab.1 ≤ i ∧ i < ab.2) : t.FwOff i := by
  unfold Tbl.FwOff
  cases t <;> simp [Tbl.headRanges, Tbl.fws] at h ⊢ <;> omega

/-- The job's head's start state but for `KECCAK` and `XOR`: R12 `IN_TASK`. -/
theorem pubS_std {t : Tbl} (h1 : t ≠ .xor) (h2 : t ≠ .kec) :
    pubS t = initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [(topologyLabel, 2)] := by
  cases t <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- The job's head's leaves: `IN_TASK` set or `TOPOLOGY` uninitialized, ruled out; fewer than two
tasks or threads, to the inline path; else to `POOL`. -/
theorem Tbl.pub_ok : ∀ t : Tbl, t ≠ .xor →
    t.pub0.conds[0]? = some (pubIt, true) ∧ t.pub0.stop.noRet ∧ t.pub1.conds[0]? = some (pubTopo, true) ∧
    t.pub1.stop.noRet ∧
    (t.pub2.conds[0]? = some (pubN, true) ∧ t.pub2.stop = .out t.lInline ∧ PubPost t t.pub2.S) ∧
    (t.pub3.conds[0]? = some (pubT, true) ∧ t.pub3.stop = .out t.lInline ∧ PubPost t t.pub3.S) ∧
    t.pub4.conds[0]? = some (pubT, false) ∧ t.pub4.conds[1]? = some (pubN, false) ∧
      t.pub4.stop = .at t.pPool ∧ PubPost t t.pub4.S
  | .mul, _ | .set, _ | .deref, _ | .jump, _ | .kec, _ => by leaf_facts
  | .xor, h => absurd rfl h

section
variable [Host]

theorem pub_head (t : Tbl) (ht : t ≠ .xor) {k : Nat} (hp : Placed t.pseg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp : BitVec 64} {d0 : DataMem}
    (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0) {st : MachineState}
    (h : PStart t k F it n C dp d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ P25 t k F it n C dp T d0 st' ∨
      PInline t F it n C dp T d0 st') st := by
  obtain ⟨hpc, hrsp, hdf, hit, hr13, hC64, hrax, hd0, hn⟩ := h
  obtain ⟨f0c, f0r, f1c, f1r, ⟨f2c, f2s, f2p⟩, ⟨f3c, f3s, f3p⟩, f4c, f4c', f4s, f4p⟩ := Tbl.pub_ok t ht
  have hF := hy.frame
  have hpub := hy.pub
  have hn64 : n < 2 ^ 64 := lt_of_wordAt hn
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts hpub.topo
  have hitLow : ∀ i < 1, ¬ low F S (it + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy.lowPub _ hl (.inr (.inl (inRange_off0 hi (by decide))))
  have htopoLow : ∀ i < topoBytes, ¬ low F S (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy.lowPub _ hl (.inl (.inl (inRange_off0 hi (by decide))))
  have hitTopo : Apart it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hpub.itStatics (e ▸ .inl (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (it, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hmem : env.mem0 = d0 := hd0
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ by
        show (st.data.dmem.get? _).isSome = true; rw [hd0]; exact (hy.lowOk _ (hF.frame_low hi)).1,
        hF.noWrap⟩,
      ⟨by show Mapped st.data.dmem _ 1; rw [hd0]; exact hpub.inTask.1, it.isLt⟩,
      ⟨by show Mapped st.data.dmem _ topoBytes; rw [hd0]; exact TopologyAt.mapped hpub.topo,
        hpub.topoNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) hitLow
      · exact hF.apart (by decide) htopoLow
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) hitLow)
      · exact hitTopo
  have hm0 : Match env (pubS t) st.data := by
    by_cases hk : t = .kec
    · subst hk
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
      · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp, fb_add8]
      · show env.load 0 16 8 = it + BitVec.ofInt 64 0
        have hit' : WordAt st.data.dmem (slot F 8) 8 it.toNat := hit
        rw [frame_load rfl rfl hit', ofNat_toNat', add_ofInt_zero]
    · rw [pubS_std ht hk]
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp, fb_add8]
      · show reg st.data .r12 = it + BitVec.ofInt 64 0
        have hit' : reg st.data .r12 = it := by
          have := hit; unfold ItAt at this; simpa [hk, ht] using this
        rw [hit', add_ofInt_zero]
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (it + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero, hd0]; exact hpub.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0; rw [hd0]
                  exact TopologyAt.once hpub.topo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [hd0, add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
                  rw [hd0]; exact heff)
  have hL80 : env.load 0 80 8 = BitVec.ofNat 64 n := frame_load rfl rfl (by rw [hmem]; exact hn)
  have c_it : pubIt.eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : pubTopo.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : pubN.eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (env.load 0 80 8) (BitVec.ofNat 64 2) = _
    rw [hL80, ult_apply hn64 (by decide)]
  have c_T : pubT.eval env = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    have hT64 := hy.tlt
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The memory after the walk: the frame's words and `IN_TASK` written.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → PubPost t S' →
      reg d .rsp = F ∧ d.df = false ∧ PFrame F C dp d.dmem ∧ ItSet t F it d.dmem ∧ Kept d0 d.dmem ∧
        SameOutside d0 d.dmem (fun q ↦ frameW t F q ∨ InRange it 1 q ∨ False) ∧ PNAt t F n d := by
    intro S' d hm ⟨hwi, hfw, w96, w104, w112, w120, w136, w144, wit, hsp, hN⟩
    replace w96 := wroteAt_get w96
    replace w104 := wroteAt_get w104
    replace w112 := wroteAt_get w112
    replace w120 := wroteAt_get w120
    replace w136 := wroteAt_get w136
    replace w144 := wroteAt_get w144
    replace wit := wroteAt_get wit
    have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
    have hr13' : ((Sym.reg t.rC).eval env).toNat = C := by
      show (reg st.data t.rC).toNat = C
      rw [hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
    have hp : ∀ (x : Int) (o : Nat), BitVec.ofInt 64 x = 8#64 + BitVec.ofNat 64 o →
        (Sym.ptr 0 x).eval env = slot F o := fun x o h ↦ fb_ofInt F o h
    refine ⟨(hm.regs .rsp _ hsp).trans (fb_add8 F), hm.df.trans hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      hd0 ▸ hm.kept_ro hwf, fun q hq ↦ ?_, ?_⟩
    · have := frame_write hm hb0 (o := 96) (by omega) w96
      rwa [hp 144 136 (by decide)] at this
    · have := frame_write hm hb0 (o := 104) (by omega) w104
      rwa [hr13'] at this
    · have := frame_write hm hb0 (o := 112) (by omega) w112
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm hb0 (o := 120) (by omega) w120
      rwa [hr13'] at this
    · have := frame_write hm hb0 (o := 136) (by omega) w136
      rwa [hp 64 56 (by decide)] at this
    · have := frame_write hm hb0 (o := 144) (by omega) w144
      rwa [hp 112 104 (by decide)] at this
    · refine ⟨?_, fun h ↦ absurd h ht⟩
      have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) wit)
        (by show (BitVec.ofNat 64 1).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
    · simp only [or_false, not_or] at hq
      obtain ⟨hqf, hqit⟩ := hq
      refine (frame_same hm hwf hb0 (rs := [1]) hwi
        (P := fun i ↦ ∃ ab ∈ t.headRanges, ab.1 ≤ i ∧ i < ab.2)
        (fun i hi hP ↦ keepsOff_none hfw hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
        (fun hin hP ↦ ?_) fun r hr b sz hb hin ↦ ?_).trans
        (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hmem)
      · exact hqf (frameW_of_off hF hin (t.head_sub _ hP))
      · rw [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hqit hin
    · unfold NPost at hN
      unfold PNAt
      split at hN
      · next o ho =>
        have := frame_write hm hb0 (o := o) (t.nSlot_le ho) (wroteAt_get hN)
        rwa [show (Sym.load 0 80 8).eval env = env.load 0 80 8 from rfl, hL80, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn64] at this
      · next ho =>
        exact ⟨(hm.regs .r15 _ hN).trans hL80, hn64⟩
  refine walk_then hp (Tbl.wPub t ht) hwf ⟨retOk_of_noRet f0r, retOk_of_noRet f1r,
    retOk_of_noRet (by rw [f2s]; rfl), retOk_of_noRet (by rw [f3s]; rfl), retOk_of_noRet (by rw [f4s]; rfl), trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs f0c
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs f1c
    rw [c_topo] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f2c
    rw [f2s] at hpc'
    rw [c_n] at hc1
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f2p
    exact .done _ (.inr ⟨hpc', .inl (of_decide_eq_true hc1), ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩)
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f3c
    rw [f3s] at hpc'
    rw [c_T] at hc1
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f3p
    exact .done _ (.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega), ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩)
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f4c
    have hc2 := condsOk_get hcs f4c'
    rw [f4s] at hpc'
    rw [c_T] at hc1
    rw [c_n] at hc2
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f4p
    exact .done _ (.inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega, ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩)

/-! ## The dispatch lock and the job's words -/

/-! ## Writes only at given ranges -/

omit [Host] in
/-- No write of region `r` covers byte `i` where every write of `r` is at a range `ok` holds of,
none of which holds `i`. -/
theorem findWrite_none_of_all {r i : Nat} {ok : Nat → Nat → Bool} :
    ∀ {ws : List Write}, ws.all (fun w ↦ w.r != r || ok w.off (w.off + w.n)) = true →
      (∀ a b, ok a b = true → ¬ (a ≤ i ∧ i < b)) → findWrite r i ws = none
  | [], _, _ => rfl
  | w :: ws, h, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold findWrite
    split
    · next hw =>
      exfalso
      obtain ⟨h1, h2, h3⟩ := hw
      have := h.1
      simp only [h1, bne_self_eq_false, Bool.false_or] at this
      exact hi _ _ this ⟨h2, h3⟩
    · exact findWrite_none_of_all h.2 hi

/-- The publication's ranges of the `Pool` (`PubOff`'s). -/
def pubRanges (a b : Nat) : Bool :=
  [(0, 8), (128, 136), (256, 264), (384, 392), (512, 520), (520, 528), (528, 536), (536, 540)].contains (a, b)

omit [Host] in
/-- A `Pool` byte that a walk (the `Pool` its region `r`, from `p`) leaves at an offset no write covers. -/
theorem pool_same [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {p : BitVec 64} (hb : env.regions[r]? = some (p, poolBytes)) {ok : Nat → Nat → Bool}
    (hall : S'.mem.all (fun w ↦ w.r != r || ok w.off (w.off + w.n)) = true) {i : Nat} (hi : i < poolBytes)
    (hok : ∀ a b, ok a b = true → ¬ (a ≤ i ∧ i < b)) :
    d'.dmem.get? (p + BitVec.ofNat 64 i) = env.mem0.get? (p + BitVec.ofNat 64 i) := by
  have := hm.mem r p poolBytes hb i hi
  unfold memByte at this
  rw [findWrite_none_of_all hall hok] at this
  exact this

omit [Host] in
/-- A word of `n ≤ 8` bytes that a walk wrote with a literal. -/
theorem wordAt_lit [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz o n v : Nat} (hb : env.regions[r]? = some (b, sz)) (hon : o + n ≤ sz)
    (hw : wroteAt r o n (.lit v) S'.mem = true) (hv : v < 256 ^ n) (hn : n ≤ 8) :
    WordAt d'.dmem (b + BitVec.ofNat 64 o) n v := by
  refine wordAt_of_digits hv fun i hi ↦ ?_
  have := hm.bytesAt_write hb hon (wroteAt_get hw) i (by rw [List.length_map, List.length_range]; exact hi)
  rw [this]
  simp only [List.getElem_map, List.getElem_range, Sym.eval, byteOf]
  congr 2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
    omega), show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]


/-! ### The dispatch lock's leaves -/

/-- `POOL` not yet initialized. -/
def lockOnce : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0))

/-- A thread panicking. -/
def lockPanic : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
  (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0))

/-- The lock poisoned. -/
def lockPoison : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
  (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0))

/-- No workers. -/
def lockLen : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)

/-- The workers' array's bytes, `24 T`. -/
def lockE24 : Sym := .bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))

/-- One worker. -/
def lock24 : SBool := (SBool.cmp .eq .W64 lockE24 (.lit 24)).not

/-- The dispatch lock taken. -/
def lockCas : SBool := .cmp .eq .W32 (.lit 0) (.load 3 536 4)

/-- The lock's address as the lock's walk leaves it: in RBX (`KECCAK`), or in its frame word. -/
def LockW (t : Tbl) (S' : SState) : Prop :=
  if t = .kec then S'.reg .rbx = some (.bin .add .W64 (.load 1 0 8) (.lit 536))
  else wroteAt 0 (t.lockSlot + 8) 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) S'.mem = true

instance (t : Tbl) (S' : SState) : Decidable (LockW t S') := by
  unfold LockW; split <;> infer_instance

/-- The lock's leaf: the lock's address at `Tbl.lockSlot`, the `Pool`'s job words and counters
written, `entry` and `exited` `0`, the lock `1`, the `Pool` written only at the publication's
offsets; R13 the `Pool`, RBX `24 T`. -/
abbrev LockPost (t : Tbl) (S' : SState) : Prop :=
  writesIn [0, 3] S' = true ∧ keepsOff 0 176 [t.lockRange] S'.mem = true ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg t.rPool = some (.load 1 0 8) ∧ S'.reg t.rWEnd = some lockE24 ∧
    wroteAt 3 512 8 (.ptr 0 104) S'.mem = true ∧ wroteAt 3 520 8 (.label t.vtLabel) S'.mem = true ∧
    wroteAt 3 528 8 t.nSym S'.mem = true ∧ wroteAt 3 128 8 (.lit 0) S'.mem = true ∧
    untouched 3 poolWorkers 8 S'.mem = true ∧
    LockW t S' ∧ wroteAt 3 256 8 (.lit 0) S'.mem = true ∧ wroteAt 3 384 8 (.lit 0) S'.mem = true ∧
    wroteAt 3 536 4 (.lit 1) S'.mem = true ∧
    S'.mem.all (fun w ↦ w.r != 3 || pubRanges w.off (w.off + w.n)) = true

omit [Host] in
/-- The lock's leaves: `POOL` uninitialized, a panic, the lock poisoned, no workers, one worker, the
lock contended: ruled out; else to the wake loop. -/
theorem Tbl.lock_ok : ∀ t : Tbl,
    t.lock0.conds[0]? = some (lockOnce, true) ∧ t.lock0.stop.noRet ∧
    t.lock1.conds[0]? = some (lockPanic, true) ∧ t.lock1.stop.noRet ∧
    t.lock2.conds[0]? = some (lockPoison, true) ∧ t.lock2.stop.noRet ∧
    t.lock3.conds[0]? = some (lockLen, true) ∧ t.lock3.stop.noRet ∧
    (t.lock4.stop = .out t.lWake ∧ LockPost t t.lock4.S) ∧
    t.lock5.conds[0]? = some (lock24, false) ∧ t.lock5.stop.noRet ∧
    t.lock6.conds[0]? = some (lockCas, false) ∧ t.lock6.stop.noRet
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

omit [Host] in
theorem Tbl.lockSlot_cases (t : Tbl) : t.lockSlot + 8 ≤ 96 ∨ 152 ≤ t.lockSlot := by cases t <;> decide

omit [Host] in
/-- The lock's walk's frame writes are apart from the job's words and in the frame. -/
theorem Tbl.lockRange_out (t : Tbl) : t.lockRange.2 ≤ 104 ∨ 160 ≤ t.lockRange.1 := by cases t <;> decide

omit [Host] in
theorem Tbl.lockRange_le (t : Tbl) : t.lockRange.2 ≤ 176 := by cases t <;> decide

omit [Host] in
/-- The lock's frame write is off the word at `F + 8`. -/
theorem Tbl.lockRange_out8 (t : Tbl) : t.lockRange.2 ≤ 16 ∨ 24 ≤ t.lockRange.1 := by cases t <;> decide

omit [Host] in
theorem Tbl.lockRange_sub (t : Tbl) (i : Nat) (h : t.lockRange.1 ≤ i ∧ i < t.lockRange.2) : t.FwOff i := by
  unfold Tbl.FwOff
  cases t <;> simp [Tbl.lockRange, Tbl.lockSlot, Tbl.fws] at h ⊢ <;> omega

omit [Host] in
/-- The frame's word at `o`'s byte `i`, at its offset in the walks' frame region. -/
theorem off_slot (F : BitVec 64) {o i : Nat} (h : o + 8 + i < 2 ^ 64) :
    (slot F o + BitVec.ofNat 64 i - (F - 8#64)).toNat = o + 8 + i := by
  rw [← slot_add, BitVec.add_comm (F - 8#64), BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Host] in
/-- The task count as the lock's walk reads it. -/
theorem nSym_eval [Kraken.Labels] {t : Tbl} {F : BitVec 64} {n : Nat} {m : MachineData} {env : Env}
    (hb : env.base 0 = F - 8#64) (hm : env.mem0 = m.dmem) (hr : env.regs .r15 = reg m .r15)
    (h : PNAt t F n m) : t.nSym.eval env = BitVec.ofNat 64 n := by
  unfold PNAt at h
  unfold Tbl.nSym
  split at h
  · next o ho =>
    rw [ho]
    exact frame_load hb rfl (hm ▸ h)
  · next ho =>
    rw [ho]
    show env.regs .r15 = _
    rw [hr]
    exact h.1

theorem pub_lock (t : Tbl) {k : Nat} (hp : Placed t.pseg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp p wp : BitVec 64}
    {d0 : DataMem} (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0) (hpp : PPool t S F it cell p wp T σ d0)
    {st : MachineState} (h : P25 t k F it n C dp T d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ PWake0 t F it n C dp p wp T d0 st') st := by
  obtain ⟨hpc, hn2, hT2, ⟨hrsp, hdf, hfr, hit1, hk0, hs0⟩, hN⟩ := h
  obtain ⟨l0c, l0r, l1c, l1r, l2c, l2r, l3c, l3r, ⟨l4s, l4p⟩, l5c, l5r, l6c, l6r⟩ := Tbl.lock_ok t
  have hF := hy.frame
  have hpub := hy.pub
  have hpa := hpp.pre.pool
  set d := st.data.dmem with hd
  -- Memory off the frame and `IN_TASK` is the job's.
  have hag : ∀ q, ¬ low F S q → ¬ InRange it 1 q → d.get? q = d0.get? q := fun q hl hi ↦
    hs0 q fun h ↦ by
      rcases h with h | h | h
      · exact hl (frameW_low hF h)
      · exact hi h
      · exact h
  have hstat : ∀ q, Statics q → d.get? q = d0.get? q := fun q hq ↦
    hag q (fun hl ↦ hy.lowPub q hl (.inl hq)) fun hi ↦ hpub.itStatics (eq_of_inRange_one hi ▸ hq)
  have hpool : ∀ q, PoolMem p wp T d0 q → d.get? q = d0.get? q := fun q hq ↦
    hag q (hpp.lowPool q hq) fun hi ↦ hpp.pre.itApart (eq_of_inRange_one hi ▸ hq)
  have hP : ∀ i < poolBytes, PoolMem p wp T d0 (p + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (inRange_off0 hi (by decide))
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi (by decide)))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_off0 hi (by decide)))
  have hwP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d0 (p + BitVec.ofNat 64 o) m v →
      WordAt d (p + BitVec.ofNat 64 o) m v := fun hom hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]; exact hpool _ (hP _ (by omega))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (p, poolBytes)] with roRegions := [1, 2] }
  have hmem : env.mem0 = d := rfl
  have hfm : Mapped d (F - 8#64) 176 := fun i hi ↦ hk0 _ (hy.lowOk _ (hF.frame_low hi)).1
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩,
      ⟨fun i hi ↦ hk0 _ (PoolAt.staticMapped hpa i hi), hpub.poolNw⟩,
      ⟨fun i hi ↦ hk0 _ (hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi), hpub.panicNw⟩,
      ⟨fun i hi ↦ hk0 _ ((PoolAt.bytes hpa).1 i hi), (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (F - 8#64) 176 (addrOf poolLabel) poolStaticBytes :=
      hF.apart (by decide) fun i hi hl ↦ hy.lowPub _ hl (.inl (hPS i hi))
    have h02 : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8 :=
      hF.apart (by decide) fun i hi hl ↦ hy.lowPub _ hl (.inl (hGS i hi))
    have h03 : Apart (F - 8#64) 176 p poolBytes :=
      hF.apart (by decide) fun i hi hl ↦ hpp.lowPool _ (hP i hi) hl
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics (.inl hin) (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics (.inl hin) (hGS i hi)
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = p := by
    rw [eval_load (v := p.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 p.toNat
      rw [add_ofNat_zero]
      exact hpa.1.of_agree fun i hi ↦ hstat _ (by rw [← add_ofNat_zero (addrOf poolLabel), add_ofNat_add_ofNat]; exact hPS _ (by unfold poolStaticBytes; omega))),
      ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 :=
    eval_load (hpa.2.1.of_agree fun i hi ↦ hstat _ (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
      exact hPS _ (by unfold poolStaticBytes; omega)))
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [add_ofNat_zero]
      exact (PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat _ (hGS i hi))
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (hwP (by decide) (PoolAt.lock hpa))
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (hwP (by decide) (PoolAt.poison hpa))
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 T := eval_load (hwP (by decide) (PoolAt.workers hpa).2)
  have h24 : 24 * T < 2 ^ 64 := mul24_lt (by have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have c_once : lockOnce.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : lockCas.eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_panic : lockPanic.eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : lockPoison.eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  have c_len : lockLen.eval env = decide (T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
      (BitVec.ofNat 64 0) = _
    rw [hLlen, and_self_apply, eq_apply hy.tlt (by decide)]
  have e24 : lockE24.eval env = BitVec.ofNat 64 (24 * T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), mul_apply, add_ofNat_apply]
    congr 1
    omega
  have c_24 : lock24.eval env = !decide (T = 1) := by
    show (!CmpOp.apply .eq .W64 (lockE24.eval env) (BitVec.ofNat 64 24)) = _
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_inj_iff, decide_eq_decide]
    omega
  refine walk_then hp (Tbl.wLock t) hwf ⟨retOk_of_noRet l0r, retOk_of_noRet l1r, retOk_of_noRet l2r,
    retOk_of_noRet l3r, retOk_of_noRet (by rw [l4s]; rfl), retOk_of_noRet l5r, retOk_of_noRet l6r, trivial⟩
    hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l0c
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l1c
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l2c
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l3c
    rw [c_len] at hc1
    have := of_decide_eq_true hc1; omega
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    rw [l4s] at hpc'
    obtain ⟨hwi, hfw, l4sp, l4r13, l4rbx, w512, w520, w528, w128, u576, wlk, w256, w384, w536, wall⟩ := l4p
    have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hls := t.lockSlot_le
    have hlr := t.lockRange_le
    -- Memory off the lock's walk's frame writes and the `Pool` is as before.
    have hsame : ∀ q, (InRange (F - 8#64) 176 q →
        ¬ (t.lockRange.1 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < t.lockRange.2)) →
        ¬ InRange p poolBytes q → d'.dmem.get? q = d.get? q :=
      fun q h1 h2 ↦ frame_same hm' hwf hb0 (rs := [3]) hwi (P := fun i ↦ t.lockRange.1 ≤ i ∧ i < t.lockRange.2)
        (fun i hi hP ↦ keepsOff_none hfw hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; exact hP))
        (fun hin hP ↦ h1 hin hP)
        (fun r hr b sz hb hin ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact h2 hin)
    have hpw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v t.lock4.S.mem = true →
        WordAt d'.dmem (p + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have hframe : ∀ o i, 96 ≤ o → o + i < 152 →
        d'.dmem.get? (slot F o + BitVec.ofNat 64 i) = d.get? (slot F o + BitVec.ofNat 64 i) := by
      intro o i ho hoi
      refine hsame _ (fun _ hin ↦ ?_) fun hin ↦ hpp.lowPool _ (.inl hin) (hF.slot_low (by omega))
      rw [off_slot F (by omega)] at hin
      have := t.lockRange_out
      omega
    have hd'it : ∀ q, InRange it 1 q → d'.dmem.get? q = d.get? q := fun q hq ↦ by
      rw [eq_of_inRange_one hq]
      have hii : InRange it 1 it := inRange_off0 (a := it) (n := 1) (i := 0) (by decide) (by decide) |> fun h ↦ by
        rwa [add_ofNat_zero] at h
      refine hsame _ (fun hin _ ↦ hy.lowPub it (hF.low_of_frame hin) (.inr (.inl hii)))
        fun hin ↦ hpp.pre.itApart (.inl hin)
    have h8 : ∀ i < 8, d'.dmem.get? (slot F 8 + BitVec.ofNat 64 i) = d.get? (slot F 8 + BitVec.ofNat 64 i) := by
      intro i hi
      refine hsame _ (fun _ hin ↦ ?_) fun hin ↦ hpp.lowPool _ (.inl hin) (hF.slot_low (by omega))
      rw [off_slot F (by omega)] at hin
      have := t.lockRange_out8
      omega
    refine .done _ ⟨hpc', hT2, ⟨(hm'.regs .rsp _ l4sp).trans (fb_add8 F), hm'.df.trans hdf,
      hfr.of_agree hframe, ⟨hit1.1.of_agree fun i hi ↦ hd'it _ (inRange_off0 hi (by decide)),
        fun hx ↦ (hit1.2 hx).of_agree h8⟩,
      fun q hq ↦ hm'.kept_ro hwf q (hk0 q hq), fun q hq ↦ ?_⟩, (hm'.regs t.rPool _ l4r13).trans hLp,
      (hm'.regs t.rWEnd _ l4rbx).trans e24, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [not_or] at hq
      obtain ⟨hqf, hqit, hqp⟩ := hq
      rw [hsame q (fun hin hP ↦ hqf (frameW_of_off hF hin (t.lockRange_sub _ hP))) hqp]
      exact hs0 q (by simp only [not_or]; exact ⟨hqf, hqit, id⟩)
    · have := hpw (o := 512) (v := .ptr 0 104) (by decide) w512
      rwa [show (Sym.ptr 0 104).eval env = slot F 96 from fb_ofInt F 96 (by decide)] at this
    · exact hpw (o := 520) (v := .label t.vtLabel) (by decide) w520
    · have := hpw (o := 528) (v := t.nSym) (by decide) w528
      have hn64 : n < 2 ^ 64 := by
        unfold PNAt at hN
        split at hN
        · exact lt_of_wordAt hN
        · exact hN.2
      rwa [nSym_eval rfl rfl rfl hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    · exact hpw (o := 128) (v := .lit 0) (by decide) w128
    · exact wordAt_untouched hm' hb3 (o := poolWorkers) (by decide) u576
        (hwP (by decide) (PoolAt.workers hpa).1)
    · have e : (Sym.bin .add .W64 (.load 1 0 8) (.lit 536)).eval env = p + BitVec.ofNat 64 poolDispatchLock := by
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [hLp, add_apply]
        rfl
      unfold LockW at wlk
      unfold LockAt
      split at wlk
      · next hk => simp only [hk, ↓reduceIte]; exact (hm'.regs .rbx _ wlk).trans e
      · next hk =>
        simp only [hk, ↓reduceIte]
        have := frame_write hm' hb0 (o := t.lockSlot) (by omega) (wroteAt_get wlk)
        rwa [e] at this
    · refine ⟨wordAt_lit hm' hb3 (o := 256) (by decide) w256 (by decide) (by decide),
        wordAt_lit hm' hb3 (o := 384) (by decide) w384 (by decide) (by decide),
        wordAt_lit hm' hb3 (o := 536) (by decide) w536 (by decide) (by decide), fun i hi hPo ↦ ?_⟩
      rw [pool_same hm' hb3 (ok := pubRanges) wall hi (fun a b hab hab' ↦ hPo (by
        simp only [pubRanges, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
          beq_iff_eq, Prod.mk.injEq] at hab
        unfold PubOff; omega)), hmem]
      exact hpool _ (hP _ hi)
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l5c
    rw [c_24] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs l6c
    rw [c_lock] at hc1; cases hc1

end

/-! ## The wake loop -/

/-- The wake loop's end test: the counter's end against the next counter. -/
def wEnd (t : Tbl) : SBool := .cmp .eq .W64 (.reg t.rWEnd) (.bin .add .W64 (.lit 24) (.reg t.rCnt))

/-- A worker's `Once` word not `0`: not started. -/
def wOnce : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0))

/-- The worker's parker word not `-1`: not parked. -/
def wPark : SBool := .not (.cmp .eq .W32 (.load 2 0 4) (.lit 18446744073709551615))

/-- The wake loop's registers its leaves keep: the `Pool`'s, the counter's end, the workers' array,
`syscall`'s; `KECCAK`'s RBX, the dispatch lock's address. -/
def Tbl.wkeep (t : Tbl) : List Reg64 := [t.rPool, t.rWEnd, t.rArr, t.rSys] ++ if t = .kec then [.rbx] else []

/-- The registers `rs` as at the walk's start. -/
abbrev Keeps (S : SState) (rs : List Reg64) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

/-- The wake loop's and `drain`'s call's leaves' stops: to `drain`'s call (`Tbl.lCall`), a worker's
head (11), a parked started worker (18), the futex wake (30), `drain` (`Tbl.pRet`). -/
theorem Tbl.wset_ws : ∀ t : Tbl, t.wset = [t.wset0.withStop (.at 11)]
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.wake_ws : ∀ t : Tbl, t.wake = [t.wake0.withStop (.out t.lCall), t.wake1.withStop (.at 11),
    t.wake2.withStop (.out t.lCall), t.wake3.withStop (.at 11), t.wake4.withStop (.at 18)]
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.park_ws : ∀ t : Tbl, t.park = [t.park0.withStop (.out t.lCall), t.park1.withStop (.at 11),
    t.park2.withStop (.callAt (.reg t.rSys) 30)]
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.woke_ws : ∀ t : Tbl, t.woke = [t.woke0.withStop (.out t.lCall), t.woke1.withStop (.at 11)]
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.call_ws : ∀ t : Tbl, t.call = [t.call0.withStop (.call drainLabel t.pRet)]
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.wseg_label : ∀ t : Tbl, t.wseg[0]? = some (.label t.lWake)
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.pseg_label : ∀ t : Tbl, t.pseg[t.pCall]? = some (.label t.lCall)
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

/-- The wake loop's setup's leaf: the counter `0`, its end `24 T - 24`, the workers' array and
`syscall`'s address loaded, the `Pool` and `KECCAK`'s RBX kept. -/
theorem Tbl.wset_ok : ∀ t : Tbl,
    t.wset0.S.mem = [] ∧ t.wset0.S.reg .rsp = some (.reg .rsp) ∧ t.wset0.S.reg t.rCnt = some (.lit 0) ∧
    t.wset0.S.reg t.rWEnd = some (.bin .add .W64 (.lit 18446744073709551592) (.reg t.rWEnd)) ∧
    t.wset0.S.reg t.rArr = some (.load 0 576 8) ∧ t.wset0.S.reg t.rPool = some (.ptr 0 0) ∧
    t.wset0.S.reg t.rSys = some (.load 1 0 8) ∧ (t = .kec → t.wset0.S.reg .rbx = some (.reg .rbx))
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

/-- A worker's head's leaves: past the last, to `drain`'s call; else the next worker's head, or, its
`Once` word `0`, to its wake. -/
theorem Tbl.wake_ok : ∀ t : Tbl,
    (t.wake0.S.mem = [] ∧ Keeps t.wake0.S (.rsp :: t.wkeep)) ∧
    (t.wake1.conds[0]? = some (wEnd t, false) ∧ t.wake1.S.mem = [] ∧ Keeps t.wake1.S (.rsp :: t.wkeep) ∧
      t.wake1.S.reg t.rCnt = some (.bin .add .W64 (.lit 24) (.reg t.rCnt))) ∧
    (t.wake2.S.mem = [] ∧ Keeps t.wake2.S (.rsp :: t.wkeep)) ∧
    (t.wake3.conds[0]? = some (wEnd t, false) ∧ t.wake3.S.mem = [] ∧ Keeps t.wake3.S (.rsp :: t.wkeep) ∧
      t.wake3.S.reg t.rCnt = some (.bin .add .W64 (.lit 24) (.reg t.rCnt))) ∧
    (t.wake4.conds[0]? = some (wOnce, false) ∧ t.wake4.S.mem = [] ∧
      Keeps t.wake4.S (.rsp :: t.rCnt :: t.wkeep))
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

/-- A parked started worker's leaves: its parker word exchanged; not parked, to `drain`'s call or the
next worker's head; parked, the futex wake `syscall(202, parker, 129, 1)`. -/
theorem Tbl.park_ok : ∀ t : Tbl,
    (t.park0.S.reg .rsp = some (.ptr 0 8) ∧ Keeps t.park0.S t.wkeep) ∧
    (t.park1.conds[0]? = some (wEnd t, false) ∧ t.park1.S.reg .rsp = some (.ptr 0 8) ∧
      Keeps t.park1.S t.wkeep ∧ t.park1.S.reg t.rCnt = some (.bin .add .W64 (.lit 24) (.reg t.rCnt))) ∧
    t.park0.S = t.park1.S ∧
    (writesIn [2] t.park0.S = true ∧ writesIn [0, 2] t.park2.S = true ∧
      keepsOff 0 176 [(0, 8)] t.park2.S.mem = true ∧ t.park2.S.reg .rsp = some (.ptr 0 0) ∧
      t.park2.S.reg .rdi = some (.lit 202) ∧ t.park2.S.reg .rdx = some (.lit 129) ∧
      Keeps t.park2.S (t.rCnt :: t.wkeep))
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

/-- The futex wake's return's leaves: past the last worker, to `drain`'s call; else the next worker's
head. -/
theorem Tbl.woke_ok : ∀ t : Tbl,
    (t.woke0.S.mem = [] ∧ Keeps t.woke0.S (.rsp :: t.wkeep)) ∧
    (t.woke1.conds[0]? = some (wEnd t, false) ∧ t.woke1.S.mem = [] ∧ Keeps t.woke1.S (.rsp :: t.wkeep) ∧
      t.woke1.S.reg t.rCnt = some (.bin .add .W64 (.lit 24) (.reg t.rCnt)))
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

/-- `drain`'s call's leaf: `drain(p)`, the return address pushed, the `Pool`'s register and RBX kept;
`KECCAK`'s R13 `CLOSED` (`2^63`), which its join ors into `entry`. -/
theorem Tbl.call_ok : ∀ t : Tbl,
    writesIn [0] t.call0.S = true ∧ keepsOff 0 176 [(0, 8)] t.call0.S.mem = true ∧
    t.call0.S.reg .rsp = some (.ptr 0 0) ∧ t.call0.S.reg .rdi = some (.reg t.rPool) ∧
    t.call0.S.reg t.rPool = some (.reg t.rPool) ∧ (t = .kec → t.call0.S.reg .rbx = some (.reg .rbx)) ∧
    (t = .kec → t.call0.S.reg .r13 = some (.lit 9223372036854775808))
  | .xor | .mul | .set | .deref | .jump | .kec => by leaf_facts

/-- The wake loop's registers are callee-saved. -/
theorem Tbl.wkeep_saved : ∀ t : Tbl, ∀ r ∈ t.rCnt :: t.wkeep, calleeSaved r = true
  | .xor | .mul | .set | .deref | .jump | .kec => by decide

/-- The futex wake's stack: `Sw` bytes below the return slot at `F - 8`, and the slot. -/
def wakeSt (F : BitVec 64) (Sw : Nat) : BitVec 64 → Prop :=
  InRange (F - 8#64 - BitVec.ofNat 64 Sw) (Sw + 8)

theorem wakeSt_low {S Sw : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S) (h : wakeSt F Sw q) :
    low F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  unfold wakeSt at h
  unfold low
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h2]
  omega

/-- The return slot's bytes are the wake's stack. -/
theorem ret_wakeSt {S Sw : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S)
    (hq : InRange (F - 8#64) 176 q) (h8 : (q - (F - 8#64)).toNat < 8) : wakeSt F Sw q := by
  have h1 := hF.fb
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq'
  unfold InRange at hq
  unfold wakeSt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]
  rw [BitVec.toNat_sub, h1] at h8
  omega

section
variable [Kraken.Labels]

/-- What the wake loop takes, its start's memory `d1`: the frame's place, the futex wake's stack within
`S`; the pool's array and parker words (`WakeOk`) mapped and apart from the frame; `24 T` a word. -/
structure WCtx (S Sw : Nat) (F p wp : BitVec 64) (T : Nat) (d1 : DataMem) : Prop where
  frame : FrameFit S F
  sw : Sw ≤ S
  wake : WakeOk p wp T d1
  arrMapped : Mapped d1 wp (workerBytes * T)
  lowMapped : ∀ q, low F S q → (d1.get? q).isSome
  arrLow : ∀ q, InRange wp (workerBytes * T) q → ¬ low F S q
  parkLow : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → ∀ j < 4, ¬ low F S (parkerOf d1 wp i + BitVec.ofNat 64 j)
  parkMapped : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → Mapped d1 (parkerOf d1 wp i) 4
  t24 : 24 * T < 2 ^ 64

end

section
variable [Host]

/-- The wake loop's registers (`Tbl.wkeep`): the `Pool` `p`, the counter's end `24 (T - 1)`, the
workers' array `wp`, `syscall`'s address; `KECCAK`'s RBX `lk`. -/
def WRegs (tb : Tbl) (p wp lk : BitVec 64) (T : Nat) (m : MachineData) : Prop :=
  reg m tb.rPool = p ∧ reg m tb.rWEnd = BitVec.ofNat 64 (24 * (T - 1)) ∧ reg m tb.rArr = wp ∧
    reg m tb.rSys = (Kraken.label! "syscall").toBitVec ∧ (tb = .kec → reg m .rbx = lk)

/-- Worker `t + 1`'s head (`.LBB507_291` for `SET`, directive 11), the counter `24 t`: memory woken
from `d1`. -/
def WHead (tb : Tbl) (kw : Nat) (F p wp lk : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (kw + 11) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data tb.rCnt = BitVec.ofNat 64 (24 * t) ∧ WRegs tb p wp lk T st.data ∧
    Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- Worker `t + 1` parked and started (directive 18). -/
def WPark (tb : Tbl) (kw : Nat) (F p wp lk : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (kw + 18) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data tb.rCnt = BitVec.ofNat 64 (24 * t) ∧ WRegs tb p wp lk T st.data ∧
    Woken wp T (wakeSt F Sw) d1 st.data.dmem ∧ WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0

/-- The workers woken, at `drain`'s call's block (`Tbl.lCall`). -/
def WDone (tb : Tbl) (F p wp lk : BitVec 64) (T Sw : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Kraken.label! tb.lCall ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    WRegs tb p wp lk T st.data ∧ Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- The wake loop's registers, kept by a leaf that keeps `Tbl.wkeep`. -/
theorem WRegs.keep [Kraken.Labels] {tb : Tbl} {p wp lk : BitVec 64} {T : Nat} {m d : MachineData}
    (hk : ∀ r ∈ tb.wkeep, reg d r = reg m r) (h : WRegs tb p wp lk T m) : WRegs tb p wp lk T d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have mem : ∀ r ∈ [tb.rPool, tb.rWEnd, tb.rArr, tb.rSys], r ∈ tb.wkeep := fun r hr ↦
    List.mem_append_left _ hr
  exact ⟨(hk _ (mem _ (by simp))).trans h1, (hk _ (mem _ (by simp))).trans h2,
    (hk _ (mem _ (by simp))).trans h3, (hk _ (mem _ (by simp))).trans h4,
    fun e ↦ (hk .rbx (List.mem_append_right _ (by simp [e]))).trans (h5 e)⟩

omit [Host] in
theorem keeps_regs [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {rs : List Reg64}
    (hm : Match env S d) (hk : Keeps S rs) : ∀ r ∈ rs, reg d r = env.regs r := fun r hr ↦
  hm.regs r _ (hk r hr)

end

section
variable [Host]

/-- **The wake loop's setup** (`.LBB507_289` for `SET`): the workers' array, `syscall`'s address, to
worker 1. -/
theorem wake0 (tb : Tbl) {kw : Nat} (hp : Placed tb.wseg kw) {S Sw : Nat}
    {F it : BitVec 64} {n C : Nat}
    {dp p wp : BitVec 64} {T : Nat} {d0 : DataMem} {st : MachineState}
    (h : PWake0 tb F it n C dp p wp T d0 st) (hc : WCtx S Sw F p wp T st.data.dmem)
    (hpool : Mapped st.data.dmem p poolBytes ∧ NoWrap p poolBytes)
    (hgot : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat ∧
      NoWrap (gotAddr "syscall") 8) :
    Eventually (step1 Host.exe)
      (WHead tb kw F p wp (p + BitVec.ofNat 64 poolDispatchLock) T Sw 0 st.data.dmem) st := by
  obtain ⟨hpc, hT2, ⟨hrsp, hdf, -⟩, hr13, hrbx, -, hw576, hlk, -⟩ := h
  obtain ⟨f0, fsp, fcnt, fend, farr, fpool, fsys, frbx⟩ := Tbl.wset_ok tb
  have hw := Tbl.wWset tb
  rw [Tbl.wset_ws tb] at hw
  let env : Env := { Env.ofMachine st.data [(p, poolBytes), (gotAddr "syscall", 8)] with roRegions := [0, 1] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨hpool, ⟨hgot.1.1, hgot.2⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env (wake0S tb) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data tb.rPool = p + BitVec.ofInt 64 0
    rw [hr13, add_ofInt_zero]
  have hpc0 : st.pc = Host.addrOf (kw + 0) := hpc.trans (hp.label (j := 0) (Tbl.wseg_label tb))
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf f0
  refine .done _ ⟨hpc', by omega, (hm'.regs .rsp _ fsp).trans hrsp, hm'.df.trans hdf,
    hm'.regs _ _ fcnt, ⟨(hm'.regs _ _ fpool).trans (by show p + BitVec.ofInt 64 0 = p; rw [add_ofInt_zero]),
      ?_, ?_, ?_, fun hk ↦ ?_⟩, by rw [hd]; exact Woken.refl _ _ _ _⟩
  · refine (hm'.regs _ _ fend).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data tb.rWEnd) = _
    rw [hrbx, add_apply]
    have := hc.t24
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine (hm'.regs _ _ farr).trans ?_
    show env.load 0 576 8 = wp
    rw [eval_load (v := wp.toNat) hw576, ofNat_toNat']
  · refine (hm'.regs _ _ fsys).trans ?_
    show env.load 1 0 8 = _
    rw [eval_load (v := (Kraken.label! "syscall").toBitVec.toNat)
      (by show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _; rw [add_ofNat_zero]; exact hgot.1),
      ofNat_toNat']
  · have hl : reg st.data .rbx = p + BitVec.ofNat 64 poolDispatchLock := by
      unfold LockAt at hlk; simp only [hk, ↓reduceIte] at hlk; exact hlk
    exact (hm'.regs _ _ (frbx hk)).trans hl

end

section
variable [Host]

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker or past the last;
parked and started, to its wake. -/
theorem wake_head (tb : Tbl) {kw : Nat} (hp : Placed tb.wseg kw) {S Sw : Nat} {F p wp lk : BitVec 64}
    {T t : Nat} {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) {st : MachineState}
    (h : WHead tb kw F p wp lk T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead tb kw F p wp lk T Sw (t + 1) d1 st' ∨
      WPark tb kw F p wp lk T Sw t d1 st' ∨ WDone tb F p wp lk T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hr12, hwr, hwk⟩ := h
  obtain ⟨⟨f0m, f0k⟩, ⟨f1c, f1m, f1k, f1n⟩, ⟨f2m, f2k⟩, ⟨f3c, f3m, f3k, f3n⟩, ⟨f4c, f4m, f4k⟩⟩ := Tbl.wake_ok tb
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_low hc.frame hc.sw hq)
  have harr := hwk.array hc.wake hst
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    have := hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
    exact this
  let env : Env := { Env.ofMachine st.data [(wAddr wp (t + 1), 24)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨⟨hbm, wAddr_noWrap ht hc.wake.array⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env (wakeS tb) st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data tb.rArr) (reg st.data tb.rCnt) = wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
    rw [hwr.2.2.1, hr12, add_apply, wAddr_alias]
  have c_end : (wEnd tb).eval env = decide (t + 2 = T) := end_eval hc.t24 ht hwr.2.1 hr12
  -- A leaf that keeps the wake loop's registers.
  have kp : ∀ {S' : SState} {d : MachineData}, Match env S' d → Keeps S' (.rsp :: tb.wkeep) →
      reg d .rsp = F ∧ WRegs tb p wp lk T d := fun hm hk ↦
    ⟨(keeps_regs hm hk .rsp (by simp)).trans hrsp,
      hwr.keep fun r hr ↦ keeps_regs hm hk r (List.mem_cons_of_mem _ hr)⟩
  have done : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      d.pc = Kraken.label! tb.lCall → Keeps S' (.rsp :: tb.wkeep) → WDone tb F p wp lk T Sw d1 d :=
    fun hm hmem hpc' hk ↦ ⟨hpc', (kp hm hk).1, hm.df.trans hdf, (kp hm hk).2,
      by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  have next : ∀ {S' : SState} {d : MachineState} {b : Bool}, Match env S' d.data → S'.mem = [] →
      d.pc = Host.addrOf (kw + 11) → Keeps S' (.rsp :: tb.wkeep) →
      S'.reg tb.rCnt = some (.bin .add .W64 (.lit 24) (.reg tb.rCnt)) → (wEnd tb).eval env = b →
      b = false → WHead tb kw F p wp lk T Sw (t + 1) d1 d := fun hm hmem hpc' hk hn hc1 hb ↦ by
    subst hb
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact ⟨hpc', by omega, (kp hm hk).1, hm.df.trans hdf, (hm.regs _ _ hn).trans (cnt_next hr12),
      (kp hm hk).2, by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  have hw := Tbl.wWake tb
  rw [Tbl.wake_ws tb] at hw
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' f0m hpc' f0k)))
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    exact .done _ (.inl (next hm' f1m hpc' f1k f1n (condsOk_get hcs f1c) rfl))
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' f2m hpc' f2k)))
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    exact .done _ (.inl (next hm' f3m hpc' f3k f3n (condsOk_get hcs f3c) rfl))
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f4c
    have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf f4m
    -- The worker's `Once` word is `0`.
    set w := wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 8) 4 with hw
    have hw32 : w < 2 ^ 32 := wordOf_lt' _ _ 4
    have hL : env.load 0 8 4 = BitVec.ofNat 64 w := load_eq_wordOf' env 0 8 4
    have hc1' : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4))
        (BitVec.ofNat 64 0)) = false := hc1
    rw [hL, and32_self_apply hw32, eq32_apply hw32 (by decide)] at hc1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1'
    have honce : WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0 := by
      have e : onceAddr wp (t + 1) = wAddr wp (t + 1) + BitVec.ofNat 64 8 := by
        rw [wAddr, add_ofNat_add_ofNat]; rfl
      rw [e]
      exact ⟨fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact hbm _ (by omega), hc1'⟩
    have hk' : Keeps _ (.rsp :: tb.wkeep) := fun r hr ↦ f4k r (by
      rcases List.mem_cons.mp hr with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    exact .done _ (.inr (.inl ⟨hpc', ht, (kp hm' hk').1, hm'.df.trans hdf,
      (keeps_regs hm' f4k tb.rCnt (by simp)).trans hr12, (kp hm' hk').2,
      by rw [hd]; exact hwk, by rw [hd]; exact honce⟩))

end

section
variable [Host]

/-- **A parked started worker's wake**: its parker word exchanged with `1` and, where it was `-1`, a
futex wake (`FutexWakeSpec`); to the next worker or past the last. -/
theorem wake_park (tb : Tbl) {kw : Nat} (hp : Placed tb.wseg kw) {S Sw : Nat} {F p wp lk : BitVec 64}
    {T t : Nat} {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) (hwake : FutexWakeSpec Sw) {st : MachineState}
    (h : WPark tb kw F p wp lk T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead tb kw F p wp lk T Sw (t + 1) d1 st' ∨
      WDone tb F p wp lk T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hr12, hwr, hwk, honce⟩ := h
  obtain ⟨⟨f0sp, f0k⟩, ⟨f1c, f1sp, f1k, f1n⟩, e01, ⟨f0w, f2w, f2o, f2sp, f2di, f2dx, f2k⟩⟩ := Tbl.park_ok tb
  obtain ⟨⟨g0m, g0k⟩, ⟨g1c, g1m, g1k, g1n⟩⟩ := Tbl.woke_ok tb
  have hF := hc.frame
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_low hc.frame hc.sw hq)
  have harr := hwk.array hc.wake hst
  have honce1 : WordAt d1 (onceAddr wp (t + 1)) 4 0 := once_congr ht (fun q hq ↦ (harr q hq).symm) honce
  have hpk : parkerOf st.data.dmem wp (t + 1) = parkerOf d1 wp (t + 1) := parkerOf_congr ht harr
  obtain ⟨hpkNw, hpkA⟩ := hc.wake.parker (t + 1) ht honce1
  have hpkLow := hc.parkLow (t + 1) ht honce1
  have hpkMap := hc.parkMapped (t + 1) ht honce1
  rw [← hpk] at hpkNw hpkA hpkLow hpkMap
  set pk := parkerOf st.data.dmem wp (t + 1) with hpkdef
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    have := hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
    exact this
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (wAddr wp (t + 1), 24), (pk, 4)] (fun _ ↦ 0)
    (Host.addrOf (kw + 30)).toBitVec with roRegions := [1] }
  have h01 : Apart (F - 8#64) 176 (wAddr wp (t + 1)) 24 :=
    hF.apart (by decide) fun i hi hl ↦ hc.arrLow _ (wAddr_inRange ht hi) hl
  have h02 : Apart (F - 8#64) 176 pk 4 := hF.apart (by decide) fun i hi hl ↦ hpkLow i hi hl
  have h21 : Apart pk 4 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (hpkA ((wAddr wp (t + 1) + BitVec.ofNat 64 i) - pk).toNat hin).2
      rw [addr_of_sub'] at this
      exact this (wAddr_inRange ht hi)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hwk.1 _ (hc.lowMapped _ (hF.frame_low hi)), hF.noWrap⟩,
      ⟨hbm, wAddr_noWrap ht hc.wake.array⟩, ⟨fun i hi ↦ hwk.1 _ (hpkMap i hi), hpkNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h02
      · exact h21
  have hm0 : Match env (parkS tb) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show BinOp.apply .add .W64 (reg st.data tb.rArr) (reg st.data tb.rCnt) =
        wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
      rw [hwr.2.2.1, hr12, add_apply, wAddr_alias]
    · show env.load 1 0 8 = pk + BitVec.ofInt 64 (-40)
      rw [load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 0) 8) =
        parkerOf st.data.dmem wp (t + 1) + BitVec.ofInt 64 (-40)
      rw [add_ofNat_zero]
      unfold parkerOf
      rw [BitVec.add_assoc, show BitVec.ofNat 64 threadParker + BitVec.ofInt 64 (-40) = 0#64 by decide,
        BitVec.add_zero]
  have c_end : (wEnd tb).eval env = decide (t + 2 = T) := end_eval hc.t24 ht hwr.2.1 hr12
  -- The exchange: the parker word written, nothing else.
  have xchg : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      Woken wp T (wakeSt F Sw) d1 d.dmem := fun hm hwi ↦
    Woken.step hwk hc.wake hst ht honce (hm.kept_ro hwf) fun q hq ↦
      get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin)
  have hw := Tbl.wPark tb
  rw [Tbl.park_ws tb] at hw
  refine walk_then hp hw hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr ⟨hpc', (hm'.regs .rsp _ f0sp).trans (fb_add8 F), hm'.df.trans hdf,
      hwr.keep (keeps_regs hm' f0k), xchg hm' f0w⟩)
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f1c
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ f1sp).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs _ _ f1n).trans (cnt_next hr12), hwr.keep (keeps_regs hm' f1k),
      xchg hm' (e01 ▸ f0w)⟩)
  · -- The futex wake.
    rintro ⟨dm, pcm⟩ ⟨hm', -, hpc'⟩
    have hwi := f2w
    have hfw := f2o
    have hwm : Woken wp T (wakeSt F Sw) d1 dm.dmem :=
      Woken.step hwk hc.wake hst ht honce (hm'.kept_ro hwf) fun q hq ↦
        frame_same hm' hwf rfl (rs := [2]) hwi (P := fun i ↦ i < 8)
          (fun i hi hP ↦ keepsOff_none hfw hi (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
          (fun hin hP ↦ hq (.inr (ret_wakeSt hF hc.sw hin hP)))
          (fun r hr b sz hb hin ↦ by
            rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin))
    have hrspm : rspOf dm = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) f2sp).trans (add_ofInt_zero _)
    have ht15 : Int64.ofBitVec ((Sym.reg tb.rSys).eval env) = Kraken.label! "syscall" := by
      show Int64.ofBitVec (reg st.data tb.rSys) = _
      rw [hwr.2.2.2.1]
      rfl
    have hfb := hF.fb
    have hlo := hF.lo
    have hhi := hF.hi
    have hsw := hc.sw
    have hstk : StackOk dm Sw := by
      refine ⟨by rw [hrspm, hfb]; omega, by rw [hrspm, hfb]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hwm.1 _ (hc.lowMapped _ (wakeSt_low hF hc.sw (inRange_off0 hi (by have := F.isLt; omega))))
    have hrdi : (reg dm .rdi).toNat = 202 := by rw [show reg dm .rdi = _ from hm'.regs .rdi _ f2di]; rfl
    have hrdx : (reg dm .rdx).toNat = 129 := by rw [show reg dm .rdx = _ from hm'.regs .rdx _ f2dx]; rfl
    refine callAt_leaf (env := env) hpc' (l := "syscall") ht15 hwake
      ⟨⟨hstk, hrdi, .inr hrdx⟩, hm'.df.trans hdf⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
    obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
    have hw2 : Woken wp T (wakeSt F Sw) d1 st2.data.dmem := hwm.of_st hsv.2 fun q hq' ↦ hso q fun hs ↦ hq' (by
      unfold scratch at hs
      rw [hrspm] at hs
      unfold wakeSt InRange at *
      omega)
    have hk : ∀ r ∈ tb.rCnt :: tb.wkeep, reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r (tb.wkeep_saved r hr)).trans (keeps_regs hm' f2k r hr)
    have hwr2 : WRegs tb p wp lk T st2.data := hwr.keep fun r hr ↦ hk r (List.mem_cons_of_mem _ hr)
    have hr12' : reg st2.data tb.rCnt = BitVec.ofNat 64 (24 * t) := (hk _ (by simp)).trans hr12
    have hrsp2' : reg st2.data .rsp = F := by
      show rspOf st2.data = F
      rw [hrsp2, hrspm, BitVec.sub_add_cancel]
    let env2 : Env := Env.ofMachine st2.data []
    have c_end2 : (wEnd tb).eval env2 = decide (t + 2 = T) := end_eval hc.t24 ht hwr2.2.1 hr12'
    have hwo := Tbl.wWoke tb
    rw [Tbl.woke_ws tb] at hwo
    refine walk_then hp hwo (Env.wf_nil st2.data).toWFRo ⟨trivial, trivial, trivial⟩ hpc2 (match_nil st2.data)
      ⟨?_, ?_, trivial⟩
    · rintro st3 ⟨hm3, -, hpc3⟩
      have hd3 := hm3.dmem_eq_ro (Env.wf_nil st2.data).toWFRo g0m
      exact .done _ (.inr ⟨hpc3, (keeps_regs hm3 g0k .rsp (by simp)).trans hrsp2', hm3.df.trans hdf2,
        hwr2.keep fun r hr ↦ keeps_regs hm3 g0k r (List.mem_cons_of_mem _ hr), by rw [hd3]; exact hw2⟩)
    · rintro ⟨d3, pc3⟩ ⟨hm3, hcs, hpc3⟩
      have hc1 := condsOk_get hcs g1c
      rw [c_end2] at hc1
      have := of_decide_eq_false hc1
      have hd3 := hm3.dmem_eq_ro (Env.wf_nil st2.data).toWFRo g1m
      exact .done _ (.inl ⟨hpc3, by omega, (keeps_regs hm3 g1k .rsp (by simp)).trans hrsp2', hm3.df.trans hdf2,
        (hm3.regs _ _ g1n).trans (cnt_next hr12'),
        hwr2.keep fun r hr ↦ keeps_regs hm3 g1k r (List.mem_cons_of_mem _ hr), by rw [hd3]; exact hw2⟩)

/-- **The wake loop**, from worker `t + 1`: past the last worker, at `drain`'s call. -/
theorem wake_loop (tb : Tbl) {kw : Nat} (hp : Placed tb.wseg kw) {S Sw : Nat} {F p wp lk : BitVec 64}
    {T : Nat} {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) (hwake : FutexWakeSpec Sw) :
    ∀ m t, T - t = m → ∀ st, WHead tb kw F p wp lk T Sw t d1 st →
      Eventually (step1 Host.exe) (WDone tb F p wp lk T Sw d1) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm st h
    have ht := h.2.1
    refine Eventually.bind (wake_head tb hp hc h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by omega) (t + 1) rfl st1 h1
    · refine Eventually.bind (wake_park tb hp hc hwake h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact ih _ (by omega) (t + 1) rfl st2 h2
      · exact .done _ h2
    · exact .done _ h1

end

/-! ## `drain`'s call -/

section
variable [Kraken.Labels]

/-- What the publication writes, from the job's memory `d0`: the frame's words, `IN_TASK`, the
`Pool`, the started workers' parker words, the futex wake's stack and the return slot. -/
def pubW (t : Tbl) (F : BitVec 64) (Sw : Nat) (it p wp : BitVec 64) (T : Nat) (d0 : DataMem) (q : BitVec 64) :
    Prop :=
  frameW t F q ∨ InRange it 1 q ∨ InRange p poolBytes q ∨ Parkers wp T d0 q ∨ wakeSt F Sw q

end

/-- The frame's words are above the futex wake's stack. -/
theorem slot_not_wakeSt {S Sw : Nat} {F : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S) {o i : Nat}
    (hoi : o + i < 168) : ¬ wakeSt F Sw (slot F o + BitVec.ofNat 64 i) := by
  have h1 := hF.fb
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  have e2 : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + (o + i) := by
    unfold slot; rw [add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)]
  unfold wakeSt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e2]
  omega

section
variable [Host]

/-- What the join after `drain` reads, at `drain`'s call `m`, from the memory `d0` before the
publication: the `Pool` in `Tbl.rPool`, the `Pool` as `JoinAt` states and, but at the publication's
offsets, as in `d0`; the workers' array and the statics as in `d0`. -/
def PJoin [Kraken.Labels] (t : Tbl) (p wp : BitVec 64) (T : Nat) (d0 : DataMem) (m : MachineData) : Prop :=
  reg m t.rPool = p ∧ JoinAt p m.dmem ∧
    (∀ i < poolBytes, ¬ PubOff i → m.dmem.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)) ∧
    (∀ q, InRange wp (workerBytes * T) q → m.dmem.get? q = d0.get? q) ∧
    ∀ q, Statics q → m.dmem.get? q = d0.get? q

/-- **At `drain`'s call**, `drain(p)`: the return address `Tbl.pRet`, RSP the return slot, `drain`'s
precondition for table `t`'s job of `n` tasks (environment `F + 96`) with the counter at `0`, the
runtime's state, the frame's words, the dispatch lock's address (`LockAt`),
`IN_TASK` set; memory kept, changed only in `pubW`; what the join reads (`PJoin`). -/
def PCall (t : Tbl) (k Sd : Nat) (rt : Runtime) (σ : RtState) (F it cell : BitVec 64) (n C : Nat)
    (dp p wp : BitVec 64) (T w0 Sw : Nat) (d0 : DataMem) (st : MachineState) : Prop :=
  st.pc = Kraken.label! drainLabel ∧ retOf st.data = Host.addrOf (k + t.pRet) ∧ reg st.data .rsp = F - 8#64 ∧
    reg st.data .rdi = p ∧ DrainPre Sd T (appendJob t.kind (slot F 96) t.vt n) cell 0 w0 st.data ∧
    RtAt rt σ st.data.dmem ∧ PFrame F C dp st.data.dmem ∧ ItSet t F it st.data.dmem ∧
    Kept d0 st.data.dmem ∧ SameOutside d0 st.data.dmem (pubW t F Sw it p wp T d0) ∧
    LockAt t F p st.data ∧ PJoin t p wp T d0 st.data

/-- The wake loop's context from the job's hypotheses, at the wake loop's start `m1`. -/
theorem wctx_of {t : Tbl} {rt : Runtime} {S Sw Sd : Nat} {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState}
    {C : Nat} {dp p wp : BitVec 64} {d0 : DataMem} (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0)
    (hpp : PPool t S F it cell p wp T σ d0) {m1 : MachineData}
    (hpa : PAt t F it C dp d0 (InRange p poolBytes) m1) :
    (∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d0.get? q) ∧ WCtx S Sw F p wp T m1.dmem := by
  have hF := hy.frame
  have hpool := hpp.pre.pool
  have harrM := (PoolAt.array hpool)
  have hpb := PoolAt.bytes hpool
  have harr : ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d0.get? q := fun q hq ↦
    hpa.2.2.2.2.2 q fun h ↦ by
      have hpm : PoolMem p wp T d0 q := .inr (.inl hq)
      rcases h with h | h | h
      · exact hpp.lowPool q hpm (frameW_low hF h)
      · exact hpp.pre.itApart (eq_of_inRange_one h ▸ hpm)
      · exact not_inRange_of_apart hpp.pre.workers hpb.2 harrM.2 hq h
  have hwake := hpp.pre.wakeOk.of_agree harr
  refine ⟨harr, hF, hy.sw, hwake, fun i hi ↦ hpa.2.2.2.2.1 _ (harrM.1 i hi),
    fun q hq ↦ hpa.2.2.2.2.1 _ (hy.lowOk q hq).1, fun q hq hl ↦ hpp.lowPool q (.inr (.inl hq)) hl,
    fun i hi ho j hj hl ↦ ?_, fun i hi ho j hj ↦ ?_, mul24_lt (by have := harrM.2; unfold NoWrap workerBytes at this; omega)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr] at hl
    exact hpp.lowPool _ (.inr (.inr ⟨i, hi, ho0, inRange_off0 hj (by decide)⟩)) hl
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr]
    exact hpa.2.2.2.2.1 _ (PoolAt.parkerMapped hpool hi ho0 j hj)

/-- **`drain`'s call** (`.LBB507_264`): after the wake loop, `drain(p)`, its precondition met. -/
theorem pub_call (t : Tbl) {k : Nat} (hp : Placed t.pseg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp p wp : BitVec 64}
    {d0 : DataMem} (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0) (hpp : PPool t S F it cell p wp T σ d0)
    {m1 : MachineData} (hpa : PAt t F it C dp d0 (InRange p poolBytes) m1) (hj : PJob t p (slot F 96) n m1.dmem)
    (hlk : LockAt t F p m1) (hpp0 : PoolPub p d0 m1.dmem)
    {st : MachineState} (h : WDone t F p wp (p + BitVec.ofNat 64 poolDispatchLock) T Sw m1.dmem st) :
    Eventually (step1 Host.exe) (fun st' ↦ PCall t k Sd rt σ F it cell n C dp p wp T w0 Sw d0 st' ∧
      (t = .kec → reg st'.data .r13 = BitVec.ofNat 64 closedBit)) st := by
  obtain ⟨harr, hc⟩ := wctx_of (Sw := Sw) hy hpp hpa
  obtain ⟨hpc, hrsp, hdf, hwr, hwk⟩ := h
  have hr13 := hwr.1
  obtain ⟨c0w, c0o, c0sp, c0di, c0k, c0b, c0c⟩ := Tbl.call_ok t
  obtain ⟨-, -, hfr, hit1, hk01, hs01⟩ := hpa
  have hF := hy.frame
  have hpub := hy.pub
  have hpre := hpp.pre
  have hpool := hpre.pool
  have hpb := PoolAt.bytes hpool
  have hst : ∀ q, wakeSt F Sw q → low F S q := fun q hq ↦ wakeSt_low hF hy.sw hq
  have hPlow : ∀ q, InRange p poolBytes q → ¬ low F S q := fun q hq ↦ hpp.lowPool q (.inl hq)
  -- A started worker's parker word in `m1` is one in `d0`.
  have hpk : ∀ q, Parkers wp T m1.dmem q → Parkers wp T d0 q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  set d2 := st.data.dmem
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + t.pRet)).toBitVec
  have hfm : Mapped d2 (F - 8#64) 176 := fun i hi ↦ hwk.1 _ (hk01 _ (hy.lowOk _ (hF.frame_low hi)).1)
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env headS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + t.pCall) := hpc.trans (hp.label (j := t.pCall) (Tbl.pseg_label t))
  have hw := Tbl.wCall t
  rw [Tbl.call_ws t] at hw
  refine walk_then hp hw hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d3, pc3⟩ ⟨hm', -, hpc3, hret3⟩
  -- The call's push wrote the return slot only.
  have h23 : ∀ q, ¬ wakeSt F Sw q → d3.dmem.get? q = d2.get? q := fun q hq ↦
    frame_same hm' hwf.toWFRo rfl (rs := []) c0w (P := fun i ↦ i < 8)
      (fun i hi hP ↦ keepsOff_none c0o hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
      (fun hin hP ↦ hq (ret_wakeSt hF hy.sw hin hP)) (fun r hr ↦ by cases hr)
  have hkeep : ∀ q, ¬ pubW t F Sw it p wp T d0 q → d3.dmem.get? q = d0.get? q := fun q hq ↦ by
    simp only [pubW, not_or] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    rw [h23 q h5, hwk.2 q fun h ↦ h.elim (fun h ↦ h4 (hpk q h)) h5]
    exact hs01 q fun h ↦ h.elim h1 fun h ↦ h.elim h2 h3
  have hk03 : Kept d0 d3.dmem := fun q hq ↦ hm'.kept hwf q (hwk.1 q (hk01 q hq))
  -- What the publication writes is the frame's, `IN_TASK`'s, the pool's or the stack's.
  have hWlow : ∀ q, pubW t F Sw it p wp T d0 q → low F S q ∨ InRange it 1 q ∨ PoolMem p wp T d0 q := by
    intro q hq
    rcases hq with h | h | h | h | h
    · exact .inl (frameW_low hF h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl (hst q h)
  have nW : ∀ q, ¬ low F S q → ¬ InRange it 1 q → ¬ PoolMem p wp T d0 q → ¬ pubW t F Sw it p wp T d0 q :=
    fun q h1 h2 h3 hq ↦ (hWlow q hq).elim h1 fun h ↦ h.elim h2 h3
  have nWstat : ∀ q, Statics q → ¬ pubW t F Sw it p wp T d0 q := fun q hq ↦
    nW q (fun hl ↦ hy.lowPub q hl (.inl hq)) (fun hi ↦ hpub.itStatics (eq_of_inRange_one hi ▸ hq))
      (fun hm ↦ hpre.not_statics hm hq)
  have hrspm : rspOf d3 = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) c0sp).trans (add_ofInt_zero _)
  have hrdi : reg d3 .rdi = p := (hm'.regs .rdi _ c0di).trans hr13
  -- The `Pool`'s bytes are `m1`'s.
  have hP13 : ∀ q, InRange p poolBytes q → d3.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    rw [h23 q fun h ↦ hPlow q hq (hst q h)]
    refine hwk.2 q fun h ↦ h.elim (fun h ↦ ?_) (fun h ↦ hPlow q hq (hst q h))
    obtain ⟨i, hi, ho, hin⟩ := hpk q h
    have := (hpre.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin
    rw [addr_of_sub'] at this
    exact this.1 hq
  have hPw : ∀ {o v : Nat}, o + 8 ≤ poolBytes → WordAt m1.dmem (p + BitVec.ofNat 64 o) 8 v →
      WordAt d3.dmem (p + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦
    hP13 _ (by rw [add_ofNat_add_ofNat]; exact inRange_off0 (by omega) (by decide))
  have hrng := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hal := hy.align
  have hsd := hy.sd
  have hPn : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt m1.dmem (p + BitVec.ofNat 64 o) n v →
      WordAt d3.dmem (p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦
    hP13 _ (by rw [add_ofNat_add_ofNat]; exact inRange_off0 (by omega) (by decide))
  have hP0 : ∀ i < poolBytes, ¬ PubOff i →
      d3.dmem.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i) := fun i hi hP ↦
    (hP13 _ (inRange_off0 hi (by decide))).trans (hpp0.2.2.2 i hi hP)
  refine .done _ ⟨⟨hpc3, hret3, hrspm, hrdi, ?_, ?_, ?_, ?_, hk03, hkeep, ?_,
    (hm'.regs _ _ c0k).trans hr13,
    JoinAt.of_lock hpool hk03 hP0
      (fun i hi ↦ hkeep _ (nWstat _ (.inr (.inr (inRange_off0 hi (by decide)))))) hy.pub.panicNw
      (hPn (by decide) hpp0.1) (hPn (by decide) hpp0.2.1) (hPn (by decide) hpp0.2.2.1), hP0,
    fun q hq ↦ ?_, fun q hq ↦ hkeep q (nWstat q hq)⟩, fun hk ↦ (hm'.regs _ _ (c0c hk)).trans rfl⟩
  · -- `drain`'s precondition.
    show DrainPre Sd T _ cell 0 w0 d3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpub.w0, hm'.df.trans hdf⟩
    · refine ⟨by rw [hrspm, hrng]; omega, by rw [hrspm, hrng]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hk03 _ (hy.lowOk _ (wakeSt_low hF hsd (inRange_off0 hi (by have := F.isLt; omega)))).1
    · rw [hrspm, hrng]; omega
    · exact TopologyAt.of_agree hpub.topo fun i hi ↦ hkeep _ (nWstat _ (.inl (inRange_off0 hi (by decide))))
    · rw [hrdi]; exact hpb.2
    · rw [hrdi]; exact hPw (by decide) hj.2.2.2
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, hPw (by decide) hj.1, hPw (by decide) hj.2.1, hPw (by decide) hj.2.2.1,
        hy.vt.of_agree fun i hi ↦ hkeep _ (nW _ (hy.vtOff i hi).1 (hy.vtOff i hi).2 (hpp.vtPool i hi)), hy.vtNw⟩
      have h0' : slot F 96 = 0#64 := h0
      have := congrArg BitVec.toNat h0'
      rw [hF.slot_toNat (o := 96) (by omega)] at this
      simp at this
    · exact hpub.cellW.of_agree fun i hi ↦ hkeep _ (nW _
        (fun hl ↦ hy.lowPub _ hl (.inr (.inr (inRange_off0 hi (by decide)))))
        (fun hit ↦ hpub.itCell (eq_of_inRange_one hit ▸ inRange_off0 hi (by decide)))
        (hpre.cellApart i hi))
  · exact RtAt.of_same hy.rt hk03 hkeep
      (fun q hq ↦ (hWlow q hq).elim (fun hl ↦ (hy.lowOk q hl).2) fun h ↦ h.elim
        (fun hi ↦ eq_of_inRange_one hi ▸ hpub.itOwn) (hpre.own q))
      (fun l hl i hi hq ↦ (hWlow _ hq).elim (fun hl' ↦ hy.got l hl i hi hl') fun h ↦ h.elim
        (fun hit ↦ hpub.itGot l hl i hi (by
          rw [eq_of_inRange_one hit]; exact inRange_off0 (n := 1) (i := 0) (by decide) (by decide) |>
            fun h ↦ by rwa [add_ofNat_zero] at h)) (hpre.got l hl i hi))
  · refine hfr.of_agree fun o i _ hoi ↦ ?_
    have hnl : ¬ wakeSt F Sw (slot F o + BitVec.ofNat 64 i) := slot_not_wakeSt hF hy.sw (by omega)
    rw [h23 _ hnl]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpp.lowPool _ (hpk _ h).poolMem (hF.slot_low (by omega))) hnl
  · refine ⟨hit1.1.of_agree fun i hi ↦ ?_, fun hx ↦ (hit1.2 hx).of_agree fun i hi ↦ ?_⟩
    swap
    · have hnl : ¬ wakeSt F Sw (slot F 8 + BitVec.ofNat 64 i) := slot_not_wakeSt hF hy.sw (by omega)
      rw [h23 _ hnl]
      exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpp.lowPool _ (hpk _ h).poolMem (hF.slot_low (by omega))) hnl
    have hit : InRange it 1 (it + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hnl : ¬ low F S (it + BitVec.ofNat 64 i) := fun hl ↦ hy.lowPub _ hl (.inr (.inl hit))
    rw [h23 _ fun h ↦ hnl (hst _ h)]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpre.itApart (eq_of_inRange_one hit ▸ (hpk _ h).poolMem))
      fun h ↦ hnl (hst _ h)
  · unfold LockAt at hlk ⊢
    split at hlk
    · next hk =>
      simp only [hk, ↓reduceIte]
      exact (hm'.regs _ _ (c0b hk)).trans (hwr.2.2.2.2 hk)
    rename_i hk
    simp only [hk, ↓reduceIte]
    have hls := t.lockSlot_le
    refine hlk.of_agree fun i hi ↦ ?_
    have hnl : ¬ wakeSt F Sw (slot F t.lockSlot + BitVec.ofNat 64 i) := slot_not_wakeSt hF hy.sw (by omega)
    rw [h23 _ hnl]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpp.lowPool _ (hpk _ h).poolMem (hF.slot_low (by omega))) hnl
  · -- The workers' array: neither the wake's stack nor a parker word, so as `m1`, as `d0`.
    have hnl : ¬ wakeSt F Sw q := fun h ↦ hpp.lowPool q (.inr (.inl hq)) (hst q h)
    rw [h23 q hnl, hwk.2 q fun h ↦ h.elim (fun h ↦ by
        obtain ⟨i, hi, ho, hin⟩ := hpk q h
        have := ((hpre.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin).2
        rw [addr_of_sub'] at this
        exact this hq) hnl]
    exact harr q hq

/-- **The job published, from `POOL`** (`Tbl.pPool`): the dispatch lock, the job's words, the wake loop
and `drain(p)` called with its precondition (`PCall`). -/
theorem pub_pool (t : Tbl) {k kw : Nat} (hp : Placed t.pseg k) (hpw : Placed t.wseg kw)
    {rt : Runtime} {S Sw Sd : Nat} {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat}
    {dp : BitVec 64} {d0 : DataMem} (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0) {p wp : BitVec 64}
    (hpp : PPool t S F it cell p wp T σ d0) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : P25 t k F it n C dp T d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ PCall t k Sd rt σ F it cell n C dp p wp T w0 Sw d0 st' ∧
      (t = .kec → reg st'.data .r13 = BitVec.ofNat 64 closedBit)) st := by
  refine Eventually.bind (pub_lock t hp hy hpp h) fun st2 h2 ↦ ?_
  obtain ⟨harr, hc⟩ := wctx_of (Sw := Sw) hy hpp h2.2.2.1
  have hpa := h2.2.2.1
  have hgot := hy.rt.2.2.1 "syscall" (by simp [runtimeSyms])
  have hgotW : WordAt st2.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgot.1.of_agree fun i hi ↦ hpa.2.2.2.2.2 _ fun h ↦ by
      rcases h with h | h | h
      · exact hy.got "syscall" (by simp [runtimeSyms]) i hi (frameW_low hy.frame h)
      · exact hy.pub.itGot "syscall" (by simp [runtimeSyms]) i hi (by
          rw [eq_of_inRange_one h]; exact inRange_off0 (n := 1) (i := 0) (by decide) (by decide) |>
            fun h ↦ by rwa [add_ofNat_zero] at h)
      · exact hpp.pre.got "syscall" (by simp [runtimeSyms]) i hi (.inl h)
  have hpm : Mapped st2.data.dmem p poolBytes ∧ NoWrap p poolBytes :=
    ⟨fun i hi ↦ hpa.2.2.2.2.1 _ ((PoolAt.bytes hpp.pre.pool).1 i hi), (PoolAt.bytes hpp.pre.pool).2⟩
  refine Eventually.bind (wake0 t hpw h2 hc hpm ⟨hgotW, hgot.2.1⟩) fun st3 h3 ↦ ?_
  refine Eventually.bind (wake_loop t hpw hc hwake _ 0 rfl st3 h3) fun st4 h4 ↦ ?_
  exact pub_call t hp hy hpp hpa h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2 h4

/-- **The job published** (the `SET` dispatch's, from `.LBB507_254`): with two tasks and two threads or
more, the job is in the pool, the workers woken, and `drain(p)` called with its precondition
(`PCall`); else to the inline path (`PInline`). -/
theorem pub_spec (t : Tbl) (ht : t ≠ .xor) {k kw : Nat} (hp : Placed t.pseg k) (hpw : Placed t.wseg kw)
    {rt : Runtime} {S Sw Sd : Nat} {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat}
    {dp : BitVec 64} {d0 : DataMem} (hy : PHyp t rt S Sw Sd F it cell T w0 σ d0) {p wp : BitVec 64}
    (hpool : 2 ≤ T → PPool t S F it cell p wp T σ d0) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : PStart t k F it n C dp d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (2 ≤ T ∧ PCall t k Sd rt σ F it cell n C dp p wp T w0 Sw d0 st' ∧
      (t = .kec → reg st'.data .r13 = BitVec.ofNat 64 closedBit)) ∨ PInline t F it n C dp T d0 st') st := by
  refine Eventually.bind (pub_head t ht hp hy h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact Eventually.mono (pub_pool t hp hpw hy (hpool h1.2.2.1) hwake h1) fun st5 h5 ↦ .inl ⟨h1.2.2.1, h5⟩
  · exact .done _ (.inr h1)

end

/-! ## From the chunks' pointers -/

section
variable [Kraken.Labels]

/-- What the publication takes at the dispatch's entry `m0`, with the bytes `K` that the dispatch
keeps: `F` 16-byte aligned, the futex wake's and `drain`'s stacks within `S`, `num_threads()` a word;
the dispatching thread (`PubPre`) and, for two threads or more, the pool (`PoolPre`), their bytes
kept; the vtable's `call` slot holding the trampoline, kept, apart from `IN_TASK` and the pool. -/
structure PubEntry (t : Tbl) (S Sw Sd : Nat) (F it cell : BitVec 64) (T w0 : Nat) (σ0 : RtState)
    (K : BitVec 64 → Prop) (d : DataMem) : Prop where
  align : F.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  tlt : T < 2 ^ 64
  pub : PubPre T it cell w0 σ0 d
  pubK : ∀ q, PubBytes it cell q → K q
  vt : WordAt d (t.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! t.kind.trampoline).toBitVec.toNat
  vtNw : NoWrap t.vt (vtableCall + 8)
  vtK : ∀ i < 8, K (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  vtIt : ∀ i < 8, ¬ InRange it 1 (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  pool : 2 ≤ T → ∃ p wp, PoolPre p wp T it cell σ0 d ∧ (∀ q, PoolMem p wp T d q → K q) ∧
    ∀ i < 8, ¬ PoolMem p wp T d (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- **The publication's hypotheses at the copy's end**, from the entry's and what the resize kept. -/
theorem PubEntry.phyp {t : Tbl} {rt : Runtime} {S Sw Sd : Nat} {m0 : MachineData} {F it cell hb : BitVec 64}
    {T w0 : Nat} {σ0 σ : RtState} {K : BitVec 64 → Prop} {d : DataMem}
    (he : PubEntry t S Sw Sd F it cell T w0 σ0 K m0.dmem) (hy : RHyp S F K hb) (hr : RsRt rt S m0 F K hb σ d) :
    PHyp t rt S Sw Sd F it cell T w0 σ d ∧
      (2 ≤ T → ∃ p wp, PPool t S F it cell p wp T σ d ∧ ∀ q, PoolMem p wp T d q → K q) := by
  have hit : InRange it 1 it := by simp [InRange]
  refine ⟨⟨hy.frame, he.align, he.sw, he.sd, fun q hq ↦ ⟨(hr.lowOk q hq).1, (hr.lowOk q hq).2.1⟩, hy.got,
    hr.rt, he.pub.of_agree (fun q hq ↦ (hr.keep q (he.pubK q hq)).1)
      (hr.keep it (he.pubK it (.inr (.inl hit)))).2.2.1, he.tlt,
    fun q hl hq ↦ hy.keepLow q (he.pubK q hq) hl,
    he.vt.of_agree fun i hi ↦ (hr.keep _ (he.vtK i hi)).1, he.vtNw,
    fun i hi ↦ ⟨fun hl ↦ hy.keepLow _ (he.vtK i hi) hl, he.vtIt i hi⟩⟩, fun hT ↦ ?_⟩
  obtain ⟨p, wp, hpre, hpK, hvt⟩ := he.pool hT
  have harr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = m0.dmem.get? q := fun q hq ↦
    (hr.keep q (hpK q (.inr (.inl hq)))).1
  have hpm : ∀ q, PoolMem p wp T d q ↔ PoolMem p wp T m0.dmem q := poolMem_congr harr
  refine ⟨p, wp, ⟨hpre.of_agree (fun q hq ↦ (hr.keep q (hq.elim (hpK q) fun hs ↦ he.pubK q (.inl hs))).1)
    (fun q hq ↦ (hr.keep q (hpK q hq)).2.2.1), fun q hq hl ↦ hy.keepLow q (hpK q ((hpm q).mp hq)) hl,
    fun i hi hq ↦ hvt i hi ((hpm _).mp hq)⟩, fun q hq ↦ hpK q ((hpm q).mp hq)⟩

end

section
variable [Host]

omit [Host] in
/-- A table's copy's end and its publication's start are one label. -/
theorem Tbl.job_at : ∀ t : Tbl,
    ∃ l, t.tab.seg[t.tab.iJob]? = some (.label l) ∧ t.pseg[0]? = some (.label l)
  | .xor | .mul | .set | .deref | .jump | .kec => ⟨_, rfl, rfl⟩

omit [Host] in
theorem Tbl.std_or_kec : ∀ t : Tbl, t ≠ .xor → t.Std ∨ t = .kec
  | .mul, _ => .inl (.inl rfl) | .set, _ => .inl (.inr (.inl rfl))
  | .deref, _ => .inl (.inr (.inr (.inl rfl))) | .jump, _ => .inl (.inr (.inr (.inr rfl)))
  | .kec, _ => .inr rfl | .xor, h => absurd rfl h

omit [Host] in
theorem Tbl.Std.ne_xor {t : Tbl} (h : t.Std) : t ≠ .xor := by
  rintro rfl; simp [Tbl.Std] at h

omit [Host] in
theorem Tbl.Std.ne_kec {t : Tbl} (h : t.Std) : t ≠ .kec := by
  rintro rfl; simp [Tbl.Std] at h

omit [Host] in
theorem Tbl.Std.rC {t : Tbl} (h : t.Std) : t.rC = .r13 := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
/-- `KECCAK`'s `IN_TASK`'s address, in the frame's word at `F + 8`. -/
theorem ItAt.kec {F it : BitVec 64} {m : MachineData} (h : WordAt m.dmem (slot F 8) 8 it.toNat) :
    ItAt .kec F it m := h

omit [Host] in
/-- `XOR`'s job: `IN_TASK`'s address is its head's to find. -/
theorem ItAt.xor {F it : BitVec 64} {m : MachineData} : ItAt .xor F it m := by
  unfold ItAt; simp

omit [Host] in
/-- `IN_TASK`'s address in R12, but for `KECCAK`. -/
theorem Tbl.Std.itAt {t : Tbl} (h : t.Std) {F it : BitVec 64} {m : MachineData} (hr : reg m .r12 = it) :
    ItAt t F it m := by
  unfold ItAt; simp only [h.ne_kec, h.ne_xor, ↓reduceIte]; exact hr

/-- **Table `t`'s job published, from the job's start** (`PStart`, memory `d` where the resize's
`RsRt` holds at `σ`): `drain(p')` called with its precondition (`PCall`) or the inline path
(`PInline`); the publication changes `d` only in `pubW`: in no live block, and below `F + 168`
only in the frame's words it writes and the futex wake's stack. -/
theorem publish_at (t : Tbl) (ht : t ≠ .xor) {kp kw : Nat} (hpp : Placed t.pseg kp)
    (hpw : Placed t.wseg kw) {rt : Runtime} {S Sw Sd : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {F tls hb cell : BitVec 64} {T w0 n C : Nat} {σ0 σ : RtState} (hy : RHyp S F K hb)
    (he : PubEntry t S Sw Sd F tls cell T w0 σ0 K m0.dmem) (hwake : FutexWakeSpec Sw) {dp : BitVec 64}
    {st : MachineState} (hrs : RsRt rt S m0 F K hb σ st.data.dmem)
    (hst : PStart t kp F tls n C dp st.data.dmem st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ p' wp, 2 ≤ T ∧ (∀ q, pubW t F Sw tls p' wp T st.data.dmem q → ¬ InLive σ q ∧
          (low F S q → frameW t F q ∨ wakeSt F Sw q)) ∧
        PCall t kp Sd rt σ F tls cell n C dp p' wp T w0 Sw st.data.dmem st' ∧
        PoolAt p' wp T st.data.dmem ∧ (t = .kec → reg st'.data .r13 = BitVec.ofNat 64 closedBit)) ∨
        PInline t F tls n C dp T st.data.dmem st') st := by
  obtain ⟨hy', hpool⟩ := he.phyp hy hrs
  -- A kept byte is in no live block and not the frame's.
  have hk : ∀ q, K q → ¬ InLive σ q ∧ (low F S q → frameW t F q ∨ wakeSt F Sw q) := fun q hq ↦
    ⟨(hrs.keep q hq).2.2.2, fun hl ↦ absurd hl (hy.keepLow q hq)⟩
  by_cases hT : 2 ≤ T
  · obtain ⟨p', wp, hpp', hpK⟩ := hpool hT
    have hoff : ∀ q, pubW t F Sw tls p' wp T st.data.dmem q → ¬ InLive σ q ∧
        (low F S q → frameW t F q ∨ wakeSt F Sw q) := by
      intro q hq
      rcases hq with h | h | h | ⟨i, hi, ho, hin⟩ | h
      · exact ⟨fun hl ↦ (hrs.lowOk q (frameW_low hy.frame h)).2.2 hl, fun _ ↦ .inl h⟩
      · exact hk q (he.pubK q (.inr (.inl h)))
      · exact hk q (hpK q (.inl h))
      · exact hk q (hpK q (.inr (.inr ⟨i, hi, ho, hin⟩)))
      · exact ⟨fun hl ↦ (hrs.lowOk q (wakeSt_low hy.frame he.sw h)).2.2 hl, fun _ ↦ .inr h⟩
    exact Eventually.mono (pub_spec t ht hpp hpw hy' (fun _ ↦ hpp') hwake hst)
      fun st' h' ↦ h'.imp_left fun h'' ↦ ⟨p', wp, hT, hoff, h''.2.1, hpp'.pre.pool, h''.2.2⟩
  · exact Eventually.mono (pub_spec t ht (p := 0) (wp := 0) hpp hpw hy' (fun h ↦ absurd h hT) hwake hst)
      fun st' h' ↦ h'.imp_left fun h'' ↦ absurd h''.1 hT

/-- **Table `t`'s job published, from the chunks' pointers** (`CDone`, `dst` at `p`): `publish_at`
from the copy's state `CState`. -/
theorem publish (t : Tbl) (ht : t.Std) {k kp kw : Nat} (hps : Placed t.tab.seg k)
    (hpp : Placed t.pseg kp) (hpw : Placed t.wseg kw) {rt : Runtime} {S Sw Sd : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {cell : BitVec 64} {T w0 n : Nat} {σ0 : RtState} (hy : RHyp S X.F K X.hb)
    (he : PubEntry t S Sw Sd X.F X.tls cell T w0 σ0 K m0.dmem) (hn : WordAt X.d0 (slot X.F 72) 8 n)
    (hwake : FutexWakeSpec Sw) {p : BitVec 64} {st : MachineState} (h : CDone t.tab k rt S m0 K X p st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ hc cp, CState rt S m0 K X σ hc cp p (chunksOf X.E) st.data.dmem ∧
      ((∃ p' wp, 2 ≤ T ∧ (∀ q, pubW t X.F Sw X.tls p' wp T st.data.dmem q → ¬ InLive σ q ∧
          (low X.F S q → frameW t X.F q ∨ wakeSt X.F Sw q)) ∧
        PCall t kp Sd rt σ X.F X.tls cell n (chunksOf X.E) p p' wp T w0 Sw st.data.dmem st' ∧
        PoolAt p' wp T st.data.dmem ∧ (t = .kec → reg st'.data .r13 = BitVec.ofNat 64 closedBit)) ∨
        PInline t X.F X.tls n (chunksOf X.E) p T st.data.dmem st')) st := by
  obtain ⟨hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, -, hr12, -⟩ := h
  have hC : chunksOf X.E < 2 ^ 64 := by have := hc.cap.isLt; have := hcs.ast.capC; omega
  obtain ⟨l, hl1, hl2⟩ := Tbl.job_at t
  have hpc' : st.pc = Host.addrOf (kp + 0) :=
    hpc.trans ((hps.label hl1).symm.trans (hpp.label hl2))
  exact Eventually.mono (publish_at t ht.ne_xor hpp hpw hy he hwake hcs.ast.rs
    ⟨hpc', hrsp, hdf, ht.itAt hr12, ht.rC ▸ hr13, hC, hrax, rfl, hcs.ast.word hy.frame (by omega) hn⟩)
    fun st' h' ↦ ⟨σ, hc, cp, hcs, h'⟩

end

section
variable [Host]

/-- **`drain`'s call for table `t`'s job** (`append_site_env`): under the pool's contract and the
trampoline's, from `drain`'s call (`PCall`) with the job's layout `L` (its environment at `F + 96`,
its `n` tasks) and its invariant in memory, the machine returns to `Tbl.pRet` with the table's
rows written (`AppendPost`), or stops. -/
theorem table_drain (t : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {F it : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 Sw : Nat}
    {d0 : DataMem} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart t.kind L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob t.kind L.data t.vt L.n) cell (AppendInv t.kind L) (L.J t.kind)
      (fun _ _ ↦ True) (appendEff t.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ []))
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PCall t kp Sd rt σ F it cell n C dp p wp T w0 Sw d0 st) (hinv : AppendInv t.kind L st.data.dmem)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoff : ∀ q, L.J t.kind q ∨ scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q → ¬ L.J t.kind q) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + t.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost t.kind L.chunkPtr L.bytes L.pos L.n Sd σ T lines st.data st'.data) ∨ AtStop st') st := by
  obtain ⟨hpc, hret, hrsp, -, hpre, hrt, -⟩ := h
  rw [← hL, ← hLn] at hpre
  have hs := append_site_env hd (σ := σ) (lines := lines) (w0 := w0) hc hr hjob st.data
    ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine hs.mono fun st' h' ↦ h'.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans hret, ?_, h3⟩
  show rspOf st'.data = F
  rw [h2, show rspOf d = F - 8#64 from hrsp, BitVec.sub_add_cancel]

/-! ## `drain`'s call, keeping the runtime -/

/-- **A table's dispatch, with the runtime after it**: `append_site`'s rows (`AppendPost`), and the
runtime stepped (`DrainRt`: its state and the workers' scratches in place, the live blocks but the
scratch lines still live), for the calls after the dispatch. -/
theorem append_site_rt {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 n : Nat} {k : RowKind} {data vt : BitVec 64} {chunkPtr : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat} (hc : Consecutive pos len)
    (hr : RowsApart k chunkPtr (pos n) cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (appendW k chunkPtr pos len n))
    (hjob : JobSpec rt S T tbs off (appendJob k data vt n) cell Inv J (fun _ _ ↦ True)
      (appendEff k chunkPtr bytes pos len n) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (appendJob k data vt n) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (fun m m' ↦ AppendPost k chunkPtr bytes pos n S σ T lines m m' ∧ DrainRt rt T tbs off σ lines m m') := by
  have ht := (rows_taskRegions hr bytes).ranges hc.disjoint n
  have he := regions_commute ht
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    (regions_confined ht) hinv (readyFrame_true _) (invSame_eq _) (readySame_eq _)
    (freeFrame_none _ _ _) (regions_raceFree ht) (fun _ hp ↦ hp.elim) he.upTo m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_, ?_⟩
  · obtain ⟨⟨cs, d, ht', rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
    refine ⟨appendBytes_of_tasksRun hc hr fun p hp ↦ ?_, hsv⟩
    rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id)))]
    exact congrArg (fun d ↦ d.get? p) (runClaims_regions (show Tiles T 0 n cs from ht') m.dmem)
  · obtain ⟨⟨_, _, _, σ', lines', _, _, _, _, hst, _⟩, _⟩ := hpost
    exact ⟨σ', lines', hst⟩

/-- **`drain`'s call for table `t`'s job, the runtime kept**: `table_drain` with `DrainRt`. -/
theorem table_drain_rt (t : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {F it : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 Sw : Nat}
    {d0 : DataMem} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart t.kind L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob t.kind L.data t.vt L.n) cell (AppendInv t.kind L) (L.J t.kind)
      (fun _ _ ↦ True) (appendEff t.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ []))
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PCall t kp Sd rt σ F it cell n C dp p wp T w0 Sw d0 st) (hinv : AppendInv t.kind L st.data.dmem)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoff : ∀ q, L.J t.kind q ∨ scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q → ¬ L.J t.kind q) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + t.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost t.kind L.chunkPtr L.bytes L.pos L.n Sd σ T lines st.data st'.data ∧
      DrainRt rt T tbs off σ lines st.data st'.data) ∨ AtStop st') st := by
  obtain ⟨hpc, hret, hrsp, -, hpre, hrt, -⟩ := h
  rw [← hL, ← hLn] at hpre
  have hs := append_site_rt hd (σ := σ) (lines := lines) (w0 := w0) hc hr (appendInv_frame hc) hjob st.data
    ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine hs.mono fun st' h' ↦ h'.imp_left fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.trans hret, ?_, h3, h4⟩
  show rspOf st'.data = F
  rw [h2, show rspOf d = F - 8#64 from hrsp, BitVec.sub_add_cancel]


end

end

end

end ProverX64V3Clmul.Trace.Append
