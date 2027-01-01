module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract

/-!
# `Round::pass`'s claim closures: what they share (x86-64)

`Round::pass` (`keccak_gkr/src/prover.rs:565`) runs `parallel::map_reduce_with_state` over
`to.segments · tasks` tasks. Its claim closure (`drain_into_slots`' `|start, end|`, with
`map_reduce_with_state`'s and `pass`' closures inlined) is ingested twice, once per caller:
`ProverSumsClosure1` for `Layer::table` (the rows by `RowMaps::rows`) and `ProverSumsClosure12` for
`Round::fold` (the rows by `fold_row`). Both have the same shape, which this module states once.

Per claim the closure takes the worker's slot (`WORKER_ID`, `Chunks::get`), fills it on the
worker's first claim with `(scratch(), vec![0u64; group · ROW])` and `Sums::default()`
(`get_or_insert_with`), and runs each task `task` of the claim:

- `segment = task / tasks`, `t = task % tasks`, `n = min(live − group·t, group)`;
- `write(scratch, &mut rows[..n·ROW], segment, group·t)` writes the first rows of the slot's
  buffer (`wr`: the caller's write, `nWr n` of them);
- `Round::add` adds the quad `row(k)`, the buffer's row `k % group` if it is below `n`, else the
  segment's padding row, weighted by `eq[groups·segment + t]`, into the slot's sums
  (`RoundAdd.addQuadWords`);
- the buffer's first `n` rows are copied to the table at row `live·segment + group·t`
  (`Stream::copy`: `memcpy`, non-temporal stores, `memcpy`, `sfence`).

The slot (`Slot`, 640 bytes, `align(128)`): the scratch's words, if any, then the buffer's
`Vec<u64>` header (capacity, pointer, length) at `rowsOff`, the sums' 72 words after it. An empty
slot is `None`, its first word `-1`.

The effect of a claim (`passEff`) is this run on the slot's state (`SlotVal`: the buffer's words and
the sums) and the table; an empty slot gets its buffer at a placement chosen in memory
(`goodPlace`), which `PassSame` relates to the allocator's, as `Skip.SkipSame` does.

The closures' environments (`PassEnv`): RDI the 16 bytes `[&view, &run]`; `view`, the slots'
`Chunks`: `[slots, 1, T]`; `run`, `map_reduce_with_state`'s closure: `[initS, _, fold]`; `initS`
(`|| (scratch(), vec![0u64; group·ROW])`): `[scratch, &group]`; `fold`, `pass`' task closure:
`[&tasks, &to.live, &group, write, pads (pointer, length), &Round, &eq, &groups, &dst]`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt noneCap putWord putWords workerId)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addQuadWords FieldAt srcLabels srcWords addFrame)

@[expose] public section

/-- A row's words: `3 · BITS`. -/
abbrev rowWords : Nat := 4800

/-- A row's bytes. -/
abbrev rowBytes : Nat := 38400

/-- The slots' stride: `Slot<((S, Vec<u64>), Sums)>`, `align(128)`, five lines. -/
abbrev slotStride : Nat := 640

/-! ## The model -/

/-- **The pass's inputs** as the closure reads them: `T` workers; `segments`, `tasks` per segment,
`to.live`, `group`, `groups`; the padding rows' words `pads`; the `eq` table `eqs`; the `Round`'s
field `F`, its basis tables `tb`, its split weights `a` and constants `c` (`Round::add`'s);
`wr segment r j` the words of row `j` that `write` writes for the task at row `r` of `segment`, and
`nWr n` how many it writes of the task's `n`. -/
structure PassModel where
  T : Nat
  segments : Nat
  tasks : Nat
  live : Nat
  group : Nat
  groups : Nat
  pads : ℕ → ℕ
  eqs : ℕ → F192
  F : PowerField
  tb : ℕ → ℕ → Limbs
  a : ℕ → ℕ
  c : ℕ → ℕ
  wr : ℕ → ℕ → ℕ → ℕ → ℕ
  nWr : ℕ → ℕ

/-- The job's tasks: `to.segments · tasks`. -/
def PassModel.nTasks (M : PassModel) : Nat := M.segments * M.tasks

/-- A task's segment. -/
def PassModel.seg (M : PassModel) (task : Nat) : Nat := task / M.tasks

/-- A task's first row in its segment, `group · t`. -/
def PassModel.r0 (M : PassModel) (task : Nat) : Nat := M.group * (task % M.tasks)

/-- A task's rows written, `min(live − group·t, group)`. -/
def PassModel.n (M : PassModel) (task : Nat) : Nat := min (M.live - M.r0 task) M.group

/-- A slot's state between claims: the buffer's words and the eight sums. -/
structure SlotVal where
  buf : ℕ → ℕ
  sums : Fin 8 → ℕ → ℕ

/-- A filled slot's state: `vec![0; group · ROW]` and `Sums::default()`. -/
def zeroVal : SlotVal := ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- The buffer after a task's `write`: its first `nWr n` rows `wr`, the rest as it was. -/
def taskBuf (M : PassModel) (buf : ℕ → ℕ) (task : Nat) : ℕ → ℕ := fun i ↦
  if i < rowWords * M.nWr (M.n task) then M.wr (M.seg task) (M.r0 task) (i / rowWords) (i % rowWords)
  else buf i

/-- A task's quad, from the buffer `buf`: row `k` the buffer's row `k % group` if it is below `n`,
else the segment's padding row. -/
def quadRow (M : PassModel) (buf : ℕ → ℕ) (task : Nat) (k : Fin 4) : ℕ → ℕ := fun w ↦
  if k.val % M.group < M.n task then buf (k.val % M.group * rowWords + w)
  else M.pads (M.seg task * rowWords + w)

/-- A task's weight, `eq[groups · segment + t]`. -/
def eqOf (M : PassModel) (task : Nat) : F192 := M.eqs (M.groups * M.seg task + task % M.tasks)

/-- **A task on the slot's state**: the buffer written, then the quad added into the sums. -/
def taskVal (M : PassModel) (v : SlotVal) (task : Nat) : SlotVal :=
  let buf := taskBuf M v.buf task
  ⟨buf, addQuadWords M.F M.tb M.a M.c (quadRow M buf task) v.sums (eqOf M task)⟩

/-! ## The slots in memory -/

/-- Where the job's slots and table are: the slots, the buffer's header's offset in a slot
(`rowsOff`), and the table `dst`. -/
structure PassLay where
  slots : BitVec 64
  rowsOff : Nat
  dst : BitVec 64

/-- Slot `i`'s address. -/
def slotAddr (L : PassLay) (i : Nat) : BitVec 64 := L.slots + BitVec.ofNat 64 (slotStride * i)

/-- The address `o` bytes into slot `i`. -/
def slotAt (L : PassLay) (i o : Nat) : BitVec 64 := slotAddr L i + BitVec.ofNat 64 o

/-- The sums' address in slot `i`. -/
def sumsAddr (L : PassLay) (i : Nat) : BitVec 64 := slotAt L i (L.rowsOff + 24)

/-- Slot `i` is full: its first word is not the niche. -/
def SlotFull (d : DataMem) (L : PassLay) (i : Nat) : Prop := wordAt d (slotAddr L i) ≠ noneCap

/-- Slot `i`'s buffer, as its header points. -/
def slotBuf (d : DataMem) (L : PassLay) (i : Nat) : BitVec 64 := wordAt d (slotAt L i (L.rowsOff + 8))

/-- The buffer's bytes: `group` rows. -/
def bufBytes (M : PassModel) : Nat := rowBytes * M.group

/-- **Slot `i`'s state in `d`**: none if it is empty, else its buffer's `group · ROW` words and its
sums' 72 words, zero elsewhere. -/
noncomputable def slotAbs (d : DataMem) (L : PassLay) (M : PassModel) (i : Nat) : Option SlotVal := by
  classical
  exact if SlotFull d L i then
    some ⟨fun j ↦ if j < rowWords * M.group then wordOf d (slotBuf d L i + BitVec.ofNat 64 (8 * j)) 8
        else 0,
      fun m w ↦ if w < 9 then wordOf d (sumsAddr L i + BitVec.ofNat 64 (72 * m.val + 8 * w)) 8 else 0⟩
  else none

/-- The words before the buffer's header, the scratch's: none (`Round::fold`'s `()`), or an empty
`Vec<u64>` (capacity `0`, the dangling pointer `8`, length `0`: `Layer::table`'s scratch on the
byte-map path). -/
def preWords (L : PassLay) : List (BitVec 64) := if L.rowsOff = 0 then [] else [0, 8, 0]

/-- **A full slot is well formed in `d`**: the scratch's words, the buffer's capacity and length
`group · ROW`; the buffer nonzero, data memory that does not wrap around, apart from the job's bytes
`J`. -/
def SlotWf (d : DataMem) (L : PassLay) (M : PassModel) (J : BitVec 64 → Prop) (i : Nat) : Prop :=
  let b := slotBuf d L i
  (∀ j < (preWords L).length, wordAt d (slotAt L i (8 * j)) = (preWords L).getD j 0) ∧
    wordAt d (slotAt L i L.rowsOff) = BitVec.ofNat 64 (rowWords * M.group) ∧
    wordAt d (slotAt L i (L.rowsOff + 16)) = BitVec.ofNat 64 (rowWords * M.group) ∧
    b ≠ 0 ∧ Mapped d b (bufBytes M) ∧ NoWrap b (bufBytes M) ∧
    ∀ j < bufBytes M, ¬ J (b + BitVec.ofNat 64 j)

/-- **Slot `i` holding `v` with its buffer at `b`**: the scratch's words, the buffer's header, the
sums' words and the buffer's words. -/
def writeSlot (d : DataMem) (L : PassLay) (M : PassModel) (i : Nat) (b : BitVec 64) (v : SlotVal) :
    DataMem :=
  let hdr := preWords L ++ [BitVec.ofNat 64 (rowWords * M.group), b,
    BitVec.ofNat 64 (rowWords * M.group)]
  let d := putWords d (slotAddr L i) hdr.length (fun j ↦ hdr.getD j 0)
  let d := putWords d (sumsAddr L i) 72 (fun n ↦ BitVec.ofNat 64 (v.sums ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)))
  putWords d b (rowWords * M.group) (fun j ↦ BitVec.ofNat 64 (v.buf j))

/-- A task's rows copied into the table: the buffer's first `n` rows at row `live·segment + group·t`. -/
def putDst (d : DataMem) (L : PassLay) (M : PassModel) (task : Nat) (buf : ℕ → ℕ) : DataMem :=
  putWords d (L.dst + BitVec.ofNat 64 (rowBytes * (M.live * M.seg task + M.r0 task)))
    (rowWords * M.n task) (fun j ↦ BitVec.ofNat 64 (buf j))

/-- **A buffer for slot `i`** in `d`: nonzero, not wrapping around, apart from the job's bytes `J`
and from every other full slot's buffer. -/
def GoodPlace (d : DataMem) (L : PassLay) (M : PassModel) (J : BitVec 64 → Prop) (i : Nat)
    (b : BitVec 64) : Prop :=
  b ≠ 0 ∧ NoWrap b (bufBytes M) ∧ (∀ j < bufBytes M, ¬ J (b + BitVec.ofNat 64 j)) ∧
    ∀ i' < M.T, i' ≠ i → SlotFull d L i' → Apart b (bufBytes M) (slotBuf d L i') (bufBytes M)

/-- Slot `i`'s buffer after a claim: its own if it is full, else one chosen in `d`. -/
noncomputable def goodPlace (d : DataMem) (L : PassLay) (M : PassModel) (J : BitVec 64 → Prop)
    (i : Nat) : BitVec 64 := by
  classical
  exact if SlotFull d L i then slotBuf d L i else Classical.epsilon (GoodPlace d L M J i)

/-- **A claim's run** from the slot's state `v` and memory `d`: each task's state, its rows copied
into the table. -/
def claimRun (L : PassLay) (M : PassModel) (c : Claim) (d : DataMem) (v : SlotVal) :
    DataMem × SlotVal :=
  (List.range' c.start (c.stop - c.start)).foldl
    (fun dv task ↦ let v' := taskVal M dv.2 task; (putDst dv.1 L M task v'.buf, v')) (d, v)

/-- **A claim's effect**: the claim's run from the worker's slot's state (`zeroVal` on an empty
slot), the slot then holding the run's state. -/
noncomputable def passEff (L : PassLay) (M : PassModel) (J : BitVec 64 → Prop) (c : Claim)
    (d : DataMem) : DataMem :=
  let r := claimRun L M c d ((slotAbs d L M c.worker).getD zeroVal)
  writeSlot r.1 L M c.worker (goodPlace d L M J c.worker) r.2

/-- The slots' pointer words: each slot's buffer pointer, which a renaming of the blocks changes. -/
def PassP (L : PassLay) (M : PassModel) (p : BitVec 64) : Prop :=
  ∃ i < M.T, InRange (slotAt L i (L.rowsOff + 8)) 8 p

/-- **Equal up to the slots' buffers**: equal on the job's bytes `J` but the slots' pointer words,
with the same state in every slot. -/
def PassSame (L : PassLay) (M : PassModel) (J : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  (∀ p, J p → ¬ PassP L M p → d.get? p = d'.get? p) ∧ ∀ i < M.T, slotAbs d L M i = slotAbs d' L M i

/-- **The job's heap**: the full slots' buffers. -/
noncomputable def passHeap (L : PassLay) (M : PassModel) (d : DataMem) : List (BitVec 64 × Nat) := by
  classical
  exact (List.range M.T).flatMap fun i ↦ if SlotFull d L i then [(slotBuf d L i, bufBytes M)] else []

/-! ## The environment -/

/-- **The closure's pointer chain** (see the module's docstring). `groupI` and `groupF` are
`initS`' and `fold`'s `&group`; `write` is the caller's write closure. `tlsIndex`:
`WORKER_ID@TLSLD`'s `tls_index`; `cell`: the thread's `WORKER_ID`. -/
structure PassEnv where
  env : BitVec 64
  view : BitVec 64
  run : BitVec 64
  initS : BitVec 64
  scratch : BitVec 64
  groupI : BitVec 64
  fold : BitVec 64
  tasksP : BitVec 64
  liveP : BitVec 64
  groupF : BitVec 64
  write : BitVec 64
  pads : BitVec 64
  nPads : Nat
  round : BitVec 64
  eqV : BitVec 64
  eqs : BitVec 64
  nEq : Nat
  groupsP : BitVec 64
  dstP : BitVec 64
  tlsIndex : BitVec 64
  cell : BitVec 64

/-- The `Round` at `rd`: its split weights at `wp`, its constants at `cp`, its field at `fp`, the
field's basis tables at `tbp`. -/
structure RoundPtrs where
  rd : BitVec 64
  wp : BitVec 64
  cp : BitVec 64
  fp : BitVec 64
  tbp : BitVec 64

/-- **The `Round` in `d`**, as `Round::add`'s precondition reads it, and `Round::add`'s read-only
constants `.LCPI240_*`, 32-aligned. -/
def RoundAt [Kraken.Labels] (d : DataMem) (R : RoundPtrs) (M : PassModel) : Prop :=
  UsizeAt d (R.rd + 32#64) R.wp.toNat ∧ UsizeAt d (R.rd + 40#64) (9 * RoundAdd.width) ∧
    UsizeAt d (R.rd + 56#64) R.cp.toNat ∧ UsizeAt d (R.rd + 64#64) (3 * RoundAdd.width) ∧
    UsizeAt d (R.rd + 72#64) R.fp.toNat ∧
    RoundAdd.WordsAt d R.wp (9 * RoundAdd.width) M.a ∧
    RoundAdd.WordsAt d R.cp (3 * RoundAdd.width) M.c ∧ FieldAt d R.fp R.tbp M.F M.tb ∧
    ∀ i < 12, (addrOf (srcLabels.getD i "")).toNat % 32 = 0 ∧
      RoundAdd.WordsAt d (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0

/-- The regions `Round::add` reads of the `Round`: as `RoundAdd.Args.reads` but the call's own. -/
def RoundPtrs.reads [Kraken.Labels] (R : RoundPtrs) : List (BitVec 64 × Nat) :=
  (List.range 12).map (fun i ↦ (addrOf (srcLabels.getD i ""), 32)) ++
  [(R.rd, 80), (R.wp, 8 * 9 * RoundAdd.width), (R.cp, 8 * 3 * RoundAdd.width), (R.fp, 96),
    (R.tbp, 8 * 3 * 256 * 24)]

/-- The table's bytes: `to.len()` rows. -/
def dstBytes (M : PassModel) : Nat := rowBytes * (M.live * M.segments)

/-- **The bytes the job reads** with the write's bytes `WRd` and the caller's `Keep`: the pointer
chain's words, the padding rows, the `eq` table, the `Round`'s regions, the `tls_index`,
`WORKER_ID`. -/
def PassRd [Kraken.Labels] (E : PassEnv) (R : RoundPtrs) (WRd Keep : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange E.run 24 p ∨ InRange E.initS 16 p ∨
    InRange E.groupI 8 p ∨ InRange E.fold 80 p ∨ InRange E.tasksP 8 p ∨ InRange E.liveP 8 p ∨
    InRange E.groupF 8 p ∨ InRange E.eqV 24 p ∨ InRange E.groupsP 8 p ∨ InRange E.dstP 8 p ∨
    InRange E.pads (8 * E.nPads) p ∨ InRange E.eqs (24 * E.nEq) p ∨
    (∃ r ∈ R.reads, InRange r.1 r.2 p) ∨ InRange E.tlsIndex 16 p ∨ InRange E.cell 8 p ∨
    WRd p ∨ Keep p

/-- **The job's bytes**: those it reads, the slots' lines and the table. -/
def PassJ [Kraken.Labels] (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs)
    (WRd Keep : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  PassRd E R WRd Keep p ∨ InRange L.slots (slotStride * M.T) p ∨ InRange L.dst (dstBytes M) p

/-- **The job's invariant** with the write's own `WInv` (its environment and data, which read only
`WRd`): memory holds the pointer chain and the model's inputs, the `Round` (`RoundAt`), the
numbers fit (`group` from `1` to `4`, `tasks` the rows' groups, the table's and the `eq` index's
sizes below `2 ^ 64`); the slots' lines and the table are apart from each other and from the bytes
the job reads, and every full slot is well formed with its buffer apart from every other slot's. -/
structure PassInv [Kraken.Labels] (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs)
    (WInv : DataMem → Prop) (WRd Keep : BitVec 64 → Prop) (d : DataMem) : Prop where
  env : WordAt d E.env 8 E.view.toNat ∧ WordAt d (E.env + 8#64) 8 E.run.toNat
  view : WordAt d E.view 8 L.slots.toNat ∧ WordAt d (E.view + 8#64) 8 1 ∧
    WordAt d (E.view + 16#64) 8 M.T
  run : WordAt d E.run 8 E.initS.toNat ∧ WordAt d (E.run + 16#64) 8 E.fold.toNat
  initS : WordAt d E.initS 8 E.scratch.toNat ∧ WordAt d (E.initS + 8#64) 8 E.groupI.toNat
  fold : ∀ j < 10, WordAt d (E.fold + BitVec.ofNat 64 (8 * j)) 8
    ([E.tasksP.toNat, E.liveP.toNat, E.groupF.toNat, E.write.toNat, E.pads.toNat, E.nPads,
      R.rd.toNat, E.eqV.toNat, E.groupsP.toNat, E.dstP.toNat].getD j 0)
  counts : WordAt d E.tasksP 8 M.tasks ∧ WordAt d E.liveP 8 M.live ∧ WordAt d E.groupI 8 M.group ∧
    WordAt d E.groupF 8 M.group ∧ WordAt d E.groupsP 8 M.groups ∧ WordAt d E.dstP 8 L.dst.toNat
  eqV : WordAt d (E.eqV + 8#64) 8 E.eqs.toNat ∧ WordAt d (E.eqV + 16#64) 8 E.nEq
  pads : ∀ j < E.nPads, WordAt d (E.pads + BitVec.ofNat 64 (8 * j)) 8 (M.pads j)
  eqs : ∀ j < E.nEq, F192At d (E.eqs + BitVec.ofNat 64 (24 * j)) (M.eqs j)
  round : RoundAt d R M
  write : WInv d
  tls : Mapped d E.tlsIndex 16 ∧ WordAt d (E.tlsIndex + 8#64) 8 0
  group : 0 < M.group ∧ M.group ≤ 4
  tasks : M.tasks = (M.live + M.group - 1) / M.group
  /-- The table's rows and the `eq` index fit the machine's words, so the closure's 64-bit offsets
  are the model's. -/
  fit : dstBytes M < 2 ^ 64 ∧ M.groups * M.segments + M.tasks < 2 ^ 64
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap E.run 24 ∧ NoWrap E.initS 16 ∧
    NoWrap E.groupI 8 ∧ NoWrap E.fold 80 ∧ NoWrap E.tasksP 8 ∧ NoWrap E.liveP 8 ∧
    NoWrap E.groupF 8 ∧ NoWrap E.eqV 24 ∧ NoWrap E.groupsP 8 ∧ NoWrap E.dstP 8 ∧
    NoWrap E.pads (8 * E.nPads) ∧ NoWrap E.eqs (24 * E.nEq) ∧ (∀ r ∈ R.reads, NoWrap r.1 r.2) ∧
    NoWrap E.tlsIndex 16 ∧ NoWrap E.cell 8 ∧ NoWrap L.slots (slotStride * M.T) ∧
    NoWrap L.dst (dstBytes M)
  mapped : ∀ p, PassRd E R WRd Keep p → (d.get? p).isSome
  slotsMapped : Mapped d L.slots (slotStride * M.T)
  dstMapped : Mapped d L.dst (dstBytes M)
  slotsApart : ∀ p, InRange L.slots (slotStride * M.T) p →
    ¬ PassRd E R WRd Keep p ∧ ¬ InRange L.dst (dstBytes M) p
  dstApart : ∀ p, InRange L.dst (dstBytes M) p → ¬ PassRd E R WRd Keep p
  slotsWf : ∀ i < M.T, SlotFull d L i → SlotWf d L M (PassJ E L M R WRd Keep) i
  slotsApartEach : ∀ i < M.T, ∀ i' < M.T, i ≠ i' → SlotFull d L i → SlotFull d L i' →
    Apart (slotBuf d L i) (bufBytes M) (slotBuf d L i') (bufBytes M)

/-- The job: the closure at `entry` on the environment, `segments · tasks` tasks. -/
def passJob (E : PassEnv) (M : PassModel) (vt : BitVec 64) (entry : Int64) : Job :=
  ⟨E.env, vt, M.nTasks, entry⟩

/-- **A pass closure's contract**: on every claim, from the job's invariant, the effect `passEff` up
to `PassSame`, for any readiness. -/
def PassContract [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : PassEnv)
    (L : PassLay) (M : PassModel) (R : RoundPtrs) (vt : BitVec 64) (entry : Int64)
    (WInv : DataMem → Prop) (WRd Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  let J := PassJ E L M R WRd Keep
  JobSpec rt S M.T tbs off (passJob E M vt entry) E.cell (PassInv E L M R WInv WRd Keep) J Ready
    (passEff L M J) (PassSame L M J) (passHeap L M)

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
