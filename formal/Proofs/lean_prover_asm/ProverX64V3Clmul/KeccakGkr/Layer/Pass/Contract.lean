module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.Slot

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
- `write(scratch, &mut rows[..n·ROW], segment, group·t)` writes the task's `n` rows into the slot's buffer
  (`wr`: the caller's write);
- `Round::add` adds the quad `row(k)`, the buffer's row `k % group` if it is below `n`, else the
  segment's padding row, weighted by `eq[groups·segment + t]`, into the slot's sums
  (`RoundAdd.addQuadWords`);
- the buffer's first `n` rows are copied to the table at row `live·segment + group·t`
  (`Stream::copy`: `memcpy`, non-temporal stores, `memcpy`, `sfence`).

The slot (`Slot`, 640 bytes, `align(128)`): the scratch's words, if any, then the buffer's
`Vec<u64>` header (capacity, pointer, length) at `rowsOff`, the sums' 72 words after it. An empty
slot is `None`, its first word `-1`. `passSlot` is this slot as `WSlot`: its state is the sums.

The closures' environments (`PassEnv`): RDI the 16 bytes `[&view, &run]`; `view`, the slots'
`Chunks`: `[slots, 1, T]`; `run`, `map_reduce_with_state`'s closure: `[initS, _, fold]`; `initS`
(`|| (scratch(), vec![0u64; group·ROW])`): `[scratch, &group]`; `fold`, `pass`' task closure:
`[&tasks, &to.live, &group, write, pads (pointer, length), &Round, &eq, &groups, &dst]`.

- `PassIn`: the job's memory at the dispatch's start. `PassRun`: the claims' walk, which each closure proves for its own write; a claim stops only where a `calloc` failed.
- `pass_dispatch`: from such a walk to the end of the site's wait: the table has all rows, and each worker's slot is empty or holds the sums of the tasks that it ran.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt noneCap)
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
`wr segment r j` the words of row `j` that `write` writes for the task at row `r` of `segment`. -/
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

/-- The job's tasks: `to.segments · tasks`. -/
def PassModel.nTasks (M : PassModel) : Nat := M.segments * M.tasks

/-- A task's segment. -/
def PassModel.seg (M : PassModel) (task : Nat) : Nat := task / M.tasks

/-- A task's first row in its segment, `group · t`. -/
def PassModel.r0 (M : PassModel) (task : Nat) : Nat := M.group * (task % M.tasks)

/-- A task's rows written, `min(live − group·t, group)`. -/
def PassModel.n (M : PassModel) (task : Nat) : Nat := min (M.live - M.r0 task) M.group

/-- Row `j` of a task, as `write` writes it. -/
def PassModel.row (M : PassModel) (task j : Nat) : ℕ → ℕ := M.wr (M.seg task) (M.r0 task) j

/-- Where row `j` of a task is in the table: the segments one after the other, `live` rows each. -/
def PassModel.at_ (M : PassModel) (task j : Nat) : Nat := M.live * M.seg task + M.r0 task + j

/-- A task's quad: row `k` is the task's row `k % group` if it has so many, else the segment's padding row. -/
def quadRow (M : PassModel) (task : Nat) (k : Fin 4) : ℕ → ℕ := fun w ↦
  if k.val % M.group < M.n task then M.row task (k.val % M.group) w else M.pads (M.seg task * rowWords + w)

/-- A task's weight, `eq[groups · segment + t]`. -/
def eqOf (M : PassModel) (task : Nat) : F192 := M.eqs (M.groups * M.seg task + task % M.tasks)

/-- **A task on the sums**: its quad added (`Round::add`). -/
def taskSums (M : PassModel) (sums : Fin 8 → ℕ → ℕ) (task : Nat) : Fin 8 → ℕ → ℕ :=
  addQuadWords M.F M.tb M.a M.c (quadRow M task) sums (eqOf M task)

/-! ## The slots and the table in memory -/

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

/-- Slot `i`'s buffer, as its header points, and its bytes: `group` rows. -/
def slotBuf (d : DataMem) (L : PassLay) (i : Nat) : BitVec 64 := wordAt d (slotAt L i (L.rowsOff + 8))
def bufBytes (M : PassModel) : Nat := rowBytes * M.group

/-- The words before the buffer's header, the scratch's: none (`Round::fold`'s `()`), or an empty
`Vec<u64>` (capacity `0`, the dangling pointer `8`, length `0`: `Layer::table`'s scratch on the
byte-map path). -/
def preWords (L : PassLay) : List (BitVec 64) := if L.rowsOff = 0 then [] else [0, 8, 0]

/-- **A full slot holds the sums `v`**: the scratch's words, the buffer's capacity and length `group · ROW`, and the `72` words of the sums. The buffer's own words are
no state: each task writes the rows that it reads. -/
def SlotHolds (L : PassLay) (M : PassModel) (i : Nat) (v : Fin 8 → ℕ → ℕ) (d : DataMem) : Prop :=
  (∀ j < (preWords L).length, WordAt d (slotAt L i (8 * j)) 8 ((preWords L).getD j 0).toNat) ∧
    WordAt d (slotAt L i L.rowsOff) 8 (rowWords * M.group) ∧ WordAt d (slotAt L i (L.rowsOff + 16)) 8 (rowWords * M.group) ∧
    ∀ n < 72, WordAt d (sumsAddr L i + BitVec.ofNat 64 (8 * n)) 8 (v ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))

/-- **The workers' slots of a pass** (`WSlot`): one buffer each, and the sums. -/
def passSlot (L : PassLay) (M : PassModel) : WSlot (Fin 8 → ℕ → ℕ) where
  at_ := slotAddr L
  size := slotStride
  blocks i d := [(slotBuf d L i, bufBytes M)]
  Holds := SlotHolds L M
  zero _ _ := 0
  step := taskSums M

/-- The bytes of a task's rows in the table, and those of a claim's tasks. -/
def TaskOut (L : PassLay) (M : PassModel) (task : Nat) (q : BitVec 64) : Prop :=
  InRange (L.dst + BitVec.ofNat 64 (rowBytes * M.at_ task 0)) (rowBytes * M.n task) q
def RowsOut (L : PassLay) (M : PassModel) (c : Claim) (q : BitVec 64) : Prop := ∃ t, c.start ≤ t ∧ t < c.stop ∧ TaskOut L M t q

/-- A task's rows are in the table. -/
def RowsAt (L : PassLay) (M : PassModel) (task : Nat) (d : DataMem) : Prop :=
  ∀ j < M.n task, ∀ w < rowWords, WordAt d (L.dst + BitVec.ofNat 64 (rowBytes * M.at_ task j + 8 * w)) 8 (M.row task j w)

/-- **What a claim leaves in the table**: its tasks' rows. -/
def rowsQ (L : PassLay) (M : PassModel) (c : Claim) (d : DataMem) : Prop := ∀ t, c.start ≤ t → t < c.stop → RowsAt L M t d

/-! ## The environment -/

/-- **The closure's pointer chain** (see the module's docstring). `groupI` and `groupF` are
`initS`' and `fold`'s `&group`; `write` is the caller's write closure.  -/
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

/-- **The bytes the job reads** with the write's bytes `WRd`: the pointer chain's words, the padding rows, the `eq` table, the `Round`'s regions,
the `tls_index` of `WORKER_ID`. -/
def PassRd [Kraken.Labels] (E : PassEnv) (R : RoundPtrs) (WRd : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange E.run 24 p ∨ InRange E.initS 16 p ∨
    InRange E.groupI 8 p ∨ InRange E.fold 80 p ∨ InRange E.tasksP 8 p ∨ InRange E.liveP 8 p ∨
    InRange E.groupF 8 p ∨ InRange E.eqV 24 p ∨ InRange E.groupsP 8 p ∨ InRange E.dstP 8 p ∨
    InRange E.pads (8 * E.nPads) p ∨ InRange E.eqs (24 * E.nEq) p ∨
    (∃ r ∈ R.reads, InRange r.1 r.2 p) ∨ InRange (addrOf workerIdTlsIndexLabel) 16 p ∨ WRd p

/-- **The job's bytes**: those it reads, the slots' lines and the table. -/
def PassJ [Kraken.Labels] (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs)
    (WRd : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  PassRd E R WRd p ∨ InRange L.slots (slotStride * M.T) p ∨ InRange L.dst (dstBytes M) p

/-- **The job's memory at the dispatch's start**, with the write's own `WInv` (its environment and data, which read only `WRd`): memory holds the pointer chain and the model's
inputs, the `Round` (`RoundAt`); the numbers fit (`group` from `1` to `4`, `tasks` the rows' groups, the table's and the `eq` index's sizes below `2 ^ 64`); the slots are empty;
their lines and the table are apart from each other and from the bytes the job reads. -/
structure PassIn [Kraken.Labels] (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs)
    (WInv : DataMem → Prop) (WRd : BitVec 64 → Prop) (d : DataMem) : Prop where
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
  tls : Mapped d (addrOf workerIdTlsIndexLabel) 16 ∧ WordAt d (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  group : 0 < M.group ∧ M.group ≤ 4
  tasks : M.tasks = (M.live + M.group - 1) / M.group
  /-- The lengths that the code checks: `pads` has a row for each segment, `eq` an entry for each group. -/
  lens : rowWords * M.segments ≤ E.nPads ∧ M.groups * M.segments ≤ E.nEq ∧ M.tasks ≤ M.groups
  /-- The table's rows and the `eq` index fit the machine's words, so the closure's 64-bit offsets
  are the model's. -/
  fit : dstBytes M < 2 ^ 64 ∧ M.groups * M.segments + M.tasks < 2 ^ 64
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap E.run 24 ∧ NoWrap E.initS 16 ∧
    NoWrap E.groupI 8 ∧ NoWrap E.fold 80 ∧ NoWrap E.tasksP 8 ∧ NoWrap E.liveP 8 ∧
    NoWrap E.groupF 8 ∧ NoWrap E.eqV 24 ∧ NoWrap E.groupsP 8 ∧ NoWrap E.dstP 8 ∧
    NoWrap E.pads (8 * E.nPads) ∧ NoWrap E.eqs (24 * E.nEq) ∧ (∀ r ∈ R.reads, NoWrap r.1 r.2) ∧
    NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧ NoWrap L.slots (slotStride * M.T) ∧
    NoWrap L.dst (dstBytes M)
  mapped : ∀ p, PassRd E R WRd p → (d.get? p).isSome
  slotsMapped : Mapped d L.slots (slotStride * M.T)
  dstMapped : Mapped d L.dst (dstBytes M)
  /-- The table is a slice of words: the copy rounds its address up to a multiple of `64` by adding `56`. -/
  dstAl : L.dst.toNat % 8 = 0
  slotsApart : ∀ p, InRange L.slots (slotStride * M.T) p →
    ¬ PassRd E R WRd p ∧ ¬ InRange L.dst (dstBytes M) p
  dstApart : ∀ p, InRange L.dst (dstBytes M) p → ¬ PassRd E R WRd p
  /-- The runtime's GOT slots, which a claim reads, are not in the slots or the table. -/
  gotApart : ∀ p, InRange L.slots (slotStride * M.T) p ∨ InRange L.dst (dstBytes M) p → ¬ HeapGot p
  empty : ∀ i < M.T, wordOf d (slotAddr L i) 8 = emptyWord

/-- The job: the closure at `entry` on the environment, `segments · tasks` tasks. -/
def passJob (E : PassEnv) (M : PassModel) (vt : BitVec 64) (entry : Int64) : Job := ⟨E.env, vt, M.nTasks, entry⟩

/-- **The claims' walk**, for the closure at `entry`, from the memory `e` at the dispatch's start: a claim reads the job's bytes and its worker's number, writes its worker's
slot and its tasks' rows in the table, and stops only in `stop`. -/
def PassRun [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (cell : BitVec 64) (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs) (vt : BitVec 64)
    (entry : Int64) (WRd : BitVec 64 → Prop) (N : Claim → Nat) (stop : MachineState → Prop) (e : DataMem) : Prop :=
  ClaimRunSlots rt S M.T tbs True (passJob E M vt entry) cell (PassJ E L M R WRd) (passSlot L M).slots (fun _ ↦ PassRd E R WRd) ((passSlot L M).Wr (RowsOut L M))
    (fun c _ ↦ rowsQ L M c) N stop e

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
