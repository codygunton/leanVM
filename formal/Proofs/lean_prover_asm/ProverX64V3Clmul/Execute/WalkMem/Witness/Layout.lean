module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Host
public import ProverAsm.Runtime.Bytes

/-!
# The witness's memory

`wmem`: every address mapped, byte `p` being `byteAt p.toNat`. The zones, by address:

| zone | bytes |
|---|---|
| `[0, 0xA000)` | the statics: `TOPOLOGY`'s `Once` word `1` (not complete) |
| `[0xA000, 0xA068)` | the GOT: slot `j` the address of the `j`-th of `runtimeSyms` (`gotByte`) |
| `[roBase, roAddr 37)` | the read-only sections of `roSecs` (`roByte`), `place_value`'s pools and `srSecs` in section `9`'s slot (`pvAddr`, `srAddr`) |
| `[0x10000000, 0x20000000)` | the heap (`heapByte`): the bump word, twelve live blocks (`blkAddr`), the last the `Mem`'s page from `0x10001620` |
| `[0x20000000, 0x20400000)` | the segment worker's two pages (zeros) |
| `[0x30000000, 0x30001000)` | the walk's objects and the plan, the segment worker's from `0x800` (`dataByte`) |

Everything else is `0`; the stack is above `0x40000000`. The bytes that depend on the layout or on
the model (the jump tables' offsets, the GOT, `FROBENIUS`, `g^i`) are functions of their values,
so no proof evaluates them: `wordAt_wmem` reads a word from the bytes' equations.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute
open ProverAsm.Model.Execute (keccakCells)
open LeanVM.Parameters

/-- Byte `i` of the word `v`, little-endian. -/
def wb (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i)

/-- The bytes of the 8-byte words `ws` (each its offset and value); `0` elsewhere. -/
def wordsByte (ws : List (Nat × Nat)) (i : Nat) : UInt8 :=
  match ws.find? (fun w ↦ w.1 ≤ i && i < w.1 + 8) with
  | some (o, v) => wb v (i - o)
  | none => 0

/-! ## Addresses -/

/-- The objects' zone. -/
abbrev dBase : Nat := 0x30000000

abbrev resA : Nat := dBase
abbrev memA : Nat := dBase + 0x100
abbrev runA : Nat := dBase + 0x400
abbrev lanesA : Nat := dBase + 0x540
abbrev stopA : Nat := dBase + 0x560
/-- hashbrown's static empty group, the links' table's control bytes. -/
abbrev emptyA : Nat := dBase + 0x580
abbrev planA : Nat := dBase + 0x600
abbrev progA : Nat := dBase + 0x680
abbrev atA : Nat := dBase + 0x700
abbrev opsA : Nat := dBase + 0x740
/-- The stream's entries' slice: one entry, a `Vec<F192>`. -/
abbrev entA : Nat := dBase + 0x7C0
/-- The entry's one value. -/
abbrev valA : Nat := dBase + 0x7E0

/-- The live blocks: `0`–`4` the g-power table's strides and its indices' slots and tags, `5` the
bytecode counts, `6` the `Mem`'s page table, `7` its links' table (four buckets of 32 bytes, then
the control bytes), `8` the one link's `Vec<u32>`, `9` the unwritten reads' `Vec<u32>`, `10` the
`Run`'s one stream, `11` the page (`pageCells` cells of 32 bytes), the last. -/
def blkSize (b : Nat) : Nat := [8, 256, 16, 256, 16, 4, 8, 148, 4, 4, 40, 0x200000].getD b 0

/-- Block `b`'s address, `0x200` apart from `0x10000020`; the page, block `11`, runs on past the
others' spacing. -/
abbrev blkAddr (b : Nat) : Nat := 0x10000020 + 0x200 * b

/-- The links' table's control bytes: past its four 32-byte buckets. -/
abbrev ctrlA : Nat := blkAddr 7 + 128

/-- The bump value: past the page. -/
abbrev heapTop : Nat := 0x10201620

/-! ## Bytes -/

/-- The GOT's bytes from `gotW`. -/
def gotByte (k : Nat) : UInt8 :=
  wb (Kraken.label! (runtimeSyms.getD (k / 8) "")).toBitVec.toNat (k % 8)

/-- `FROBENIUS`' table `j`'s entry `i`. -/
def frobW (j i : Nat) : BitVec 64 := ProverAsm.FieldE.frobeniusTable (Field.Inv.sqCount j) i

/-- The bytes of sections `25` to `36`: `Prediction::args`' constants from the static empty group
and `Prediction::own`'s (`workerConsts`), the pools of `over` and `link`, `Cell::UNWRITTEN`, the
cache insert's pools, `walk::<Segment>`'s own (`segConsts`). -/
def workerBytes : List (List UInt8) :=
  SegRun.workerConsts.map (·.2) ++ [SegWalk.poolBytes, SegWalk.poolBytes, List.replicate 32 0] ++
    SegWalk.cachePools.map (·.2) ++ SegWalk.segConsts.map (·.2)

/-- `linkSecs`' pools' bytes. -/
def linkBytes : List (List UInt8) :=
  [SegWalk.poolBytes, List.replicate 16 HashTable.ctrlDeleted,
    List.replicate 16 HashTable.ctrlDeleted]

/-- `srSecs`' object `k`'s byte `o` (`srAddr`): the segment worker's job vtable (no drop, size `8`,
align `8`, `call_once` the shim, `call_mut` and `call` the worker), the `call` words of the fixups'
and the counts' jobs' vtables, the fixups' jump table's offsets (`fixJtVal`), `runRoData`, the
`call` words of `RowSet::append`'s vtables (`appendVts`: their tables' trampolines); `0` for
`IN_TASK`'s TLS descriptor; from `20`, `linkSecs`' pools (`linkBytes`). -/
def srByte (k o : Nat) : UInt8 :=
  if k = 0 then
    (if o < 8 then 0 else if o < 24 then wb 8 (o % 8)
      else if o < 32 then wb (addrOf ExecuteRunShim.entryLabel).toNat (o - 24)
      else if o < 48 then wb (addrOf ExecuteRunClosure0.entryLabel).toNat (o % 8) else 0)
  else if k = 1 then
    (if 40 ≤ o then wb (Kraken.label! finishFixupsTrampoline).toBitVec.toNat (o - 40) else 0)
  else if k = 2 then
    (if 40 ≤ o then wb (Kraken.label! finishCountsTrampoline).toBitVec.toNat (o - 40) else 0)
  else if k = 3 then (if o < 24 then wb (fixJtVal (o / 4)).toNat (o % 4) else 0)
  else if k < 7 then (ExecOnce.runRoData.getD (k - 4) ("", [])).2.getD o 0
  else if k < 13 then
    (if 40 ≤ o then wb (Kraken.label! (appendVts.getD (k - 7) ("", .drow)).2.trampoline).toBitVec.toNat
      (o - 40) else 0)
  else if 20 ≤ k then (linkBytes.getD (k - 20) []).getD o 0
  else 0

/-- Section `9`'s slot past the absent cell's 24 zero bytes: from `0x100`, `place_value`'s pools
(`SegWalk.placeValueTables`), `32` bytes apart (`pvAddr`); from `0x400`, `srSecs`' objects, `64`
bytes apart (`srAddr`). -/
def pvByte (o : Nat) : UInt8 :=
  if 0x100 ≤ o then
    if 0x400 ≤ o then srByte ((o - 0x400) / 0x40) ((o - 0x400) % 0x40)
    else ((SegWalk.placeValueTables.getD ((o - 0x100) / 0x20) ("", [])).2).getD ((o - 0x100) % 0x20) 0
  else 0

/-- Section `j`'s byte `o`: the jump tables' offsets (`jtVal`), the lookups, the Keccak handler's
tables, `FROBENIUS`, the vtable's `call_mut` word, `TABLE`'s `Once` word `3` (incomplete), the error
strings (`Stream::pop`'s templates in section `21`'s slot from `0x100`, `popAddr`, and `format_inner`'s
constants from `0x400`, `fmtAddr`), `place_value`'s
pools in section `9`'s slot (`pvByte`); `0`
elsewhere (the hints' names' tables, which the success paths read only for an index). -/
def roByte (j o : Nat) : UInt8 :=
  if j < 3 then (if o < 4 * jtSize j then wb (jtVal j (o / 4)).toNat (o % 4) else 0)
  else if j = 5 then lcpi0Bytes.getD o 0
  else if j = 6 then Field.Inv.spillBytes.getD o 0
  else if j = 7 then wb (if o % 16 < 8 then (keccakCells.getD (o / 16) (0, 0)).1
      else (keccakCells.getD (o / 16) (0, 0)).2) (o % 8)
  else if j = 8 then ProverAsm.Statement.Keccak.rcBytes.getD o 0
  else if 10 ≤ j ∧ j < 17 then Field.Inv.spillBytes.getD o 0
  else if j = 17 then wb (frobW (o / 2048) (o % 2048 / 8)).toNat (o % 8)
  else if j = 18 then (if 32 ≤ o then wb (Kraken.label! tableClosureLabel).toBitVec.toNat (o - 32) else 0)
  else if j = 19 then (if 656 ≤ o then wb 3 (o - 656) else 0)
  else if j = 20 then (errConsts.getD 0 ("", [])).2.getD o 0
  else if j = 21 then
    (if 0x400 ≤ o then
      (errConsts.getD (5 + (o - 0x400) / 0x100) ("", [])).2.getD ((o - 0x400) % 0x100) 0
    else if 0x100 ≤ o then
      (errConsts.getD (2 + (o - 0x100) / 0x40) ("", [])).2.getD ((o - 0x100) % 0x40) 0
    else (errConsts.getD 1 ("", [])).2.getD o 0)
  else if j = 22 then (if o < 4 * 16 then wb (segJtVal 0 (o / 4)).toNat (o % 4) else 0)
  else if j = 23 then (if o < 4 * 6 then wb (segJtVal 1 (o / 4)).toNat (o % 4) else 0)
  else if j = 24 then (if o < 8 then wb (roAddr 25) o else 0)
  else if 25 ≤ j ∧ j < 37 then (workerBytes.getD (j - 25) []).getD o 0
  else if j = 9 then pvByte o
  else 0

theorem roByte_9 (o : Nat) : roByte 9 o = pvByte o := rfl

/-- The links' table's control bytes (hashbrown's, four buckets): bucket `1` full with the `h2`
`0x4F` of key `1`, the others `EMPTY`; bytes `4` to `19` the trailing group, which repeats the
buckets' from byte `16`. -/
def ctrlByte (j : Nat) : UInt8 := if j = 1 ∨ j = 17 then 0x4F else 0xFF

/-- The page's two used cells' words, by offset: cell `0` written (the limbs `5`, `7`, `11`, count
`0`, state byte `2` at `28`), cell `1` linked (state byte `1` at `60`). -/
def pageWords : List (Nat × Nat) :=
  [(0, 5), (8, 7), (16, 11), (24, 2 * 2 ^ 32), (56, 2 ^ 32)]

/-- The page's byte `q`: its first two cells; `0` past them. -/
def pageByte (q : Nat) : UInt8 := if q < 64 then wordsByte pageWords q else 0

/-- The nonzero words of blocks `6` to `10`, by heap offset: the page table's pointer, the links'
bucket `1` (key `1`, its `Vec<u32>`'s capacity, pointer and length), the link (cell `1`), the
unwritten read (cell `1`), the stream's entries' slice (pointer and length; its cursor `0`). -/
def blkWords : List (Nat × Nat) :=
  [(0xC20, blkAddr 11), (0xE60, 1), (0xE68, 1), (0xE70, blkAddr 8), (0xE78, 1), (0x1020, 1),
    (0x1220, 1), (0x1430, entA), (0x1438, 1)]

/-- The heap's byte `o`: the bump word, the page, each block's size word below it, the strides' one
word `1`, blocks `6` to `10`'s words and control bytes; `0` elsewhere. -/
def heapByte (o : Nat) : UInt8 :=
  if o < 8 then wb heapTop o
  else if 0x1620 ≤ o then (if o < 0x1620 + 0x200000 then pageByte (o - 0x1620) else 0)
  else if 0x18 ≤ o ∧ (o - 0x18) / 0x200 < 12 then
    if (o - 0x18) % 0x200 < 8 then wb (blkSize ((o - 0x18) / 0x200)) ((o - 0x18) % 0x200)
    else if (o - 0x18) / 0x200 = 0 ∧ (o - 0x18) % 0x200 < 16 then wb 1 ((o - 0x18) % 0x200 - 8)
    else if 6 ≤ (o - 0x18) / 0x200 then
      (if 0xEA0 ≤ o ∧ o < 0xEB4 then ctrlByte (o - 0xEA0) else wordsByte blkWords o)
    else 0
  else 0

/-- The objects' nonzero words, by offset from `dBase`: the `Mem` (the page table's and the
unwritten reads' vectors, the g-power table's vectors, the links' table, the program, `used`,
`counts`), the `Run` (one step, its vectors, the profile's `None`), the `Vec<Lanes>`, the plan,
its program and the stream's one entry (a `Vec<F192>` of one value, `3`). -/
def dataWords : List (Nat × Nat) :=
  [(0x100, 1), (0x108, blkAddr 6), (0x110, 1), (0x118, 1), (0x120, blkAddr 9), (0x128, 1),
    (0x130, 1), (0x138, blkAddr 0), (0x140, 1),
    (0x148, 16), (0x150, blkAddr 1), (0x158, 16), (0x160, 16), (0x168, blkAddr 2), (0x170, 16),
    (0x180, 16), (0x188, blkAddr 3), (0x190, 16), (0x198, 16), (0x1A0, blkAddr 4), (0x1A8, 16),
    (0x3B8, ctrlA), (0x3C0, 3), (0x3C8, 2), (0x3D0, 1), (0x3D8, progA), (0x3E0, 2), (0x3F8, 1),
    (0x400, 1), (0x408, blkAddr 10), (0x410, 1), (0x418, 1), (0x420, blkAddr 5), (0x428, 1),
    (0x508, 1),
    (0x438, 8), (0x458, 8), (0x478, 8), (0x498, 8), (0x4B8, 8), (0x4D8, 8), (0x4F0, 2 ^ 64 - 1),
    (0x548, 8),
    (0x608, atA), (0x610, 1), (0x620, 8), (0x638, 4), (0x648, progA),
    (0x688, opsA), (0x690, 1), (0x7C0, 1), (0x7C8, valA), (0x7D0, 1), (0x7E0, 3)]

/-! ## The segment worker's objects -/

/-- The worker's environment (`WorkerEnv`): `env`, the `map_collect` closure, the outputs'
pointer's address, the dispatch closure. -/
abbrev wkEnvA : Nat := dBase + 0x800
abbrev wkMcA : Nat := dBase + 0x810
abbrev wkOpA : Nat := dBase + 0x820
abbrev wkDcA : Nat := dBase + 0x830
/-- The bounds' slice. -/
abbrev wkBpA : Nat := dBase + 0x880
/-- The prediction (96 bytes). -/
abbrev wkPrA : Nat := dBase + 0x890
/-- The page pointers' `Vec`, its two pointers, `par_lo`, the streams' and the counts' `Vec`s. -/
abbrev wkPvA : Nat := dBase + 0x8F0
abbrev wkHpA : Nat := dBase + 0x908
abbrev wkPloA : Nat := dBase + 0x918
abbrev wkSvA : Nat := dBase + 0x920
abbrev wkCvA : Nat := dBase + 0x938
/-- The one stream (40 bytes), its entries' slice (one entry's `Vec<F192>` header) and the entry's
value (24 bytes of zeros). -/
abbrev wkStA : Nat := dBase + 0x960
abbrev wkEsA : Nat := dBase + 0x988
abbrev wkEvA : Nat := dBase + 0x9A0
/-- The outputs' slots. -/
abbrev wkBaseA : Nat := dBase + 0xA00
/-- The first page; the second follows it. Each is `cellBytes * pageCells` bytes of zeros. -/
abbrev wkPageA : Nat := 0x20000000

/-- The worker's nonzero words: the environment's, the bounds `2`, `3`; the prediction's `Vec`s'
dangling pointers, its frame `LOW` (the `u32` at `24`, `next_free` `0` beside it) and its stride
`1` (the `u32` at `88`); the page pointers' `Vec` (two pages) and its pointers; `par_lo`, `Some(LOW)`;
the streams' `Vec` (one stream) and the counts' (one count); the stream (its entries' slice of one
entry, cursor `0`) and its entry's `Vec<F192>` (one value). -/
def workerWords : List (Nat × Nat) :=
  [(0x800, wkMcA), (0x810, wkOpA), (0x818, wkDcA), (0x820, wkBaseA),
    (0x830, wkBpA), (0x838, 2), (0x840, wkPrA), (0x848, wkPvA), (0x850, wkPloA),
    (0x858, memA + 48), (0x860, wkSvA), (0x868, wkCvA), (0x870, planA),
    (0x880, 2), (0x888, 3), (0x898, 8), (0x8A8, 0x10000), (0x8B8, 8), (0x8D0, 8), (0x8E8, 1),
    (0x8F0, 2), (0x8F8, wkHpA), (0x900, 2), (0x908, wkPageA), (0x910, wkPageA + 0x200000),
    (0x918, 1 + 0x10000 * 2 ^ 32), (0x920, 1), (0x928, wkStA), (0x930, 1), (0x938, 1), (0x940, 4),
    (0x948, 1), (0x970, wkEsA), (0x978, 1), (0x988, 1), (0x990, wkEvA), (0x998, 1)]

/-- The g-power table's first powers' lanes. -/
def firstLane (i : Nat) : Nat := (g ^ i).lane.toNat

/-- The objects' byte `o`: the g-power table's first powers, the empty group's `0xFF`s,
`dataWords`, the segment worker's `workerWords`. -/
def dataByte (o : Nat) : UInt8 :=
  if 0x1B8 ≤ o ∧ o < 0x3B8 then wb (firstLane ((o - 0x1B8) / 8)) ((o - 0x1B8) % 8)
  else if 0x580 ≤ o ∧ o < 0x590 then 0xFF
  else wordsByte (dataWords ++ workerWords) o

/-- **The byte at address `i`.** -/
def byteAt (i : Nat) : UInt8 :=
  if i < 0xA000 then (if i = 0x8010 then 1 else 0)
  else if i < 0xA068 then gotByte (i - 0xA000)
  else if i < roBase then 0
  else if i < roAddr 37 then roByte ((i - roBase) / 0x2000) ((i - roBase) % 0x2000)
  else if i < 0x10000000 then 0
  else if i < 0x20000000 then heapByte (i - 0x10000000)
  else if i < dBase then 0
  else if i < dBase + 0x1000 then dataByte (i - dBase)
  else 0

/-- **The witness's memory**: every address mapped. Irreducible: read it by `wmem_get`. -/
@[irreducible] def wmem : DataMem := writeBytes ∅ 0#64 byteAt (2 ^ 64)

theorem wmem_get (p : BitVec 64) : wmem.get? p = some (byteAt p.toNat) := by
  unfold wmem
  rw [get?_writeBytes _ _ _ _ _ (Nat.le_refl _), BitVec.sub_zero, ite_eq_left p.isLt]

theorem wmem_mapped (a : BitVec 64) (n : Nat) : Mapped wmem a n := fun i _ ↦ by
  rw [wmem_get]; rfl

/-! ## Words -/

theorem wb_lt {v n : Nat} (hv : v < 256 ^ n) {i : Nat} (hi : n ≤ i) : wb v i = 0 := by
  unfold wb
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))]
  rfl

/-- **A word of a memory that agrees with `wmem` on it**, from its bytes' equations. -/
theorem wordAt_of_byteAt {d : DataMem} {a : BitVec 64} {n v : Nat} (hnw : a.toNat + n ≤ 2 ^ 64)
    (hd : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = wmem.get? (a + BitVec.ofNat 64 i))
    (hv : v < 256 ^ n) (h : ∀ i < n, byteAt (a.toNat + i) = wb v i) : WordAt d a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    rw [hd i hi, wmem_get, toNat_add_ofNat _ _ (by omega), h i hi]
    rfl

/-- **A word of `wmem`**, from its bytes' equations. -/
theorem wordAt_wmem {a : BitVec 64} {n v : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (hv : v < 256 ^ n)
    (h : ∀ i < n, byteAt (a.toNat + i) = wb v i) : WordAt wmem a n v :=
  wordAt_of_byteAt hnw (fun _ _ ↦ rfl) hv h

/-- Bytes of `wmem`, from their equations. -/
theorem bytesAt_wmem {a : BitVec 64} {bs : List UInt8} (hnw : a.toNat + bs.length ≤ 2 ^ 64)
    (h : ∀ i (hi : i < bs.length), byteAt (a.toNat + i) = bs[i]) : BytesAt wmem a bs :=
  fun i hi ↦ by rw [wmem_get, toNat_add_ofNat _ _ (by omega), h i hi]

/-! ## The zones -/

theorem byteAt_rsv {i : Nat} (h : i < 0xA000) : byteAt i = if i = 0x8010 then 1 else 0 := by
  unfold byteAt; rw [ite_eq_left h]

theorem byteAt_got {k : Nat} (h : k < 0x68) : byteAt (0xA000 + k) = gotByte k := by
  unfold byteAt
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem byteAt_ro {j o : Nat} (hj : j < 37) (ho : o < 0x2000) :
    byteAt (roAddr j + o) = roByte j o := by
  have e1 : (roAddr j + o - roBase) / 0x2000 = j := by simp only [roAddr, roBase]; omega
  have e2 : (roAddr j + o - roBase) % 0x2000 = o := by simp only [roAddr, roBase]; omega
  have c1 : ¬ roAddr j + o < 0xA000 := by simp only [roAddr, roBase]; omega
  have c2 : ¬ roAddr j + o < 0xA068 := by simp only [roAddr, roBase]; omega
  have c3 : ¬ roAddr j + o < roBase := by simp only [roAddr, roBase]; omega
  have c4 : roAddr j + o < roAddr 37 := by simp only [roAddr, roBase]; omega
  unfold byteAt
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4, e1, e2]

theorem byteAt_heap {o : Nat} (h : o < 0x10000000) : byteAt (0x10000000 + o) = heapByte o := by
  have c3 : ¬ 0x10000000 + o < roBase := by simp only [roBase]; omega
  have c4 : ¬ 0x10000000 + o < roAddr 37 := by simp only [roAddr, roBase]; omega
  unfold byteAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right c3, ite_eq_right c4,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem byteAt_data {o : Nat} (h : o < 0x1000) : byteAt (dBase + o) = dataByte o := by
  have c1 : ¬ dBase + o < 0xA000 := by simp only [dBase]; omega
  have c2 : ¬ dBase + o < 0xA068 := by simp only [dBase]; omega
  have c3 : ¬ dBase + o < roBase := by simp only [dBase, roBase]; omega
  have c4 : ¬ dBase + o < roAddr 37 := by simp only [dBase, roAddr, roBase]; omega
  have c5 : ¬ dBase + o < 0x10000000 := by simp only [dBase]; omega
  have c6 : ¬ dBase + o < 0x20000000 := by simp only [dBase]; omega
  have c7 : ¬ dBase + o < dBase := by omega
  have c8 : dBase + o < dBase + 0x1000 := by omega
  unfold byteAt
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
    ite_eq_right c6, ite_eq_right c7, ite_eq_left c8, Nat.add_sub_cancel_left]

/-- A word of the objects' zone at offset `o`, from `dataByte`. -/
theorem dataWord {a : BitVec 64} {o n v : Nat} (ha : a.toNat = dBase + o) (hon : o + n ≤ 0x1000)
    (hv : v < 256 ^ n) (h : ∀ i < n, dataByte (o + i) = wb v i) : WordAt wmem a n v :=
  wordAt_wmem (by rw [ha]; simp only [dBase]; omega) hv fun i hi ↦ by
    rw [ha, Nat.add_assoc, byteAt_data (by omega), h i hi]

/-- A word of the heap at offset `o`, from `heapByte`. -/
theorem heapWord {a : BitVec 64} {o n v : Nat} (ha : a.toNat = 0x10000000 + o)
    (hon : o + n ≤ 0x10000000) (hv : v < 256 ^ n) (h : ∀ i < n, heapByte (o + i) = wb v i) :
    WordAt wmem a n v :=
  wordAt_wmem (by omega) hv fun i hi ↦ by
    rw [ha, Nat.add_assoc, byteAt_heap (by omega), h i hi]

/-- A word of section `j` at offset `o`, from `roByte`. -/
theorem roWord {a : BitVec 64} {j o n v : Nat} (ha : a.toNat = roAddr j + o) (hj : j < 37)
    (hon : o + n ≤ 0x2000) (hv : v < 256 ^ n) (h : ∀ i < n, roByte j (o + i) = wb v i) :
    WordAt wmem a n v :=
  wordAt_wmem (by rw [ha]; simp only [roAddr, roBase]; omega) hv fun i hi ↦ by
    rw [ha, Nat.add_assoc, byteAt_ro hj (by omega), h i hi]

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
