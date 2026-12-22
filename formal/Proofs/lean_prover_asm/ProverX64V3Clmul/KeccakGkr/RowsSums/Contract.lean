module

public import ProverAsm.FieldE.Model
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Runtime.Common
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12

/-!
# `open::rows_and_sums`' claim closures: their contract (x86-64)

`rows_and_sums(n, row)` (`keccak_gkr/src/open.rs:279`) writes the `n` rows `row` gives and folds the
next round's values at `0` and infinity, by `map_reduce_chunks_mut` over chunks of `ROW_CHUNK =
1024` rows, which `map_reduce_with_state` runs on `drain_into_slots`. Its claim closure, with the
row closure inlined, is ingested twice:

- `OpenRowsAndSumsClosure1`: `row` is `step_sumcheck`'s fold of the previous round's rows,
  `interp(pairs[2j][k], pairs[2j + 1][k], c)` (`pairsSrc`, package B-M1);
- `OpenRowsAndSumsClosure12`: `row` is `open`'s own closure, `[mu[t % 16]·pack[t / 16], eq[t],
  input_sums[t][0], gamma·(sums[t][0] + gamma·sums[t][1])]` (`openSrc`, package B-M2).

Each is called by `drain` through the job's vtable (and its `call_once` shim) with RDI the
closure's 16 bytes `[&view, &run]`, RSI, RDX the claim's range of chunks. Per claim it takes the
worker's slot (`WORKER_ID`, `Chunks::get`): an `Option<((), (F192Unreduced, F192Unreduced))>` of
128 bytes, its tag dword `1` when full; an empty slot becomes `Some((), (0, 0))` (the tag word `1`
and 96 zero bytes). For each chunk `t` of the claim it writes rows `1024 t` to
`1024 t + chunkLen n t - 1` (each four `F192`, three words each, `96` bytes) and folds into the
slot's sums, pair by pair, `a[0]·a[2] + a[1]·a[3]` and `d[0]·d[2] + d[1]·d[3]` (`d = a + b`), the
products unreduced (`FieldE.mulUnreduced`, `F192Unreduced.xor`).

The contract is a `JobSpec` (`RowsJobSpec`), generic over the row closure (`RowSrc`: the bytes it
reads, the memory that holds its inputs, its rows): `RsEnv` names the addresses of the claim
closure's pointer chain, `RsInv` says memory holds them, the rows' and the slots' bytes are mapped
and apart from every byte the closure reads and from each other; `rsEff` is a claim's effect. No
claim allocates, so the job keeps no heap and `Same` is equality. A claim stops (a stop entry) on a
failed bounds check, which `RsInv`'s bounds rule out, or on a zero chunk size, which `RsInv` rules
out too; the contract allows a stop all the same (`SpecOrStop`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

/-! ## Values in memory -/

/-- Byte `i < 24` of an `F192`: its limbs `c0`, `c1`, `c2`, little-endian. -/
def f192Byte (x : F192) (i : Nat) : UInt8 :=
  let w := if i < 8 then x.c0 else if i < 16 then x.c1 else x.c2
  UInt8.ofNat (w.toNat / 256 ^ (i % 8))

/-- Byte `i < 48` of an `F192Unreduced`: its coefficients `d0`, `d1`, `d2`, 16 bytes each,
little-endian. -/
def unredByte (u : F192Unreduced) (i : Nat) : UInt8 :=
  let w := if i < 16 then u.d0 else if i < 32 then u.d1 else u.d2
  UInt8.ofNat (w.toNat / 256 ^ (i % 16))

/-- The `F192` at `a`. -/
def f192At (d : DataMem) (a : BitVec 64) : F192 :=
  ⟨BitVec.ofNat 64 (wordOf d a 8), BitVec.ofNat 64 (wordOf d (a + 8#64) 8),
    BitVec.ofNat 64 (wordOf d (a + 16#64) 8)⟩

/-- The `F192`s `f j`, `j < n`, `24` bytes apart from `a`, as memory holds them. -/
def F192sAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → F192) : Prop :=
  ∀ j < n, ∀ i < 24, d.get? (a + BitVec.ofNat 64 (24 * j + i)) = some (f192Byte (f j) i)

/-- The `F192Unreduced` at `a`. -/
def unredAt (d : DataMem) (a : BitVec 64) : F192Unreduced :=
  ⟨BitVec.ofNat 128 (wordOf d a 16), BitVec.ofNat 128 (wordOf d (a + 16#64) 16),
    BitVec.ofNat 128 (wordOf d (a + 32#64) 16)⟩

/-- The zero `F192Unreduced`. -/
def unredZero : F192Unreduced := ⟨0#128, 0#128, 0#128⟩

/-- `n` words `f j` at `a`, each `8` bytes. -/
def WordsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → BitVec 64) : Prop :=
  ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j).toNat

/-! ## The row closure -/

/-- A row: four `F192`. -/
abbrev Row := Fin 4 → F192

/-- `primitives::multilinear::interp`: `lo + t·(lo + hi)`. -/
def interp (lo hi t : F192) : F192 := lo.add (mul t (lo.add hi))

/-- **A row closure**, the captures at `cl`: the bytes it reads (`Rd`), what memory holds for it
(`Inv`, its pointer chain and inputs, readable only through `Rd`), and the rows it gives on the
`n` rows of the job (`row`). -/
structure RowSrc where
  cl : BitVec 64
  Rd : BitVec 64 → Prop
  Inv : DataMem → Prop
  row : ℕ → Row

/-- **`step_sumcheck`'s row closure** (B-M1), `|j| from_fn(|k| interp(pairs[2j][k],
pairs[2j + 1][k], c))`: the captures `[&pairs, &c]` at `cl`, `pairs` a `Vec<[F192; 4]>` (header at
`pv`: buffer `pp`, length `P`), `c` at `cp`; the job's `n` rows need `2 n ≤ P`. -/
def pairsSrc (cl pv pp cp : BitVec 64) (P n : Nat) (pairs : ℕ → Row) (c : F192) : RowSrc where
  cl := cl
  Rd p := InRange cl 16 p ∨ InRange pv 24 p ∨ InRange pp (96 * P) p ∨ InRange cp 24 p
  Inv d := WordsAt d cl 2 (fun j ↦ [pv, cp].getD j 0) ∧ WordAt d (pv + 8#64) 8 pp.toNat ∧
    WordAt d (pv + 16#64) 8 P ∧ (∀ j < P, F192sAt d (pp + BitVec.ofNat 64 (96 * j)) 4 fun k ↦
      if h : k < 4 then pairs j ⟨k, h⟩ else ⟨0, 0, 0⟩) ∧
    F192sAt d cp 1 (fun _ ↦ c) ∧ 2 * n ≤ P ∧ NoWrap cl 16 ∧ NoWrap pv 24 ∧ NoWrap pp (96 * P) ∧
    NoWrap cp 24
  row j k := interp (pairs (2 * j) k) (pairs (2 * j + 1) k) c

/-- `open`'s inputs to its row closure (B-M2): the claim's `mu` (`16` elements), `pack`, `eq`,
`input_sums` (one element per step), `sums` (two per step), `gamma`. -/
structure OpenIn where
  mu : ℕ → F192
  pack : ℕ → F192
  eq : ℕ → F192
  inputSums : ℕ → F192
  sums : ℕ → Fin 2 → F192
  gamma : F192

/-- Where `open`'s row closure's inputs are: the captures at `cl`, `[&claim, &pack, &eq,
&input_sums, &gamma, &sums]`; `claim.mu` at `claim + 72` (the pinned layout of `Claim`); the
vectors' headers `packV`, `eqV`, `inV`, `sumsV` with buffers `packP`, `eqP`, `inP`, `sumsP` and
lengths `packN`, `eqN`, `inN`, `sumsN`; `gamma` at `gp`. -/
structure OpenAddrs where
  cl : BitVec 64
  claim : BitVec 64
  packV : BitVec 64
  eqV : BitVec 64
  inV : BitVec 64
  gp : BitVec 64
  sumsV : BitVec 64
  packP : BitVec 64
  eqP : BitVec 64
  inP : BitVec 64
  sumsP : BitVec 64
  packN : Nat
  eqN : Nat
  inN : Nat
  sumsN : Nat

/-- **`open`'s row closure** (B-M2), `|t| [mu[t % 16]·pack[t / 16], eq[t], input_sums[t][0],
gamma·(sums[t][0] + gamma·sums[t][1])]`, at the addresses `A`; the job's `n` rows inside every
vector. -/
def openSrc (A : OpenAddrs) (n : Nat) (I : OpenIn) : RowSrc where
  cl := A.cl
  Rd p := InRange A.cl 48 p ∨ InRange (A.claim + 72#64) (24 * 16) p ∨ InRange A.packV 24 p ∨
    InRange A.eqV 24 p ∨ InRange A.inV 24 p ∨ InRange A.sumsV 24 p ∨ InRange A.gp 24 p ∨
    InRange A.packP (24 * A.packN) p ∨ InRange A.eqP (24 * A.eqN) p ∨ InRange A.inP (24 * A.inN) p ∨
    InRange A.sumsP (48 * A.sumsN) p
  Inv d := WordsAt d A.cl 6 (fun j ↦ [A.claim, A.packV, A.eqV, A.inV, A.gp, A.sumsV].getD j 0) ∧
    WordsAt d (A.packV + 8#64) 2 (fun j ↦ [A.packP, BitVec.ofNat 64 A.packN].getD j 0) ∧
    WordsAt d (A.eqV + 8#64) 2 (fun j ↦ [A.eqP, BitVec.ofNat 64 A.eqN].getD j 0) ∧
    WordsAt d (A.inV + 8#64) 2 (fun j ↦ [A.inP, BitVec.ofNat 64 A.inN].getD j 0) ∧
    WordsAt d (A.sumsV + 8#64) 2 (fun j ↦ [A.sumsP, BitVec.ofNat 64 A.sumsN].getD j 0) ∧
    F192sAt d (A.claim + 72#64) 16 I.mu ∧ F192sAt d A.packP A.packN I.pack ∧
    F192sAt d A.eqP A.eqN I.eq ∧ F192sAt d A.inP A.inN I.inputSums ∧
    F192sAt d A.sumsP (2 * A.sumsN) (fun j ↦ I.sums (j / 2) (if j % 2 = 0 then 0 else 1)) ∧
    F192sAt d A.gp 1 (fun _ ↦ I.gamma) ∧
    n ≤ 16 * A.packN ∧ n ≤ A.eqN ∧ n ≤ A.inN ∧ n ≤ A.sumsN ∧
    NoWrap A.cl 48 ∧ NoWrap (A.claim + 72#64) (24 * 16) ∧ NoWrap A.packV 24 ∧ NoWrap A.eqV 24 ∧
    NoWrap A.inV 24 ∧ NoWrap A.sumsV 24 ∧ NoWrap A.gp 24 ∧ NoWrap A.packP (24 * A.packN) ∧
    NoWrap A.eqP (24 * A.eqN) ∧ NoWrap A.inP (24 * A.inN) ∧ NoWrap A.sumsP (48 * A.sumsN)
  row t k :=
    if k.val = 0 then mul (I.mu (t % 16)) (I.pack (t / 16)) else if k.val = 1 then I.eq t
    else if k.val = 2 then I.inputSums t else mul I.gamma ((I.sums t 0).add (mul I.gamma (I.sums t 1)))

/-! ## The environment -/

/-- **The claim closure's pointer chain.** `env`: `[view, run]`. `view` (`Chunks` of the slots):
`[slots, 1, T]`. `run` (`map_reduce_with_state`'s closure): its word `2`, `mrc`.
`mrc` (`map_reduce_chunks_mut`'s closure): `[fcl, rowsV]`. `fcl` (`rows_and_sums`' fold closure):
`[cl]`, the row closure's captures. `rowsV` (the rows' chunks): `[rowsP, 1024, n]`. -/
structure RsEnv where
  env : BitVec 64
  view : BitVec 64
  run : BitVec 64
  mrc : BitVec 64
  fcl : BitVec 64
  rowsV : BitVec 64
  rowsP : BitVec 64
  slots : BitVec 64

/-- `ROW_CHUNK`. -/
abbrev rowChunk : Nat := 1024

/-- The job's tasks: the chunks of `n` rows, `⌈n / 1024⌉`. -/
def tasks (n : Nat) : Nat := (n + rowChunk - 1) / rowChunk

/-- Chunk `t`'s rows: `1024`, the last chunk the rest. -/
def chunkLen (n t : Nat) : Nat := min rowChunk (n - rowChunk * t)

/-- Slot `w`'s address: one 128-byte line each. -/
def slotAddr (E : RsEnv) (w : Nat) : BitVec 64 := E.slots + BitVec.ofNat 64 (128 * w)

/-- The 16-byte reduction constant (`G_SPILL_256`'s low bytes) at `lc`, which the inlined
products read by `vmovdqa`: `.LCPI254_0` (B-M1), `.LCPI253_0` (B-M2). -/
def constWord : Nat := 0xc3d8eef59982b4af6c77415a362d1b00

/-- `parallel::WORKER_ID`'s thread-local value. -/
def workerId : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL"

/-- The bytes the claim closure reads: the pointer chain's words, the row closure's, the
constant, `WORKER_ID`'s `tls_index`. -/
def RsRd [Kraken.Labels] (E : RsEnv) (src : RowSrc) (lc : Label) (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange (E.run + 16#64) 8 p ∨ InRange E.mrc 16 p ∨
    InRange E.fcl 8 p ∨ InRange E.rowsV 24 p ∨ src.Rd p ∨ InRange (addrOf lc) 16 p ∨
    InRange (addrOf (workerId ++ "@TLSLD")) 16 p

/-- The rows' bytes: `96` a row. -/
def RowsB (E : RsEnv) (n : Nat) (p : BitVec 64) : Prop := InRange E.rowsP (96 * n) p

/-- The slots' bytes. -/
def SlotsB (E : RsEnv) (T : Nat) (p : BitVec 64) : Prop := InRange E.slots (128 * T) p

/-- **The job's invariant**: memory holds the pointer chain (`T` slots, `n` rows), the row
closure's inputs (`src.Inv`), the constant (16-aligned) and `WORKER_ID`'s `tls_index` (offset `0`);
the rows and the slots are data memory that does not wrap around, apart from each other and from
every byte the closure reads; the chain's words do not wrap around. -/
structure RsInv [Kraken.Labels] (E : RsEnv) (src : RowSrc) (lc : Label) (T n : Nat) (d : DataMem) :
    Prop where
  env : WordsAt d E.env 2 (fun j ↦ [E.view, E.run].getD j 0)
  view : WordsAt d E.view 3 (fun j ↦ [E.slots, 1#64, BitVec.ofNat 64 T].getD j 0)
  run : WordAt d (E.run + 16#64) 8 E.mrc.toNat
  mrc : WordsAt d E.mrc 2 (fun j ↦ [E.fcl, E.rowsV].getD j 0)
  fcl : WordAt d E.fcl 8 src.cl.toNat
  rowsV : WordsAt d E.rowsV 3 (fun j ↦ [E.rowsP, 1024#64, BitVec.ofNat 64 n].getD j 0)
  srcInv : src.Inv d
  const : WordAt d (addrOf lc) 16 constWord ∧ (addrOf lc).toNat % 16 = 0
  tls : Mapped d (addrOf (workerId ++ "@TLSLD")) 16 ∧
    WordAt d (addrOf (workerId ++ "@TLSLD") + 8#64) 8 0
  rowsMapped : Mapped d E.rowsP (96 * n)
  slotsMapped : Mapped d E.slots (128 * T)
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap (E.run + 16#64) 8 ∧ NoWrap E.mrc 16 ∧
    NoWrap E.fcl 8 ∧ NoWrap E.rowsV 24 ∧ NoWrap (addrOf lc) 16 ∧
    NoWrap (addrOf (workerId ++ "@TLSLD")) 16 ∧ NoWrap E.rowsP (96 * n) ∧ NoWrap E.slots (128 * T)
  rowsApart : ∀ p, RowsB E n p → ¬ RsRd E src lc p ∧ ¬ SlotsB E T p
  slotsApart : ∀ p, SlotsB E T p → ¬ RsRd E src lc p

/-- **The job's bytes**, which the closure's stack must not hold: those it reads, the rows, the
slots, and the running thread's `WORKER_ID` at `cell`. -/
def RsJ [Kraken.Labels] (E : RsEnv) (src : RowSrc) (lc : Label) (T n : Nat) (cell : BitVec 64)
    (p : BitVec 64) : Prop :=
  RsRd E src lc p ∨ RowsB E n p ∨ SlotsB E T p ∨ InRange cell 8 p

/-! ## The effect -/

/-- A slot's state: the sums at `0` and at infinity. -/
abbrev Sums := F192Unreduced × F192Unreduced

/-- Slot `a` is full: its tag dword is `1`. -/
def slotFull (d : DataMem) (a : BitVec 64) : Prop := wordOf d a 4 = 1

/-- Slot `a`'s sums: none if it is empty, else its two `F192Unreduced` from `a + 8`. -/
noncomputable def slotSums (d : DataMem) (a : BitVec 64) : Option Sums := by
  classical
  exact if slotFull d a then some (unredAt d (a + 8#64), unredAt d (a + 56#64)) else none

/-- One pair of rows `a`, `b` folded into the sums: `zero ^= a0·a2 ^ a1·a3`,
`infinity ^= d0·d2 ^ d1·d3`, `d = a + b`. -/
def pairStep (acc : Sums) (a b : Row) : Sums :=
  let dd : Row := fun k ↦ (a k).add (b k)
  (acc.1.xor ((mulUnreduced (a 0) (a 2)).xor (mulUnreduced (a 1) (a 3))),
    acc.2.xor ((mulUnreduced (dd 0) (dd 2)).xor (mulUnreduced (dd 1) (dd 3))))

/-- **Chunk `t` folded into the sums**: its pairs `(1024 t + 2 p, 1024 t + 2 p + 1)`, in order; a
last single row is not summed. -/
def chunkStep (row : ℕ → Row) (n : Nat) (acc : Sums) (t : Nat) : Sums :=
  (List.range (chunkLen n t / 2)).foldl
    (fun acc p ↦ pairStep acc (row (rowChunk * t + 2 * p)) (row (rowChunk * t + 2 * p + 1))) acc

/-- Byte `i < 96` of a row. -/
def rowByte (r : Row) (i : Nat) : UInt8 :=
  f192Byte (r ⟨i / 24 % 4, Nat.mod_lt _ (by decide)⟩) (i % 24)

/-- Byte `i < 96` of the sums. -/
def sumsByte (s : Sums) (i : Nat) : UInt8 := if i < 48 then unredByte s.1 i else unredByte s.2 (i - 48)

/-- Chunk `t`'s rows written. -/
def writeChunk (E : RsEnv) (row : ℕ → Row) (n : Nat) (d : DataMem) (t : Nat) : DataMem :=
  writeBytes d (E.rowsP + BitVec.ofNat 64 (96 * (rowChunk * t)))
    (fun i ↦ rowByte (row (rowChunk * t + i / 96)) (i % 96)) (96 * chunkLen n t)

/-- **A claim's effect**: its chunks' rows written; its worker's slot, made full (tag word `1`) if
it was empty, holds its sums (zero if it was empty) with every chunk of the claim folded in. -/
noncomputable def rsEff (E : RsEnv) (row : ℕ → Row) (n : Nat) (c : Claim) (d : DataMem) :
    DataMem := by
  classical
  let ts := List.range' c.start (c.stop - c.start)
  let a := slotAddr E c.worker
  let acc := ts.foldl (chunkStep row n) ((slotSums d a).getD (unredZero, unredZero))
  let d1 := ts.foldl (writeChunk E row n) d
  let d2 := if slotFull d a then d1 else writeBytes d1 a (fun i ↦ if i = 0 then 1 else 0) 8
  exact writeBytes d2 (a + 8#64) (sumsByte acc) 96

/-! ## The contract -/

/-- The job: the claim closure `entry` on the environment, `⌈n / 1024⌉` tasks. -/
def rsJob (E : RsEnv) (n : Nat) (vt : BitVec 64) (entry : Int64) : Job :=
  ⟨E.env, vt, tasks n, entry⟩

/-- **A claim closure's contract**: on every claim, from the job's invariant, the effect `rsEff`,
for any readiness; no heap, `Same` equality. -/
def RowsJobSpec [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (entry : Int64) (lc : Label) (E : RsEnv) (src : RowSrc) (n : Nat) (vt cell : BitVec 64) : Prop :=
  JobSpec rt S T tbs off (rsJob E n vt entry) cell (RsInv E src lc T n) (RsJ E src lc T n cell)
    (fun _ _ ↦ True) (rsEff E src.row n) Eq (fun _ ↦ [])

/-- **What is to be proved of Closure1 (B-M1)**: placed at `k` in a host whose steps keep the
direction flag, `__tls_get_addr`'s contract on the dispatcher's block `tb` with `S'` bytes of
stack and its PLT entry a jump through its GOT slot, `WORKER_ID` at `cell = tb + @DTPOFF` (not
wrapping around), the frame (`544` bytes with the return address) and `S'` within `S`: for every
environment and `step_sumcheck` row closure whose rows and slots are apart from `cell`, Closure1
meets its contract. -/
def Closure1Statement [Host] (k : Nat) (rt : Runtime) (S S' T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (tb vt cell : BitVec 64) : Prop :=
  Placed OpenRowsAndSumsClosure1.code k → DfKept → TlsGetAddrSpec rt S' tb →
    PltJmp "__tls_get_addr" → cell = tb + addrOf (workerId ++ "@DTPOFF") → NoWrap cell 8 →
    544 + S' ≤ S →
    ∀ (E : RsEnv) (cl pv pp cp : BitVec 64) (P n : Nat) (pairs : ℕ → Row) (c : F192),
      (∀ i < 8, ¬ RowsB E n (cell + BitVec.ofNat 64 i) ∧ ¬ SlotsB E T (cell + BitVec.ofNat 64 i)) →
      RowsJobSpec rt S T tbs off (Kraken.label! OpenRowsAndSumsClosure1.entryLabel) ".LCPI254_0" E
        (pairsSrc cl pv pp cp P n pairs c) n vt cell

/-- **What is to be proved of Closure12 (B-M2)**, as `Closure1Statement`, its frame `464` bytes,
for every environment and `open` row closure. -/
def Closure12Statement [Host] (k : Nat) (rt : Runtime) (S S' T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (tb vt cell : BitVec 64) : Prop :=
  Placed OpenRowsAndSumsClosure12.code k → DfKept → TlsGetAddrSpec rt S' tb →
    PltJmp "__tls_get_addr" → cell = tb + addrOf (workerId ++ "@DTPOFF") → NoWrap cell 8 →
    464 + S' ≤ S →
    ∀ (E : RsEnv) (A : OpenAddrs) (n : Nat) (I : OpenIn),
      (∀ i < 8, ¬ RowsB E n (cell + BitVec.ofNat 64 i) ∧ ¬ SlotsB E T (cell + BitVec.ofNat 64 i)) →
      RowsJobSpec rt S T tbs off (Kraken.label! OpenRowsAndSumsClosure12.entryLabel) ".LCPI253_0" E
        (openSrc A n I) n vt cell

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
