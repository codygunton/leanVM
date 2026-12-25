module

public import ProverX64V3Clmul.Execute.ExecOnce.Loop2
public import ProverX64V3Clmul.Execute.ExecOnce.Steps1

/-!
# `execute_once` (x86-64): the facts at the hint map's loop's cuts (`ExecOnce.Cuts2`)

`Entry2 c nc hs ctrl N`: what the loop reads of the program beyond `Entry` and `Entry1`, the hint map
`hs` (`p.decoded.hints`, in the map's order) at the program's `72`:

- `ctrlW`, `nmod`, `al`: the control bytes' address `ctrl` (the word at `72`), `N` of them (a
  multiple of 16), 16-aligned when the map has entries;
- `grp`: each group of 16 control bytes inside the `N` an area of the entry, apart from the result
  and the `Vec` (the objects the function writes);
- `count`: `hs.length` of the `N` bytes full (`fullPos`);
- `bkt`: the `t`-th full byte's bucket below `ctrl`, an area apart from the result and the `Vec`,
  its `u32` key `hs[t].1`, its
  `Vec<RHint>`'s length (at `24`) `hs[t].2.length`;
- `pcLt`: each key below `nc` (the code's bounds check at 192 never fails);
- `hLt`: fewer than `2^32` entries (the table's `u32` `t + 1`).

Producers: `ctrlW`, `nmod`, `al`, `count`, the bucket's key and length from `ProgramLaws.HintMapIn`
(the `ProgramLaws` instance, the representation's integrator); the areas and their apartness from `HintMapIn`'s
`ReadsIn R`, `execute_once`'s areas of the program's blocks and the caller's objects' disjointness
(the `Entry` glue, `ExecOnce.Glue1`'s successor); `pcLt` from `Compiled.Good.pcLt` with the ops' length `nc` (`ProgramIn`'s `VecIn`);
`hLt` from `ValidInput` at `prove`'s entry (`Shim.start_okOr`: `2^logSize` ops, `hs`'s `pc`s
distinct and below it, `Compiled.Good.pcs`), threaded through `execute_with`'s glue. None is a
statement hypothesis.

The loop's state after `t` entries (`LoopAt`): `t` full bytes below `16 G + j0` (group `G`, slot
`j0`); R13 `ctrl - 512 G`, R14 `ctrl + 16 (G + 1)`; `k` (ghost 43) `hmFold`'s; the items left
(ghost 44) `h - t`; the events' length (ghost 45) `t`, capacity `h` (ghost 35); their first `t`
slots `planNew`'s lists (`EventsOk`: the bucket's pointer and length, `k`, `NO_MARK`); the table
`hmFold`'s `at` (`AtOk`); the runtime with the events' and the table's blocks.

The cuts' facts: `PItem` (`item`: R12's low 16 bits group `G`'s full bytes from `j0`), `PGrp`
(`grp`: group `G` done, the next one inside), `PBkt` (`bkt`: slot `b` the lowest left, the bucket
at ghost 38, the event's slot at 39), `PPut` (`put`: the event written, `t + 1`, `pc` at 47, `at[pc]`
at 46), `PEnd` (`mr2`, `p231`: all `h` entries, `planNew`'s `at` and lists).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (fullPos bucketOf)

@[expose] public section

variable [Kraken.Labels]

/-- **What the hint map's loop reads of the program** (producers in the module's doc). -/
structure Entry2 (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) :
    Prop where
  ctrlW : WordAt c.m0.dmem (c.prog + 72#64) 8 ctrl.toNat
  nmod : N % 16 = 0
  al : hs ≠ [] → ctrl.toNat % 16 = 0
  grp : hs ≠ [] → ∀ G, 16 * G + 16 ≤ N → c.fr.Area (ctrl + BitVec.ofNat 64 (16 * G)) 16 ∧
    Apart (ctrl + BitVec.ofNat 64 (16 * G)) 16 c.res 296 ∧
    Apart (ctrl + BitVec.ofNat 64 (16 * G)) 16 c.vec 24
  count : (fullPos c.m0.dmem ctrl N).length = hs.length
  bkt : ∀ t (ht : t < hs.length),
    32 * ((fullPos c.m0.dmem ctrl N).getD t 0 + 1) ≤ ctrl.toNat ∧
      c.fr.Area (bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)) 32 ∧
      Apart (bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)) 32 c.res 296 ∧
      Apart (bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)) 32 c.vec 24 ∧
      WordAt c.m0.dmem (bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)) 4 hs[t].1 ∧
      WordAt c.m0.dmem (bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0) + 24#64) 8
        hs[t].2.length
  pcLt : ∀ e ∈ hs, e.1 < nc
  hLt : hs.length < 2 ^ 32

/-- The bucket of the `i`-th full byte. -/
def bucketAt (c : Call) (ctrl : BitVec 64) (N i : Nat) : BitVec 64 :=
  bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD i 0)

/-- **The events' first `t` slots** at `buf`: slot `i` the `i`-th bucket's `Vec`'s pointer and
length (its bytes `16` to `32`), `k` after `i` entries, `NO_MARK`. -/
def EventsOk (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (d : DataMem) (buf : BitVec 64) (t : Nat) : Prop :=
  ∀ i < t,
    (∀ j < 16, d.get? (buf + BitVec.ofNat 64 (32 * i + j)) =
      c.m0.dmem.get? (bucketAt c ctrl N i + BitVec.ofNat 64 (16 + j))) ∧
    WordAt d (buf + BitVec.ofNat 64 (32 * i + 16)) 8 ((hmFold nc hs i).2.2 % 2 ^ 64) ∧
    WordAt d (buf + BitVec.ofNat 64 (32 * i + 24)) 4 (2 ^ 32 - 1)

/-- **The index table** at `tab`: `at[pc]` for each `pc < nc`. -/
def AtOk (d : DataMem) (tab : BitVec 64) (nc : Nat) (at' : List Nat) : Prop :=
  ∀ pc < nc, WordAt d (tab + BitVec.ofNat 64 (4 * pc)) 4 (at'.getD pc 0)

/-- **The table's block**: none for `nc = 0`, else `4 nc` bytes at ghost 32. -/
def TabBlk (nc : Nat) (g : Nat → BitVec 64) (bl : List Region) : Prop :=
  (nc = 0 ∧ bl = []) ∨ (nc ≠ 0 ∧ bl = [(g 32, 4 * nc)])

/-- **The loop after `t` entries**, at group `G`, slot `j0`. -/
structure LoopAt (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) (t G j0 : Nat) : Prop extends P1Base c nc g d where
  ne : hs ≠ []
  g33 : g 33 = BitVec.ofNat 64 hs.length
  tLe : t ≤ hs.length
  j0Le : j0 ≤ 16
  inN : 16 * G + 16 ≤ N
  tEq : t = ((fullPos c.m0.dmem ctrl N).filter (· < 16 * G + j0)).length
  g41 : g 41 = ctrl - BitVec.ofNat 64 (512 * G)
  g42 : g 42 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  g43 : g 43 = BitVec.ofNat 64 (hmFold nc hs t).2.2
  g44 : g 44 = BitVec.ofNat 64 (hs.length - t)
  g45 : g 45 = BitVec.ofNat 64 t
  g35 : g 35 = BitVec.ofNat 64 hs.length
  rt : ∃ σ' bl, c.fr.RtNow σ' ((g 34, 32 * hs.length) :: bl) d ∧ TabBlk nc g bl ∧
    EventsOk c nc hs ctrl N d.dmem (g 34) t ∧ AtOk d.dmem (g 32) nc (hmFold nc hs t).1

/-- **At `item`** (152): R12's low 16 bits group `G`'s full bytes from `j0`. -/
def PItem (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t G j0, LoopAt c nc hs ctrl N g d t G j0 ∧
    (g 40).toNat % 2 ^ 16 = grpBits c.m0.dmem ctrl G >>> j0 <<< j0

/-- **At `grp`** (157): group `G` done (`j0 = 16`), items left, so the next group is inside. -/
def PGrp (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t G, LoopAt c nc hs ctrl N g d t G 16 ∧ t < hs.length ∧ 16 * (G + 1) + 16 ≤ N

/-- **At `bkt`** (164): slot `b` the lowest left, `t < h`; the bucket (ghost 38) and the event's
slot (ghost 39). -/
def PBkt (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t G b, LoopAt c nc hs ctrl N g d t G b ∧ b < 16 ∧ t < hs.length ∧
    (g 40).toNat % 2 ^ 16 = grpBits c.m0.dmem ctrl G >>> b <<< b ∧
    (grpBits c.m0.dmem ctrl G).testBit b = true ∧
    g 38 = bucketAt c ctrl N t ∧ g 39 = g 34 + BitVec.ofNat 64 (32 * t)

/-- **At `put`** (194): entry `t`'s event written (the length `t + 1` at ghost 45), `pc` (ghost 47)
`hs[t].1`, `at[pc]` (ghost 46) not yet; R12 still with slot `b`. -/
def PPut (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t G b (ht : t < hs.length), LoopAt c nc hs ctrl N (Function.update g 45 (BitVec.ofNat 64 t)) d
      t G b ∧ b < 16 ∧
    (g 40).toNat % 2 ^ 16 = grpBits c.m0.dmem ctrl G >>> b <<< b ∧
    (grpBits c.m0.dmem ctrl G).testBit b = true ∧
    g 45 = BitVec.ofNat 64 (t + 1) ∧ g 38 = bucketAt c ctrl N t ∧
    g 47 = BitVec.ofNat 64 hs[t].1 ∧ g 46 = g 32 + BitVec.ofNat 64 (4 * hs[t].1) ∧
    (∃ σ' bl, c.fr.RtNow σ' ((g 34, 32 * hs.length) :: bl) d ∧ TabBlk nc g bl ∧
      EventsOk c nc hs ctrl N d.dmem (g 34) (t + 1) ∧ AtOk d.dmem (g 32) nc (hmFold nc hs t).1)

/-- **Past the loop** (`mr2`, `p231`): all `h` entries, `planNew`'s `at` and lists; ghost 45 `h`,
ghost 43 the hints' count. -/
structure PEnd (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends P1Base c nc g d where
  g33 : g 33 = BitVec.ofNat 64 hs.length
  g43 : g 43 = BitVec.ofNat 64 (hmFold nc hs hs.length).2.2
  g45 : g 45 = BitVec.ofNat 64 hs.length
  rt : ∃ σ' bl eb, c.fr.RtNow σ' (eb ++ bl) d ∧ TabBlk nc g bl ∧
    EventsOk c nc hs ctrl N d.dmem (g 34) hs.length ∧
    AtOk d.dmem (g 32) nc (hmFold nc hs hs.length).1 ∧
    ((hs = [] ∧ g 34 = 8#64 ∧ g 35 = 0#64 ∧ eb = []) ∨
      (hs ≠ [] ∧ g 35 = BitVec.ofNat 64 hs.length ∧ eb = [(g 34, 32 * hs.length)]))

/-- **After `malloc(56 ⌈h / 1024⌉)`** (`mr2`): its result (ghost 48), the chunks (ghost 49). -/
structure PMr2 (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends PEnd c nc hs ctrl N g d where
  ne : hs ≠ []
  g49 : g 49 = BitVec.ofNat 64 ((hs.length + 1023) / 1024)
  blk : g 48 ≠ 0 → ∃ σ' bl, c.fr.RtNow σ' ((g 48, 56 * ((hs.length + 1023) / 1024)) ::
    (g 34, 32 * hs.length) :: bl) d ∧ TabBlk nc g bl

/-- **At `p231`**: the chunks' buffer (ghost 48) and count (49), R14's low byte `1` exactly when
there is no chunk (ghost 50). -/
structure P231 (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends PEnd c nc hs ctrl N g d where
  g49 : g 49 = BitVec.ofNat 64 ((hs.length + 1023) / 1024)
  chunks : ((hs.length + 1023) / 1024 = 0 ∧ g 48 = 8#64 ∧ (g 50).toNat % 256 = 1) ∨
    ((hs.length + 1023) / 1024 ≠ 0 ∧ (g 50).toNat % 256 = 0 ∧
      ∃ σ' bl, c.fr.RtNow σ' ((g 48, 56 * ((hs.length + 1023) / 1024)) ::
        (g 34, 32 * hs.length) :: bl) d ∧ TabBlk nc g bl)

end

end ProverX64V3Clmul.Execute.ExecOnce
