module

public import ProverX64V3Clmul.Shim.StartK.FGInv

/-!
# `start`'s phase G: the facts at its inner cuts

Phase G (`vwOp` to `tail`, `errMap` or `errWit`) decodes the stream records one by one into the
witness's `Vec`. At `streams` (`PStreams`) and `entry5` (`PEntry5`, `Shim/StartK/FGInv.lean`) the
loops' heads; here the cuts between them and the failures' cuts. A stream record `k` is
`c.A.streams[k]!`: its name's index `i` and its value counts' count `n`.

- `LS`: `start` leading to the streams' loop from the `k`th record (`streamsAt`);
- `SPos`: the record `k` (`120(%rsp)`, ghost `84`) and the records' end (`128(%rsp)`, `85`);
- `PName5` (448): the name's index in range;
- `PSo` (456): `string_of`'s result at `16(%rsp)` (ghosts `89` to `91`): `ALLOC_FAILED`, or the
  name's `String`;
- `PVwS` (469): the value counts there, the name saved (`208`, `64`, `184(%rsp)`), the stream's
  `vec_with`'s result (`69` to `71`);
- `PSVec` (480): the stream's `Vec` copied to `264(%rsp)` (`95` to `97`), empty;
- `SDone`: a stream done, before its `push_mut` (at `pushE` or `sVec`);
- `PVwE` (492): an entry's value count `len` (R12, ghost `98`), the values there, its `vec_with`'s
  result;
- `PExt` (509): the entry's values copied into its `Vec<F192>` at `352(%rsp)` (`69`, `70`, `99`);
- `PPushE` (512): the entry pushed into the stream's `Vec<Vec<F192>>`;
- `PPushW5` (535): the stream pushed into the witness;
- `PErr639` (639), `PDropS` (636), `PFreeName` (642): a stream's failure with the name's `String`,
  the stream's `Vec`, the name's buffer.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Kraken.Labels]

/-- **`start` leading to the streams' loop** from the `k`th stream record, the value counts from
the `ke`th and the values from the `kv`th, the witness `w` so far, one stream per record before
the `k`th. -/
def LS (c : SC) (o : List Bool) (names : List String) (prog : List Op)
    (byPc : List (Nat × List RHint)) (w : List (String × List (List E))) (k ke kv : Nat) : Prop :=
  w.length = k ∧ Leads (start c.hd c.ct) o (streamsAt names w (c.A.streams.drop k)
    (c.A.entries.drop ke) (c.ct.values.drop kv) >>= restH c.hd prog byPc)

/-- **The `k`th stream record** at `120(%rsp)` (ghost `84`), the records' end at `128(%rsp)`
(`85`). -/
def SPos (c : SC) (g : Nat → BitVec 64) (k : Nat) : Prop :=
  k < c.A.streams.length ∧ g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧
    g 85 = BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length)

/-- **`ALLOC_FAILED`** in `vec_with`'s or `string_of`'s result at `16(%rsp)`: the word at `16` all
ones (the ghost `j`), the status's bytes at `24`. -/
def AllocFailedAt (c : SC) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop :=
  g j = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt d.dmem (c.base + BitVec.ofNat 64 24 + 8#64) [4, 0, 0, 0]

/-- **A `Vec` `vec_with` made** at `16(%rsp)` (ghosts `69` to `71`) of capacity `n`, elements of
`size` bytes: length `0`, the pointer not `0` and aligned to `8`. -/
def NewVecAt (g : Nat → BitVec 64) (size n : Nat) : Prop :=
  (g 69).toNat = n ∧ g 71 = 0#64 ∧ g 70 ≠ 0#64 ∧ (g 70).toNat % 8 = 0 ∧ size * n + 8 ≤ 2 ^ 63

/-- **At `name5`** (448): `streams`' facts, the `k`th record's name's index (RAX, ghost `86`) in
range. -/
def PName5 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    LS c o names prog byPc w k ke kv ∧ SPos c g k ∧ LeftAt c g ke kv ∧
    (g 86).toNat = (c.A.streams[k]!).1 ∧ (c.A.streams[k]!).1 < names.length ∧
    GCore c g d names prog byPc w []

/-- **After `string_of`** (456): the `k`th record's value counts' count (R13, ghost `87`);
`string_of`'s result at `16(%rsp)` (ghosts `89` to `91`): `ALLOC_FAILED`, or the name's `String`,
its buffer `start`'s. -/
def PSo (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    LS c o names prog byPc w k ke kv ∧ SPos c g k ∧ LeftAt c g ke kv ∧
    (c.A.streams[k]!).1 < names.length ∧ (g 87).toNat = (c.A.streams[k]!).2 ∧
    (((g 89).toNat = 2 ^ 64 - 1 ∧ (g 90).toNat % 2 ^ 32 = allocFailed ∧ GCore c g d names prog byPc w []) ∨
      (NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
        GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat)))

/-- **After the stream's `vec_with`** (469): the record's value counts there (`312(%rsp)`, ghost
`39`, less them), the name's `String` saved (`208`, `64`, `184(%rsp)`, ghosts `89` to `91`);
`vec_with`'s result: `ALLOC_FAILED`, or the stream's `Vec<Vec<F192>>` of capacity `n`. -/
def PVwS (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    LS c o names prog byPc w k ke kv ∧ SPos c g k ∧
    (c.A.streams[k]!).1 < names.length ∧ (g 87).toNat = (c.A.streams[k]!).2 ∧
    ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    ((AllocFailedAt c g d 69 ∧ GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat)) ∨
      (NewVecAt g 24 (c.A.streams[k]!).2 ∧
        GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
          vecBlock 24 (g 69).toNat (g 70).toNat)))

/-- **`entry5`'s facts but `start`'s lead and the values left**: the `k`th record's stream, the
value counts from the `ke`th of which `j` are done, the entries `es`, the name, the stream's `Vec`
(ghosts `95` to `97`); `more` the blocks besides the name's, the entries' and the stream's buffer. -/
def EntryCore (c : SC) (g : Nat → BitVec 64) (d : MachineData) (names : List String)
    (prog : List Op) (byPc : List (Nat × List RHint)) (w : List (String × List (List E)))
    (k ke j : Nat) (es : List (List E)) (more : List HeapBlock) : Prop :=
  SPos c g k ∧ (c.A.streams[k]!).1 < names.length ∧
    ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧ es.length = j ∧
    (g 87).toNat = (c.A.streams[k]!).2 ∧ (g 92).toNat = 8 * j ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    (g 95).toNat = (c.A.streams[k]!).2 ∧ g 96 ≠ 0#64 ∧ (g 96).toNat % 8 = 0 ∧
    24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 24 8 (ColAt d.dmem) (g 95).toNat (g 96).toNat es ∧
    GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
      innerBlocks d.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat ++ more)

/-- `start` leading to the `k`th stream's loop, its entries `es` done, the value counts `lens` and
the values from the `kv`th left. -/
def LE (c : SC) (o : List Bool) (names : List String) (prog : List Op)
    (byPc : List (Nat × List RHint)) (w : List (String × List (List E))) (k ke : Nat)
    (es : List (List E)) (lens : List Nat) (kv : Nat) : Prop :=
  w.length = k ∧ Leads (start c.hd c.ct) o (entriesAt names w names[(c.A.streams[k]!).1]! es lens
    (c.ct.values.drop kv) (c.A.streams.drop (k + 1))
    (c.A.entries.drop (ke + (c.A.streams[k]!).2)) >>= restH c.hd prog byPc)

/-- The value counts of the `k`th stream from its `j`th. -/
def lensOf (c : SC) (k ke j : Nat) : List Nat :=
  (c.A.entries.drop ke).take (c.A.streams[k]!).2 |>.drop j

/-- **The stream's `Vec` copied** (480, `sVec`): `vwS`'s facts with its `vec_with` granted, the
`Vec` at `264(%rsp)` (ghosts `95` to `97`) of capacity `n` and length `0`; `start` leading to the
stream's loop on all its value counts. -/
def PSVec (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    LE c o names prog byPc w k ke [] (lensOf c k ke 0) kv ∧ SPos c g k ∧
    (c.A.streams[k]!).1 < names.length ∧ (g 87).toNat = (c.A.streams[k]!).2 ∧
    ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    (g 95).toNat = (c.A.streams[k]!).2 ∧ (g 97).toNat = 0 ∧ g 96 ≠ 0#64 ∧ (g 96).toNat % 8 = 0 ∧
    24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
    GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
      vecBlock 24 (g 95).toNat (g 96).toNat)

/-- **A stream done** (before its `push_mut`, from `pushE` or `sVec`): its entries `es`, one per
value count, in its `Vec` at `264(%rsp)` (ghosts `95` to `97`, full); `start` leading to the
streams' loop with the stream `(name, es)` pushed. -/
def SDone (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat) (es : List (List E)),
    LS c o names prog byPc (w ++ [(names[(c.A.streams[k]!).1]!, es)]) (k + 1)
      (ke + (c.A.streams[k]!).2) kv ∧ w.length = k ∧ SPos c g k ∧
    (c.A.streams[k]!).1 < names.length ∧ ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧
    es.length = (c.A.streams[k]!).2 ∧ (g 87).toNat = (c.A.streams[k]!).2 ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    (g 95).toNat = (c.A.streams[k]!).2 ∧ (g 97).toNat = (c.A.streams[k]!).2 ∧ g 96 ≠ 0#64 ∧
    (g 96).toNat % 8 = 0 ∧ 24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 24 8 (ColAt d.dmem) (g 95).toNat (g 96).toNat es ∧
    GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
      innerBlocks d.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat)

/-- **After an entry's `vec_with`** (492): `entry5`'s facts, the entry's value count `len` (R12,
ghost `98`), the values there (`320(%rsp)`, ghost `41`, less them); `vec_with`'s result:
`ALLOC_FAILED`, or the entry's `Vec<F192>` of capacity `len`. -/
def PVwE (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv j len : Nat) (lens : List Nat)
    (es : List (List E)),
    LE c o names prog byPc w k ke es (len :: lens) kv ∧ lensOf c k ke j = len :: lens ∧
    (g 98).toNat = len ∧ kv + len ≤ c.A.values.length ∧
    (g 41).toNat = c.A.values.length - (kv + len) ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧ (g 97).toNat = j ∧
    ((AllocFailedAt c g d 69 ∧ EntryCore c g d names prog byPc w k ke j es []) ∨
      (NewVecAt g 24 len ∧ EntryCore c g d names prog byPc w k ke j es (vecBlock 24 (g 69).toNat (g 70).toNat)))

/-- **After `extend_trusted`** (509): the entry's values in its `Vec<F192>` at `352(%rsp)`
(capacity and length `len`, ghosts `69`, `99`; buffer `70`), its buffer `start`'s; the values from
the `kv + len`th left; `start` leading to the stream's loop with the entry. -/
def PExt (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv j len : Nat) (lens : List Nat)
    (es : List (List E)),
    LE c o names prog byPc w k ke (es ++ [(c.ct.values.drop kv |>.take len).map eOf]) lens
      (kv + len) ∧
    lensOf c k ke j = len :: lens ∧ kv + len ≤ c.A.values.length ∧
    (g 41).toNat = c.A.values.length - (kv + len) ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * (kv + len)) % 2 ^ 64 ∧ (g 97).toNat = j ∧
    (g 69).toNat = len ∧ (g 99).toNat = len ∧ g 70 ≠ 0#64 ∧
    ColAt d.dmem (c.base + BitVec.ofNat 64 360) ((c.ct.values.drop kv |>.take len).map eOf) ∧
    EntryCore c g d names prog byPc w k ke j es (vecBlock 24 (g 69).toNat (g 70).toNat)

/-- **After the entry's `push_mut`** (512): the entries `es` done (the last pushed, RBP not yet
past it), the stream's `Vec` holding them. -/
def PPushE (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv j : Nat) (es : List (List E)),
    LE c o names prog byPc w k ke es (lensOf c k ke (j + 1)) kv ∧
    j < (c.A.streams[k]!).2 ∧ kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧ (g 97).toNat = j + 1 ∧
    (SPos c g k ∧ (c.A.streams[k]!).1 < names.length ∧
      ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧ es.length = j + 1 ∧
      (g 87).toNat = (c.A.streams[k]!).2 ∧ (g 92).toNat = 8 * j ∧
      (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
      (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
      NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
      (g 95).toNat = (c.A.streams[k]!).2 ∧ g 96 ≠ 0#64 ∧ (g 96).toNat % 8 = 0 ∧
      24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
      VecBody d.dmem 24 8 (ColAt d.dmem) (g 95).toNat (g 96).toNat es ∧
      GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
        innerBlocks d.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat))

/-- **After the stream's `push_mut`** (535): the stream `(name, es)` pushed into the witness, the
`k`th record still at `120(%rsp)` and its value counts' pointer not yet past them (`176(%rsp)`). -/
def PPushW5 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    LS c o names prog byPc w (k + 1) (ke + (c.A.streams[k]!).2) kv ∧ SPos c g k ∧
    (g 87).toNat = (c.A.streams[k]!).2 ∧ ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧
    GCore c g d names prog byPc w []

/-- **A failure in phase G with the witness and `more`**: `start` failing with the status `s` (R15,
ghost `29`); the names', the instructions', the hint map's, the witness's blocks and `more`
`start`'s; the hint map's table well formed; the witness `w`. -/
def GFail (c : SC) (g : Nat → BitVec 64) (d : MachineData) (more : List HeapBlock) : Prop :=
  ∃ (o : List Bool) (s : Nat) (w : List (String × List (List E))),
    Leads (start c.hd c.ct) o (fail s) ∧ (g 29).toNat = s ∧ s < 2 ^ 32 ∧
    SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more) d ∧
    HintsTableOk d.dmem c.mapA ∧ WitVec d.dmem g w

/-- **A stream's failure with its name's `String`** (639, `.LBB19_106`): its buffer `start`'s. -/
def PErr639 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GFail c g d (vecBlock 1 (g 89).toNat (g 90).toNat) ∧ ((g 89).toNat ≠ 0 → (g 90).toNat ≠ 0)

/-- **A stream's failure with its `Vec<Vec<F192>>`** (636, `.LBB19_113`): its buffers `start`'s,
its length within its capacity. -/
def PDropS (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GFail c g d (vecBlock 1 (g 89).toNat (g 90).toNat ++
      (innerBlocks d.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat)) ∧
    ((g 89).toNat ≠ 0 → (g 90).toNat ≠ 0) ∧ (g 97).toNat ≤ (g 95).toNat

/-- **A failure with the name's buffer** (642, `.LBB19_107`): its capacity not `0`, the block
`start`'s. -/
def PFreeName (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GFail c g d (vecBlock 1 (g 89).toNat (g 90).toNat) ∧ (g 89).toNat ≠ 0

end

end

end ProverX64V3Clmul.Shim.StartK
