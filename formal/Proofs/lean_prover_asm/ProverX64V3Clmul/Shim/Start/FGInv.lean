module

public import ProverX64V3Clmul.Shim.Start.F1

/-!
# `start`'s phases F and G: the loops' invariants

The facts at the heads of the inner loops of phase F (`hint`, `.LBB19_139`: a run's hints decoded
one by one into the list's `Vec<RHint>`) and of phase G (`streams`, `.LBB19_95`: the stream records
one by one into the witness; `entry5`, `.LBB19_111`: a stream's value counts one by one into its
`Vec<Vec<F192>>`). Cuts and ghosts: `Shim/Start/GroupsCuts.lean`.

- `listBlocks`: the blocks of a list `Vec<RHint>` (the hints', then the buffer), as the hint map's
  bucket owns them once inserted (`bucketBlocks`);
- `PHint`: the run's records, the hints `acc` decoded so far into the list, `start` leading to the
  inner loop (`listAt`);
- `GCore`: what phase G keeps: `SBase` with the names', the instructions', the hint map's, the
  witness's blocks and the cut's own; the names, the instructions, the hint map holding `byPc`, the
  witness `w`; the entries and values left, `ke` and `kv` used (`LeftAt`);
- `PStreams`: the stream records from the `k`th, `start` leading to the outer loop (`streamsAt`);
- `PEntry5`: the `k`th record's stream, its name copied, the value counts `j` done, `start`
  leading to the inner loop (`entriesAt`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Kraken.Labels]

/-! ## Phase F: a run's list -/

/-- **A list `Vec<RHint>`'s blocks** (capacity `cap`, buffer `p`, `len` hints): each hint's, then
the buffer, as a bucket of the hint map holds them (`bucketBlocks`). -/
def listBlocks (d : DataMem) (cap p len : Nat) : List HeapBlock :=
  ProverAsm.Model.End.arrayBlocks 40 p len (ProverAsm.Model.End.rhintBlocks d) ++ vecBlock 40 cap p

/-- **At `hint`** (`.LBB19_139`, the head of a run's loop): for some oracle prefix `o`, the run's
records `rest.take n` (`n = runLen rest`, R12 at the first, ghost `61`) of which the hints `acc`
are decoded; R15 (`72`) at the next record, RBP (`73`) `88` times the run's records left, `208(%rsp)`
(`77`) `88 n`; the list's `Vec` (`74` to `76`, at `328(%rsp)`) of capacity `n` holding `acc`, its
blocks `start`'s; `start` leading to the run's next record (`listAt`). -/
def PHint (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)) (acc : List RHint),
    RecsAt c prog m (g 61) rest lists ∧ rest ≠ [] ∧
    (g 60).toNat = rest.length - runLen rest ∧ g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) ∧
    g 77 = BitVec.ofNat 64 (88 * runLen rest) ∧ acc.length < runLen rest ∧
    g 72 = g 61 + BitVec.ofNat 64 (88 * acc.length) ∧
    g 73 = BitVec.ofNat 64 (88 * (runLen rest - acc.length)) ∧
    Leads (start c.hd c.ct) o (listAt names m (pcOf (rest.getD 0 [])) acc
      ((rest.take (runLen rest)).drop acc.length) (rest.drop (runLen rest)) arms >>=
        restF c.hd c.ct names prog) ∧
    (g 74).toNat = runLen rest ∧ (g 76).toNat = acc.length ∧ g 75 ≠ 0#64 ∧ (g 75).toNat % 8 = 0 ∧
    40 * runLen rest + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 40 8 (RHintAt d.dmem) (g 74).toNat (g 75).toNat acc ∧
    FCore c (lo g) d names prog m lists arms (listBlocks d.dmem (g 74).toNat (g 75).toNat acc.length)

/-! ## Phase G -/

/-- **The entries and values left**: the value counts from the `ke`th (`312(%rsp)`, ghost `39`, their
count; `176(%rsp)`, `38`, the next one's address) and the values from the `kv`th (`320(%rsp)`, `41`;
`168(%rsp)`, `40`). -/
def LeftAt (c : SC) (g : Nat → BitVec 64) (ke kv : Nat) : Prop :=
  ke ≤ c.A.entries.length ∧ kv ≤ c.A.values.length ∧
    (g 39).toNat = c.A.entries.length - ke ∧
    (g 38).toNat = areaPtr c.pE c.A.entries.length 8 + 8 * ke ∧
    (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = areaPtr c.pV c.A.values.length 8 + 24 * kv

/-- **Phase G's shared facts**: `SBase` with the names', the instructions', the hint map's, the
witness's blocks and `more`; the names `names`, the instructions `prog`, the hint map holding `byPc`,
the witness `w`. -/
structure GCore (c : SC) (g : Nat → BitVec 64) (d : MachineData) (names : List String)
    (prog : List Op) (byPc : List (Nat × List RHint)) (w : List (String × List (List E)))
    (more : List HeapBlock) : Prop where
  base : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
    wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more) d
  names : NamesVec c d.dmem g names
  ops : OpsVec d.dmem g prog
  map : MapHolds c d.dmem c.mapA byPc
  wit : WitVec d.dmem g w

/-- **At `streams`** (`.LBB19_95`, the head of the streams' loop): for some oracle prefix `o`, the
stream records from the `k`th (`120(%rsp)`, ghost `84`, its address; `128(%rsp)`, `85`, their end),
the entries and values left (`LeftAt`); `start` leading to the records' loop (`streamsAt`). -/
def PStreams (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    Leads (start c.hd c.ct) o (streamsAt names w (c.A.streams.drop k) (c.A.entries.drop ke)
      (c.ct.values.drop kv) >>= restH c.hd prog byPc) ∧
    k < c.A.streams.length ∧ g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧
    g 85 = BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length) ∧ LeftAt c g ke kv ∧
    GCore c g d names prog byPc w []

/-- A `String`'s bytes (`208(%rsp)` the capacity, `64(%rsp)` the buffer, `184(%rsp)` the length):
`s`'s, capacity and length its byte count. -/
def NameStr (d : DataMem) (cap p len : Nat) (s : String) : Prop :=
  cap = s.toUTF8.size ∧ len = s.toUTF8.size ∧ (cap ≠ 0 → p ≠ 0) ∧
    BytesAt d (BitVec.ofNat 64 p) s.toUTF8.toList

/-- **At `entry5`** (`.LBB19_111`, the head of a stream's loop): for some oracle prefix `o`, the
`k`th stream record `(i, n)` (R13, ghost `87`, `n`), its name `names[i]` copied (`208`, `64`,
`184(%rsp)`, ghosts `89` to `91`), its value counts from the `ke`th of which `j` are done (RBP, `92`,
`8 j`), the values from the `kv`th, the stream's `Vec<Vec<F192>>` (`264(%rsp)`, `95` to `97`) of
capacity `n` holding the entries `es` so far; `start` leading to the stream's loop (`entriesAt`). -/
def PEntry5 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv j : Nat) (es : List (List E)),
    k < c.A.streams.length ∧ (c.A.streams[k]!).1 < names.length ∧
    ke + (c.A.streams[k]!).2 ≤ c.A.entries.length ∧ j < (c.A.streams[k]!).2 ∧ es.length = j ∧
    Leads (start c.hd c.ct) o (entriesAt names w names[(c.A.streams[k]!).1]! es
      ((c.A.entries.drop ke).take (c.A.streams[k]!).2 |>.drop j) (c.ct.values.drop kv)
      (c.A.streams.drop (k + 1)) (c.A.entries.drop (ke + (c.A.streams[k]!).2)) >>=
        restH c.hd prog byPc) ∧
    (g 87).toNat = (c.A.streams[k]!).2 ∧ (g 92).toNat = 8 * j ∧
    g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧ g 85 = BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length) ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = areaPtr c.pE c.A.entries.length 8 + 8 * ke ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = areaPtr c.pV c.A.values.length 8 + 24 * kv ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    (g 95).toNat = (c.A.streams[k]!).2 ∧ (g 97).toNat = j ∧ g 96 ≠ 0#64 ∧ (g 96).toNat % 8 = 0 ∧
    24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 24 8 (ColAt d.dmem) (g 95).toNat (g 96).toNat es ∧
    GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
      innerBlocks d.dmem (g 96) 0 j ++ vecBlock 24 (g 95).toNat (g 96).toNat)

end

end

end ProverX64V3Clmul.Shim.Start
