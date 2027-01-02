module

public import ProverX64V3Clmul.Shim.StartK.F1

/-!
# `start`'s phases F and G: the loops' invariants

The facts at the heads of the inner loops of phase F (`hint`, `.LBB19_139`: a run's hints decoded
one by one into the list's `Vec<RHint>`) and of phase G (`streams`, `.LBB19_95`: the stream records
one by one into the witness; `entry5`, `.LBB19_111`: a stream's value counts one by one into its
`Vec<Vec<F192>>`). Cuts and ghosts: `Shim/StartK/GroupsCuts.lean`.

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

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Host]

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

/-- **After `decode_hint`** (390): `hint`'s facts, `decode_hint` consuming `orc` on the run's next
record with the result `r`, the hint's status word at `16(%rsp)` (ghost `78`): on a failure `s`, its
low half all ones, its high half `s`, the blocks `start` owns as before; on success the `RHint` at
`16(%rsp)` with its blocks (`rhintBlocks`) new and `start`'s, the arm sizes left `arms'`. -/
def PDh (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)) (acc : List RHint) (orc : List Bool)
    (r : Except Nat (RHint × List Nat)),
    RecsAt c prog m (g 61) rest lists ∧ rest ≠ [] ∧
    (g 60).toNat = rest.length - runLen rest ∧ g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) ∧
    g 77 = BitVec.ofNat 64 (88 * runLen rest) ∧ acc.length < runLen rest ∧
    g 72 = g 61 + BitVec.ofNat 64 (88 * acc.length) ∧
    g 73 = BitVec.ofNat 64 (88 * (runLen rest - acc.length)) ∧
    Leads (start c.hd c.ct) o (listAt names m (pcOf (rest.getD 0 [])) acc
      ((rest.take (runLen rest)).drop acc.length) (rest.drop (runLen rest)) arms >>=
        restF c.hd c.ct names prog) ∧
    Consumes (decodeHint (((rest.take (runLen rest)).drop acc.length).getD 0 []) names arms) orc r ∧
    (g 74).toNat = runLen rest ∧ (g 76).toNat = acc.length ∧ g 75 ≠ 0#64 ∧ (g 75).toNat % 8 = 0 ∧
    40 * runLen rest + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 40 8 (RHintAt d.dmem) (g 74).toNat (g 75).toNat acc ∧
    ((∃ s, r = .error s ∧ (s = ProverAsm.Model.Shim.allocFailed → Host.refuses) ∧ (g 78).toNat % 2 ^ 32 = 2 ^ 32 - 1 ∧ (g 78).toNat / 2 ^ 32 = s ∧
        SBase c (nameOpBlocks (lo g) ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
          listBlocks d.dmem (g 74).toNat (g 75).toNat acc.length) d ∧
        MapHolds c d.dmem c.mapA m) ∨
      (∃ h arms', r = .ok (h, arms') ∧ (g 78).toNat % 2 ^ 32 < 16 ∧
        RHintAt d.dmem (c.base + BitVec.ofNat 64 24) h ∧
        FCore c (lo g) d names prog m lists arms'
          (listBlocks d.dmem (g 74).toNat (g 75).toNat acc.length ++
            ProverAsm.Model.End.rhintBlocks d.dmem (c.base + BitVec.ofNat 64 24))))

/-- **After the list's `push_mut`** (403): the hints `acc` decoded so far, the last one pushed (R15
and RBP not yet past it); `start` leading to the run's next record. -/
def PPushed (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)) (acc : List RHint),
    RecsAt c prog m (g 61) rest lists ∧ rest ≠ [] ∧
    (g 60).toNat = rest.length - runLen rest ∧ g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) ∧
    g 77 = BitVec.ofNat 64 (88 * runLen rest) ∧ 0 < acc.length ∧ acc.length ≤ runLen rest ∧
    g 72 = g 61 + BitVec.ofNat 64 (88 * (acc.length - 1)) ∧
    g 73 = BitVec.ofNat 64 (88 * (runLen rest - (acc.length - 1))) ∧
    Leads (start c.hd c.ct) o (listAt names m (pcOf (rest.getD 0 [])) acc
      ((rest.take (runLen rest)).drop acc.length) (rest.drop (runLen rest)) arms >>=
        restF c.hd c.ct names prog) ∧
    (g 74).toNat = runLen rest ∧ (g 76).toNat = acc.length ∧ g 75 ≠ 0#64 ∧ (g 75).toNat % 8 = 0 ∧
    40 * runLen rest + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 40 8 (RHintAt d.dmem) (g 74).toNat (g 75).toNat acc ∧
    FCore c (lo g) d names prog m lists arms (listBlocks d.dmem (g 74).toNat (g 75).toNat acc.length)

/-- **After `insert`** (412): the run's list in the map `m`, the records `tail` past the run (`208(%rsp)`
plus R12 at the first, RBX their count), `insert`'s `None` at `16(%rsp)` (ghost `83`);
`start` leading to the lists' loop. -/
def PIns (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (tail : List (List Nat)),
    RecsAt c prog m (g 77 + g 61) tail lists ∧ (g 60).toNat = tail.length ∧
    (g 83).toNat = 2 ^ 64 - 1 ∧
    Leads (start c.hd c.ct) o (hintsAt names m tail arms >>= restF c.hd c.ct names prog) ∧
    FCore c (lo g) d names prog m lists arms []

/-- **After the drop of `insert`'s `None`** (415): the lists' loop's head, its records `rest` (R12
at the first, RBX their count), possibly none. -/
def PDropt (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)),
    RecsAt c prog m (g 61) rest lists ∧ (g 60).toNat = rest.length ∧
    Leads (start c.hd c.ct) o (hintsAt names m rest arms >>= restF c.hd c.ct names prog) ∧
    FCore c (lo g) d names prog m lists arms []

/-- **No hint record left** (418): the map `m` done, the arm sizes `arms` left (R14, ghost `43`,
their count); `start` leading to `restF`. -/
def PL91 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat),
    Leads (start c.hd c.ct) o (restF c.hd c.ct names prog (m, arms)) ∧
    FCore c (lo g) d names prog m lists arms []

/-- **After the witness's `vec_with`** (426): its result's words at `16(%rsp)` (ghosts `69` to
`71`): `ALLOC_FAILED` and `start` failing so; or the witness's `Vec` of capacity the stream records'
count (ghost `37`), length `0`, owned, and `start` leading to the streams' loop. -/
def PVwOp (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat),
    ((g 69 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
        BytesAt d.dmem (c.base + BitVec.ofNat 64 24 + 8#64) [4, 0, 0, 0] ∧
        Fails c o allocFailed ∧ FCore c (lo g) d names prog m lists [] []) ∨
      (g 69 = g 37 ∧ g 71 = 0#64 ∧ g 70 ≠ 0#64 ∧ (g 70).toNat % 8 = 0 ∧
        48 * (g 69).toNat < 2 ^ 63 ∧
        Leads (start c.hd c.ct) o (streamsAt names [] c.A.streams c.A.entries c.ct.values >>=
          restH c.hd prog m) ∧
        FCore c (lo g) d names prog m lists [] (vecBlock 48 (g 69).toNat (g 70).toNat)))

/-- **`decode_hint`'s failure** (568): `start` failing with the status `s` (R15, ghost `29`); the
list's `Vec` (`328(%rsp)`, ghosts `74` to `76`) holding the hints `acc`, its blocks `start`'s. -/
def PDhErr (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (s : Nat) (acc : List RHint), Fails c o s ∧
    (g 29).toNat = s ∧ s < 2 ^ 32 ∧
    SBase c (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      listBlocks d.dmem (g 74).toNat (g 75).toNat acc.length) d ∧
    HintsTableOk d.dmem c.mapA ∧ (g 76).toNat = acc.length ∧ g 75 ≠ 0#64 ∧
    VecBody d.dmem 40 8 (RHintAt d.dmem) (g 74).toNat (g 75).toNat acc

/-! ## Phase G -/

/-- **The entries and values left**: the value counts from the `ke`th (`312(%rsp)`, ghost `39`, their
count; `176(%rsp)`, `38`, the next one's address) and the values from the `kv`th (`320(%rsp)`, `41`;
`168(%rsp)`, `40`). -/
def LeftAt (c : SC) (g : Nat → BitVec 64) (ke kv : Nat) : Prop :=
  ke ≤ c.A.entries.length ∧ kv ≤ c.A.values.length ∧
    (g 39).toNat = c.A.entries.length - ke ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64

/-- **Phase G's shared facts**: `SBase` with the names', the instructions', the hint map's, the
witness's blocks and `more`; the names `names`, the instructions `prog`, the hint map holding `byPc`,
the witness `w`; the empty singleton's control bytes the static group. -/
structure GCore (c : SC) (g : Nat → BitVec 64) (d : MachineData) (names : List String)
    (prog : List Op) (byPc : List (Nat × List RHint)) (w : List (String × List (List E)))
    (more : List HeapBlock) : Prop where
  base : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
    wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more) d
  names : NamesVec c d.dmem g names
  ops : OpsVec d.dmem g prog
  map : MapHolds c d.dmem c.mapA byPc
  wit : WitVec d.dmem g w
  /-- The empty singleton's control bytes the static group. -/
  stat : CtrlStatic d.dmem c.mapA
  /-- The witness's capacity the stream records' count. -/
  wcap : (g 52).toNat = c.A.streams.length

/-- **At `streams`** (`.LBB19_95`, the head of the streams' loop): for some oracle prefix `o`, the
stream records from the `k`th (`120(%rsp)`, ghost `84`, its address; `128(%rsp)`, `85`, their end),
the entries and values left (`LeftAt`); `start` leading to the records' loop (`streamsAt`). -/
def PStreams (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (k ke kv : Nat),
    Leads (start c.hd c.ct) o (streamsAt names w (c.A.streams.drop k) (c.A.entries.drop ke)
      (c.ct.values.drop kv) >>= restH c.hd prog byPc) ∧ w.length = k ∧
    k < c.A.streams.length ∧ g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧
    g 85 = BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length) ∧ LeftAt c g ke kv ∧
    GCore c g d names prog byPc w []

/-- A `String`'s bytes (`208(%rsp)` the capacity, `64(%rsp)` the buffer, `184(%rsp)` the length):
`s`'s, capacity and length its byte count, below `2 ^ 63`, the buffer not null. -/
def NameStr (d : DataMem) (cap p len : Nat) (s : String) : Prop :=
  cap = s.toUTF8.size ∧ len = s.toUTF8.size ∧ s.toUTF8.size < 2 ^ 63 ∧ p ≠ 0 ∧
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
        restH c.hd prog byPc) ∧ w.length = k ∧
    (g 87).toNat = (c.A.streams[k]!).2 ∧ (g 92).toNat = 8 * j ∧
    g 84 = BitVec.ofNat 64 (c.pS + 16 * k) ∧ g 85 = BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length) ∧
    (g 39).toNat = c.A.entries.length - (ke + (c.A.streams[k]!).2) ∧
    (g 38).toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64 ∧
    kv ≤ c.A.values.length ∧ (g 41).toNat = c.A.values.length - kv ∧
    (g 40).toNat = (areaPtr c.pV c.A.values.length 8 + 24 * kv) % 2 ^ 64 ∧
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! ∧
    (g 95).toNat = (c.A.streams[k]!).2 ∧ (g 97).toNat = j ∧ g 96 ≠ 0#64 ∧ (g 96).toNat % 8 = 0 ∧
    24 * (c.A.streams[k]!).2 + 8 ≤ 2 ^ 63 ∧
    VecBody d.dmem 24 8 (ColAt d.dmem) (g 95).toNat (g 96).toNat es ∧
    GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
      innerBlocks d.dmem (g 96) 0 j ++ vecBlock 24 (g 95).toNat (g 96).toNat)

end

end

end ProverX64V3Clmul.Shim.StartK
