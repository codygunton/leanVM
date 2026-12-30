module

public import ProverAsm.Model.End.Entry
public import ProverX64V3Clmul.Execute.WalkMem.BareAt
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.SegWalk.Sites

/-!
# The laws a `ProgramRepr` satisfies: the bytes `execute_once` reads

`ProgramRepr` (`Model/End/Entry.lean`) keeps the `Program` and the witness element abstract.
`cpu::execute::execute_once` (`execute.rs:818`) reads their bytes itself, and hands the program to
`walk::<Mem>` through its `Plan`. `ProgramLaws PR` is what it needs of them, as the pinned build's
code reads them (the offsets of `ProverAsm.Model.End.Repr`'s table, and `walk::<Mem>`'s fields,
`WalkMem.opFields` and `WalkMem.hintFields`). It is no second layout: each law says that
`PR.programAt` (or `PR.witnessElem`) gives these bytes, and that each byte read lies in the value's
own bytes or its heap blocks. The instance for the pinned build's representation proves the laws
from its layout.

* the ops: `prog: Vec<Op>` at `0` (pointer `8`, length `16`), each `Op` 48 bytes, its tag byte and
  its fields (`opFields`).
* `HintMapIn`: `hints: HashMap<u32, Vec<RHint>>` at `72` (control bytes `72`, items `96`), as
  `Plan::new`'s loop iterates it: the control bytes 16-aligned, read in groups of 16 up to `n`; a
  byte below `0x80` a full bucket, bucket `j` the 32 bytes `32 (j + 1)` below the control bytes (its
  `u32` key at `0`, its `Vec<RHint>` at `8`); its entries, in that order, `hs`. Each `RHint` 40 bytes:
  its tag (`hintTag`), its fields (`hintFields`), what they point to (`hintRefs`), and a witness
  hint's name (the `String` at `16`, its `&str` at `24`, `StrRefAt`).
* `main_frame` the `u32` at `120`; the program's sites (`SegWalk.SitesAt`, which `ExecError::new`
  reads).
* `ElemIn`: the witness element `(String, Vec<Vec<F192>>)`, its name's `&str` at `8`, its columns'
  `Vec` at `24`, each column a `Vec<F192>`, each value its three lanes.

The hint map iterates exactly `p.decoded.hints`: the program the contracts take is the one in
memory, whose hints' list `start`'s post orders as the map's buckets (`HintPerm`: a permutation of
the decoded insertion order), so that `Plan::new`'s model (`planOf`) numbers what the code numbers.
-/

namespace ProverAsm.Model.End

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Parameters
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Execute.WalkMem (opTag hintTag opFields hintFields hintRefs)

@[expose] public section

/-- The `n` bytes from `a` are among `R`. -/
def ReadsIn (R : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, R (a + BitVec.ofNat 64 i)

/-- **The `&str` at `a` names `s`**: its pointer at `a`, its length at `a + 8`, its bytes `s`'s
UTF-8, not wrapping around. -/
def StrRefAt (d : DataMem) (a : BitVec 64) (s : String) : Prop :=
  ∃ p : BitVec 64, WordAt d a 8 p.toNat ∧ WordAt d (a + 8#64) 8 s.utf8ByteSize ∧
    BytesAt d p s.toUTF8.toList ∧ NoWrap p s.utf8ByteSize

/-- A `&str` naming `s` at `a`, its 16 bytes and its bytes among `R`. -/
def StrRefIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (s : String) : Prop :=
  StrRefAt d a s ∧ ReadsIn R a 16 ∧
    ∀ p : BitVec 64, WordAt d a 8 p.toNat → ReadsIn R p s.utf8ByteSize

/-- **A `Vec<T>` at `a` holding `xs`**, elements of `size` bytes: its header (`VecHdrAt`), its
buffer not wrapping around, the header and the buffer among `R`, element `j` at `size j` as `elem`
says. -/
def VecIn {α : Type} (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (size : Nat)
    (elem : BitVec 64 → α → Prop) (xs : List α) : Prop :=
  ∃ h : VecHdr, VecHdrAt d a h xs.length ∧ ReadsIn R a 24 ∧ NoWrap h.ptr (size * xs.length) ∧
    ReadsIn R h.ptr (size * xs.length) ∧
    ∀ j (hj : j < xs.length), elem (h.ptr + BitVec.ofNat 64 (size * j)) xs[j]

/-- **The `Op` at `a` is `op`**, as `walk::<Mem>` reads it: its tag byte, its 48 bytes data
memory, its fields. -/
def OpIn (d : DataMem) (a : BitVec 64) (op : Op) : Prop :=
  WordAt d a 1 (opTag op) ∧ Mapped d a 48 ∧ opFields d a op

/-- **The `RHint` at `a` is `h`**: its tag (a `u32`), its fields, its 40 bytes data memory, not
wrapping around and among `R`; what its fields point to among `R`; a witness hint's name the
`&str` at `24`, shorter than `2 ^ 63` bytes (its `String`'s capacity is). -/
def HintIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (h : RHint) : Prop :=
  WordAt d a 4 (hintTag h) ∧ hintFields d a h ∧ Mapped d a 40 ∧ NoWrap a 40 ∧ ReadsIn R a 40 ∧
    (∀ p, hintRefs d a h p → R p) ∧ ∀ s, h.streamName = some s →
      StrRefIn R d (a + 24#64) s ∧ s.utf8ByteSize < 2 ^ 63

/-- The full positions among the first `n` control bytes from `ctrl`, in order: a byte below
`0x80`. -/
def fullPos (d : DataMem) (ctrl : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).filter fun j ↦ decide (((d.get? (ctrl + BitVec.ofNat 64 j)).getD 0).toNat < 0x80)

/-- Bucket `j` of the table whose control bytes are at `ctrl`: the 32 bytes `32 (j + 1)` below. -/
def bucketOf (ctrl : BitVec 64) (j : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (32 * (j + 1))

/-- **The program's `HashMap<u32, Vec<RHint>>` at `a + 72` iterates `hs`**: its control bytes'
address at `72`, its items at `96`; when it has entries, the control bytes 16-aligned, the first `n`
of them (a multiple of `16`) data memory among `R`, not wrapping, each full bucket above address `0`;
at least `hs.length` of them full, the `t`th full bucket (32 bytes among `R`) the `u32` key
`hs[t].1` and the `Vec<RHint>` of `hs[t].2` at `8`, its pointer not null. -/
def HintMapIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (hs : List (Nat × List RHint)) : Prop :=
  ∃ (ctrl : BitVec 64) (n : Nat), WordAt d (a + 72#64) 8 ctrl.toNat ∧
    WordAt d (a + 96#64) 8 hs.length ∧
    (hs ≠ [] → ctrl.toNat % 16 = 0 ∧ n % 16 = 0 ∧ NoWrap ctrl n ∧
      Mapped d ctrl n ∧ ReadsIn R ctrl n ∧ hs.length ≤ (fullPos d ctrl n).length ∧
      ∀ t (ht : t < hs.length),
        32 * ((fullPos d ctrl n).getD t 0 + 1) ≤ ctrl.toNat ∧
        Mapped d (bucketOf ctrl ((fullPos d ctrl n).getD t 0)) 32 ∧
          ReadsIn R (bucketOf ctrl ((fullPos d ctrl n).getD t 0)) 32 ∧
          WordAt d (bucketOf ctrl ((fullPos d ctrl n).getD t 0)) 4 hs[t].1 ∧
          VecIn R d (bucketOf ctrl ((fullPos d ctrl n).getD t 0) + 8#64) 40 (HintIn R d) hs[t].2 ∧
          ∃ v : Nat, WordAt d (bucketOf ctrl ((fullPos d ctrl n).getD t 0) + 16#64) 8 v ∧ v ≠ 0)

/-- **The `Program` at `a` holds `p`**, on the reads `R`: its ops (`VecIn` of `OpIn`, at `0`), its
hint map iterating `p`'s hints in their order (`HintMapIn`), `main_frame` the `u32` at `120`, its
sites (`SitesAt`) and their bytes among `R`; it has no function ranges and no source lines (`BareAt`). -/
def ProgramIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (p : ProverAsm.Model.Shim.Program) : Prop :=
  VecIn R d a 48 (OpIn d) p.decoded.prog ∧
    HintMapIn R d a p.decoded.hints ∧
    WordAt d (a + 120#64) 4 p.decoded.mainFrame ∧ ReadsIn R (a + 120#64) 4 ∧
    ProverX64V3Clmul.Execute.SegWalk.SitesAt d a ∧
    (∀ q, ProverX64V3Clmul.Execute.SegWalk.sitesFoot d a q → R q) ∧
    ProverX64V3Clmul.Execute.WalkMem.BareAt d a

/-- An `F192`'s three lanes at `a`. -/
def LanesAt (d : DataMem) (a : BitVec 64) (v : E) : Prop :=
  WordAt d a 8 v.c0.lane.toNat ∧ WordAt d (a + 8#64) 8 v.c1.lane.toNat ∧
    WordAt d (a + 16#64) 8 v.c2.lane.toNat

/-- **The witness element at `e` holds `x`**, on the reads `R`: its 48 bytes data memory, not
wrapping, among `R`; the name's `&str` at `8`; the columns' `Vec<Vec<F192>>` at `24`. -/
def ElemIn (R : BitVec 64 → Prop) (d : DataMem) (e : BitVec 64) (x : String × List (List E)) :
    Prop :=
  Mapped d e 48 ∧ NoWrap e 48 ∧ ReadsIn R e 48 ∧ StrRefIn R d (e + 8#64) x.1 ∧
    VecIn R d (e + 24#64) 24 (fun c col ↦ VecIn R d c 24 (LanesAt d) col) x.2

/-- **The laws of `PR` that `execute_once` reads by**: a program `PR.programAt` holds is
`ProgramIn` on its 216 bytes and its blocks; a witness element `PR.witnessElem` holds is `ElemIn`
on its 48 bytes and its blocks; each when those bytes and blocks do not wrap around, the program's blocks data memory (as the caller's
live blocks are); a program with hints owns their map's table, a block of `33` bytes
(a 32-byte bucket and a control byte) and more for each entry; the
program's instructions are a `Vec` of a capacity below `2 ^ 63` and an aligned pointer that is not null. The instance
belongs to the representation's (`Program::new`'s integrator). -/
structure ProgramLaws (PR : ProgramRepr) : Prop where
  program : ∀ {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock}, PR.programAt d a p bl → NoWrap a 216 → (∀ b ∈ bl, NoWrap b.1 b.2) →
    (∀ b ∈ bl, Mapped d b.1 b.2) →
    ProgramIn (fun q ↦ InRange a 216 q ∨ InRegions bl q) d a p
  elem : ∀ {d : DataMem} {e : BitVec 64} {x : String × List (List E)}, PR.witnessElem d e x →
    NoWrap e 48 → (∀ b ∈ elemBlocks d e, NoWrap b.1 b.2) →
    ElemIn (fun q ↦ InRange e 48 q ∨ InRegions (elemBlocks d e) q) d e x
  hints : ∀ {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock}, PR.programAt d a p bl → p.decoded.hints ≠ [] →
    ∃ b ∈ bl, 33 * p.decoded.hints.length + 16 ≤ b.2
  progVec : ∀ {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock},
    PR.programAt d a p bl → wordOf d a 8 < 2 ^ 63 ∧ wordOf d (a + 8#64) 8 ≠ 0 ∧ wordOf d (a + 8#64) 8 % 8 = 0

end

end ProverAsm.Model.End
