module

public import ProverX64V3Clmul.PlanNew.Defs
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim

/-!
# `Plan::new`'s job: the contracts (x86-64)

- `PlanNextSpec`: the hints' iterator (`Map<FlatMap<…>>::next`). The iterator at RDI (72 bytes: the
  index's, the names' and the printing flag's addresses at `0`, `8`, `16`; the lists' slice iterator
  at `24`, `32`; the front hints' slice iterator at `40`, `48`, `0` for none; the back one at `56`, always
  none) walks the hints of the lists `lo` to `hi` (`IterAt`, `restOf`). Each call returns the next
  hint's number as the model's `numberStep` numbers it (the index found, or the name pushed and
  inserted), the names, the index and the flag advanced; at the end, none.
- `PlanTaskSpec`: the claim's loop (`for_each`'s closure, user closure inlined) on the tasks
  `[start, stop)`: task `t`'s part (`part L t`) at `out + 56 t`, its two buffers handed out and live,
  the index's table freed, every other byte kept.
- `PlanShimSpec`: the shim (`call_once`), the claim's loop on the job's environment.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Model.Execute

@[expose] public section

/-! ## The iterator -/

/-- What the iterator reads and walks: its own address `it`, the index's, the names' and the flag's
`H`, `N`, `pr`; the lists `L` at `lp`, their hints at `hp`, their names at `sp`; the run's end `hi`. -/
structure NGhost where
  it : BitVec 64
  H : BitVec 64
  N : BitVec 64
  pr : BitVec 64
  lp : BitVec 64
  hp : Nat → BitVec 64
  sp : Nat → Nat → BitVec 64
  L : List (List RHint)
  hi : Nat

namespace NGhost

variable (g : NGhost)

/-- The bytes of the lists, their hints and their names (read only). -/
def HintMem (q : BitVec 64) : Prop :=
  InRange g.lp (32 * g.L.length) q ∨
    ∃ j, ∃ hj : j < g.L.length, InRange (g.hp j) (40 * g.L[j].length) q ∨
      ∃ i, ∃ hi : i < g.L[j].length, ∃ n, g.L[j][i].streamName = some n ∧
        InRange (g.sp j i) (nameBytes n).length q

/-- The hints left from list `j` on, the front list (`j - 1`) from its hint `f`. -/
def restOf (j : Nat) (f : Option Nat) : List RHint :=
  (f.elim [] fun i ↦ (g.L.getD (j - 1) []).drop i) ++ ((g.L.drop j).take (g.hi - j)).flatten

/-- **The iterator's position**: the lists' iterator at list `j` (up to `hi`), the front hints'
iterator none, or at hint `i` of list `j - 1`; the back one none. -/
def IterAt (d : DataMem) (j : Nat) (f : Option Nat) : Prop :=
  j ≤ g.hi ∧ g.hi ≤ g.L.length ∧
    WordAt d (g.it + 24#64) 8 (g.lp + BitVec.ofNat 64 (32 * j)).toNat ∧
    WordAt d (g.it + 32#64) 8 (g.lp + BitVec.ofNat 64 (32 * g.hi)).toNat ∧
    WordAt d (g.it + 56#64) 8 0 ∧
    match f with
    | none => WordAt d (g.it + 40#64) 8 0
    | some i => 0 < j ∧ i ≤ (g.L.getD (j - 1) []).length ∧
        WordAt d (g.it + 40#64) 8 (g.hp (j - 1) + BitVec.ofNat 64 (40 * i)).toNat ∧
        WordAt d (g.it + 48#64) 8 (g.hp (j - 1) + BitVec.ofNat 64 (40 * (g.L.getD (j - 1) []).length)).toNat ∧
        g.hp (j - 1) ≠ 0

/-- The iterator's own words and the words it points at: the iterator, the index's header, the
names' header, the flag. -/
def fixed : List Region := [(g.it, 72), (g.H, 32), (g.N, 24), (g.pr, 1)]

end NGhost

/-- The heap the iterator's state owns: the index's table and the names' buffer. -/
structure NHeap where
  ctrl : BitVec 64
  t : RawTable (List UInt8) IdxVal
  mp : List UInt8 → Option IdxVal
  hv : VecHdr
  np : Nat → BitVec 64

/-- The blocks of the heap. -/
def NHeap.blocks (h : NHeap) : List Region := block 24 h.ctrl h.t.mask ++ h.hv.block 24

/-- What the iterator writes: its own words, its heap's blocks and, for the empty index, nothing of
its static group. -/
def NHeap.writes (g : NGhost) (h : NHeap) : List Region := g.fixed ++ h.blocks

section
variable [Kraken.Labels]

/-- **The iterator's state** in memory `d` with the runtime at `σ`: the names `names` so far and the
flag `printing`, the hints `rest` left; the iterator's words, the lists, the index (its table holding
the names' numbering, `IdxRel`), the names' `Vec`; the runtime in memory; its own words and blocks
apart, not the runtime's, off its GOT slots; the hints' memory not the runtime's, data memory, apart
from what the iterator writes; the names' bytes the hints'. -/
def NState (rt : Runtime) (g : NGhost) (σ : RtState) (d : DataMem) (h : NHeap)
    (names : List (String × Nat)) (printing : Bool) (rest : List RHint) : Prop :=
  RtAt rt σ d ∧
    WordAt d g.it 8 g.H.toNat ∧ WordAt d (g.it + 8#64) 8 g.N.toNat ∧ WordAt d (g.it + 16#64) 8 g.pr.toNat ∧
    (∃ j f, g.IterAt d j f ∧ g.restOf j f = rest) ∧ ListsAt d g.lp g.hp g.sp g.L ∧
    RawTableAt 24 encIdx d g.H h.ctrl h.t ∧ h.t.Rep foldHashStr h.mp ∧
    BlocksLive σ d (block 24 h.ctrl h.t.mask) ∧
    NamesAt d g.N h.hv h.np names ∧ BlocksLive σ d (h.hv.block 24) ∧ 24 * h.hv.cap.toNat < 2 ^ 63 ∧
    IdxRel names h.np h.mp ∧
    (∀ i (hi : i < names.length), ∀ b < (nameBytes names[i].1).length,
      g.HintMem (h.np i + BitVec.ofNat 64 b)) ∧
    d.get? g.pr = some (if printing then 1 else 0) ∧
    Disjoint (g.fixed ++ regions 24 h.ctrl h.t.mask ++ h.hv.block 24) ∧
    NotOwned σ g.fixed ∧ (∀ r ∈ g.fixed, GotApart r.1 r.2) ∧
    ∀ q, g.HintMem q → ¬ σ.own q ∧ (d.get? q).isSome ∧ GotApart q 1 ∧
      ¬ InRegions (g.fixed ++ regions 24 h.ctrl h.t.mask ++ h.hv.block 24) q

/-- **The iterator's call's precondition**: RDI the iterator, the direction flag clear, RSP `8`
modulo `16`, the runtime's precondition for `S` bytes of stack, the iterator's state, and its stack
apart from what it writes and reads. -/
def NextPre (rt : Runtime) (S : Nat) (g : NGhost) (σ : RtState) (h : NHeap) (names : List (String × Nat))
    (printing : Bool) (rest : List RHint) (m : MachineData) : Prop :=
  reg m .rdi = g.it ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧
    NState rt g σ m.dmem h names printing rest ∧
    Disjoint (stackRegion m S :: g.fixed ++ regions 24 h.ctrl h.t.mask ++ h.hv.block 24) ∧
    ∀ q, g.HintMem q → ¬ scratchRet m S q

/-- **The iterator's call's postcondition**: at the end (`rest = []`), none (EAX `0`) and nothing
changed but the iterator's words; else the next hint's number (EAX `1`, EDX the number), as
`numberStep` gives it, the state advanced, the table's and the names' blocks each moved (`Moved`:
the same, or handed out, replacing the old ones), memory changed only in what the iterator writes, the runtime's memory, its stack and
the unmapped, the runtime owning only what it owned, what was unmapped and the old blocks; the
callee-saved registers kept, the direction flag clear. -/
def NextPost (rt : Runtime) (S : Nat) (g : NGhost) (σ : RtState) (h : NHeap) (names : List (String × Nat))
    (printing : Bool) (rest : List RHint) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
  ((rest = [] ∧ (reg m' .rax).setWidth 32 = 0 ∧ NState rt g σ m'.dmem h names printing [] ∧
      SameOutside m.dmem m'.dmem (fun q ↦ InRange g.it 72 q ∨ scratch m S q)) ∨
    ∃ hd rest', rest = hd :: rest' ∧ (reg m' .rax).setWidth 32 = 1 ∧
      ∃ σ' h', let r := numberStep (names, [], printing) hd
        (reg m' .rdx).setWidth 32 = BitVec.ofNat 32 (r.2.1.getD 0 0) ∧
        NState rt g σ' m'.dmem h' r.1 r.2.2 rest' ∧
        SameOutside m.dmem m'.dmem (fun q ↦ InRegions (h.writes g) q ∨ σ.own q ∨ scratch m S q ∨
          (m.dmem.get? q).isNone) ∧
        (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions h.blocks q) ∧
        σ'.live = h'.blocks ++ h.blocks.foldl List.erase σ.live ∧
        Moved S σ σ' m m' (block 24 h.ctrl h.t.mask) (block 24 h'.ctrl h'.t.mask) ∧
        Moved S σ σ' m m' (h.hv.block 24) (h'.hv.block 24))

end

section
variable [Host]

/-- **The hints' iterator's contract**: under `bcmp`'s, the names' `grow_one`'s and the index's
`reserve_rehash`'s contracts, from every state of the iterator, the next hint's number as
`numberStep` gives it, or none at the end; or a stop (a failed allocation). -/
def PlanNextSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ g σ h names printing rest, SpecOrStop (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel)
    (NextPre rt S g σ h names printing rest) (NextPost rt S g σ h names printing rest)

end

end

end ProverX64V3Clmul.PlanNew
