module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverAsm.Model.Segments.SegEmits
public import ProverX64V3Clmul.Execute.SegWalk.RunStep

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the state between its pieces

The handler's pieces (`Contract.lean`'s table) meet at their entry cuts:

| piece | from | precondition | to | postcondition |
|---|---|---|---|---|
| `read` (`ReadSpec`) | 4602 | `OpPre` | 5456 / 9660, 10190 | `A2Pre` at `readE`'s machine / its fault |
| `a2` (`A2Spec`) | 5456 | `A2Pre` | 6485 / 9580 | `A3Pre` at `a2Res`'s machine / its fault |
| `a3` (`A3Spec`) | 6485 | `A3Pre` | 6503 / 9884 | `WritePre` / `OutOfMemory` |
| `write` (`WriteSpec`) | 6503 | `WritePre` | 8317 | `BumpsPre` at `writeOf`'s machine |
| `bumps` (`BumpsSpec`) | 8317 | `BumpsPre` | 9534 | `OpNext` at `bumpsRow`'s machine |

`Mid` (as `Jump.Mid`, for `Deref`'s writes): RSP `R`, the direction flag clear, the frame's bytes
outside `fw` as at the entry (`OpEnd`); the segment's machine at `s` stepped from the entry
(`SegStep`: no piece before `bumps` touches the rows), the rows' tables in place, the machine on
its segment (`SegOn`, `FrameOk`), the frame's words the pieces reload. Each piece's precondition
adds the registers and the frame's words in `fw` that the next pieces read: the mode byte at
`144(%rsp)` (stored by `read`), `o3` at `48(%rsp)` (the dispatch's) then `a3`, `a2` at
`32(%rsp)`, the pc's `pc + 2` in RBP (the dispatch's, for `.pc`'s `g^(pc + 2)`), `fp` at
`64(%rsp)` (`HintLocals`' scratch word, which `write` overwrites).

From `a3` on, `a2` at `32(%rsp)` is a `u32` (`GLog.derefB` spills `GPow::find`'s EDX with
`movq %rdx`, the upper half unknown): every later reader takes only its low 32 bits (ESI, EAX, a
`movl` store, or `u32Arg` of `over`, `spread`, `link`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells Fault cellAt asBase)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff ArithFrame)

@[expose] public section

/-- **The frame's words the handler reads beside `OpPre`'s**, at the entry and kept (outside
`fw`): `Xor`/`Mul`'s (`ArithFrame`: the pending counts' `RawVec` at `176`, the fixups' at `488`,
the program at `88`), and the segment's cache (`496(%rsp)`, the segment's `192`), which
`g_log_below`'s insert takes. -/
def DerefFrame (c : OpCtx) : Prop :=
  ArithFrame c ∧ WordAt c.m0.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat

/-- **`p.as_base()`** after the read: `p`'s base coordinate, `p` and the machine `s'`, or `p`'s
`WildPointer`. The one matcher on `asBase`, shared by `readM` and `readE`. -/
def baseRes {M : Type} (p : E) (s' : M) : Except Fault (K × E × M) :=
  match asBase p with
  | none => .error (.wildPointer p)
  | some pAddr => .ok (pAddr, p, s')

/-- **`DEREF`'s read on any machine** (`execute.rs`'s `a1 = cell_at(fp, o1)`, `p = read(a1)`,
`p.as_base()`). -/
def readM {M : Type} [ProverAsm.Model.Execute.Machine M] (s : M) (fp o1 : Nat) :
    Except Fault (K × E × M) :=
  (cellAt fp o1).bind fun a1 ↦
    baseRes (ProverAsm.Model.Execute.Machine.read s a1).1
      (ProverAsm.Model.Execute.Machine.read s a1).2.2

/-- **`DEREF`'s read** on a segment's machine: `p`'s base coordinate, `p`, the machine after the
read; or `a1`'s `OutOfMemory`, or `p`'s `WildPointer`. -/
def readE (s : SegMem GPow) (fp o1 : Nat) : Except Fault (K × E × SegMem GPow) :=
  (cellAt fp o1).bind fun a1 ↦ baseRes (s.read a1).1 (s.read a1).2.2

theorem readM_seg (s : SegMem GPow) (fp o1 : Nat) : readM s fp o1 = readE s fp o1 := by
  simp only [readM, readE, read_seg]

/-- **The model's `DEREF` on any machine, split at the read**: `readM`, then `a2Res` of the first
`g_log_below` and `tailM`. -/
theorem deref_readM {M : Type} [ProverAsm.Model.Execute.Machine M]
    (plan : ProverAsm.Model.Execute.Plan) (ks : Array KeccakState)
    (r : ProverAsm.Model.Execute.Run) (o1 o2 o3 : Nat) (mode : DerefMode) (s : M) :
    ProverAsm.Model.Execute.runOpS plan ks r (.deref o1 o2 o3 mode) s =
      (readM s r.fp o1).bind fun x ↦
        (a2Res (ProverAsm.Model.Execute.Machine.gLogBelow x.2.2 x.1 maxCells) x.1 o2
          x.2.1).bind (tailM ks r o3 mode) := by
  rw [deref_apply, readM]
  rcases cellAt r.fp o1 with f | a1
  · rfl
  simp only [ProverAsm.Model.Execute.Except.ok_bind']
  unfold baseRes
  rcases asBase (ProverAsm.Model.Execute.Machine.read s a1).1 with _ | pAddr
  · rfl
  · simp only [ProverAsm.Model.Execute.Except.ok_bind']

/-- **`DEREF` after the read**, on any machine: `a2Res` of the first `g_log_below` of the base
coordinate `a`, then `tailM`. A named continuation, so that a chain on `SegMem` rewrites it by
`contM_seg` instead of reducing a `fun` applied to the read's triple. -/
def contM {M : Type} [ProverAsm.Model.Execute.Machine M] (ks : Array KeccakState)
    (r : ProverAsm.Model.Execute.Run) (o2 o3 : Nat) (mode : DerefMode) :
    K × E × M → Except Fault ((ProverAsm.Model.Execute.Run × Array KeccakState) × M)
  | (a, p, s') =>
    (a2Res (ProverAsm.Model.Execute.Machine.gLogBelow s' a maxCells) a o2 p).bind
      (tailM ks r o3 mode)

/-- **The model's `DEREF` on any machine**: `readM`, then `contM`. -/
theorem deref_readK {M : Type} [ProverAsm.Model.Execute.Machine M]
    (plan : ProverAsm.Model.Execute.Plan) (ks : Array KeccakState)
    (r : ProverAsm.Model.Execute.Run) (o1 o2 o3 : Nat) (mode : DerefMode) (s : M) :
    ProverAsm.Model.Execute.runOpS plan ks r (.deref o1 o2 o3 mode) s =
      (readM s r.fp o1).bind (contM ks r o2 o3 mode) := by
  rw [deref_readM]
  congr 1

/-- **The model's `DEREF` split at the read**, on a segment's machine: `deref_readK` instantiated,
the read through `readM_seg`. -/
theorem deref_read (plan : ProverAsm.Model.Execute.Plan) (ks : Array KeccakState)
    (r : ProverAsm.Model.Execute.Run) (o1 o2 o3 : Nat) (mode : DerefMode) (s : SegMem GPow) :
    ProverAsm.Model.Execute.runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) s =
      (readE s r.fp o1).bind (contM ks r o2 o3 mode) := by
  rw [deref_readK, readM_seg]

/-- **`contM` on a segment's machine**, at the read's triple: `gLogBelow_seg`. -/
theorem contM_seg (ks : Array KeccakState) (r : ProverAsm.Model.Execute.Run) (o2 o3 : Nat)
    (mode : DerefMode) (pAddr : K) (p : E) (s1 : SegMem GPow) :
    contM ks r o2 o3 mode (pAddr, p, s1) =
      (a2Res (s1.gLogBelow pAddr maxCells) pAddr o2 p).bind (tailM ks r o3 mode) := by
  rw [contM, gLogBelow_seg]

/-- **Between the handler's pieces before the bumps**, at `m`, the segment's machine at `s`: the
handler's end so far (`OpEnd`); the machine stepped from the entry (`SegStep`), the rows' tables
in place, the machine on its segment at `m` (`SegOn`, `FrameOk`), the lookups apart from `TABLE`,
the rows' blocks apart from the machine (`RowsOff`); the read's count pending (`nbump = 1`), the
two bumps' room (`CountsFit 2`), table `3`'s rows as at the entry; RSP's alignment, the segment's
pointer at `0(%rsp)`, `DerefFrame`'s words, `fp` at `124(%rsp)`, `a1`'s count at `160(%rsp)`. -/
structure Mid [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb'
  /-- The handler's entry, for chaining a piece's step (`SegStep.trans`). -/
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  /-- The segment's ranges are the entry's, so its reads are (`HIn.of_segStep`). -/
  ranges : SegMem.SameRanges c.s s
  /-- The segment's cache is sound, which `g_log_below`'s and `g_note`'s inserts take. -/
  cache : CacheSound s
  /-- The entry's own cells in its pages (`HFrame.ownPaged`). -/
  ownPaged : ∀ t, c.s.own t = true → t < pageCells * c.n
  nbump : s.seg.nbump = 1
  fit : CountsFit 2 s
  rows : s.seg.rows 3 = c.s.seg.rows 3
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  pendW : WordAt m.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
  fixW : WordAt m.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat
  progW : WordAt m.dmem (c.R + 88#64) 8 c.prog
  cacheW : WordAt m.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat
  fpW : WordAt m.dmem (c.R + 124#64) 4 c.fp
  /-- The read's count, `a1`'s before the step, where the read spilled it for the row. -/
  cntW : WordAt m.dmem (c.R + 160#64) 8
    (ProverAsm.Model.Segments.segCnt c.s (c.fp + opWord c 4 4))

/-- **Before the write**: `Mid`, the mode byte at `144(%rsp)`, `fp` at `64(%rsp)`, RBP the pc's
`pc + 2`, the field's reduction constant at `96(%rsp)` (`27`, `0`; `HintLocals`' `c27`), which
`vpclmulqdq` reads. -/
structure Early [Kraken.Labels] (c : OpCtx) (mode : DerefMode) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c s m where
  modeW : WordAt m.dmem (c.R + 144#64) 1 (modeByte mode)
  fp64W : WordAt m.dmem (c.R + 64#64) 8 c.fp
  rbp : (reg m .rbp).toNat = c.pc + 2
  c27 : WordAt m.dmem (c.R + 96#64) 8 27 ∧ WordAt m.dmem (c.R + 104#64) 8 0

/-- **At `a2`'s entry** (directive 5456, `.LBB520_982`, `GLog.derefA`'s entry), after the read:
`p`'s base coordinate `pAddr` in RBX, its other two at `112(%rsp)` and `24(%rsp)` (the
`WildPointer`'s payload), `o2` in R13D, `o3` (the op's `u32`) at `48(%rsp)`, the segment in RDI. -/
structure A2Pre [Kraken.Labels] (c : OpCtx) (o2 o3 : Nat) (mode : DerefMode) (pAddr : K) (p : E)
    (s : SegMem GPow) (m : MachineData) : Prop extends Early c mode s m where
  rbx : reg m .rbx = pAddr.lane.toBitVec
  c1W : WordAt m.dmem (c.R + 112#64) 8 p.c1.lane.toNat
  c2W : WordAt m.dmem (c.R + 24#64) 8 p.c2.lane.toNat
  r13 : (reg m .r13).toNat % 2 ^ 32 = o2
  o3W : WordAt m.dmem (c.R + 48#64) 8 o3
  o3Lt : o3 < 2 ^ 32
  rdi : reg m .rdi = c.sa

/-- **At `a3`'s entry** (directive 6485, `.LBB520_1050`, `GLog.derefB`'s join): `a2` at
`32(%rsp)` (a `u32`), below `MAX_CELLS`; `o3` (a `u32`, which `a3`'s 64-bit sum `fp + o3`
needs) at `48(%rsp)`. -/
structure A3Pre [Kraken.Labels] (c : OpCtx) (o3 : Nat) (mode : DerefMode) (a2 : Nat)
    (s : SegMem GPow) (m : MachineData) : Prop extends Early c mode s m where
  a2Lt : a2 < maxCells
  a2W : WordAt m.dmem (c.R + 32#64) 4 a2
  o3W : WordAt m.dmem (c.R + 48#64) 8 o3
  o3Lt : o3 < 2 ^ 32

/-- **At the write's entry** (directive 6503, `.LBB520_1053`): `a2` at `32(%rsp)` (a `u32`),
`a3` at `48(%rsp)`, both below `MAX_CELLS`. -/
structure WritePre [Kraken.Labels] (c : OpCtx) (mode : DerefMode) (a2 a3 : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Early c mode s m where
  a2Lt : a2 < maxCells
  a3Lt : a3 < maxCells
  a2W : WordAt m.dmem (c.R + 32#64) 4 a2
  a3W : WordAt m.dmem (c.R + 48#64) 8 a3

/-- **At the bumps' entry** (directive 8317, `.LBB520_1395`, `bump(a2)`'s `ensure`): `a2` at
`32(%rsp)` (a `u32`) and in R12, R14 `a2 + 1`, `a3` at `24(%rsp)` (`bump(a3)`'s page index,
8325) and `48(%rsp)` (its own-range tests, 8382), both below `MAX_CELLS`. The row (8525 to
8536) stores the pc (`12(%rsp)`), `fp` (`124`), the three counts (`160`, `64`, `32`) and the op's
count (`816`): the model records no row, so only the table's shape is kept. -/
structure BumpsPre [Kraken.Labels] (c : OpCtx) (a2 a3 : Nat) (s : SegMem GPow) (m : MachineData) :
    Prop extends Mid c s m where
  a2Lt : a2 < maxCells
  a3Lt : a3 < maxCells
  a2W : WordAt m.dmem (c.R + 32#64) 4 a2
  a3W : WordAt m.dmem (c.R + 24#64) 8 a3
  a3W48 : WordAt m.dmem (c.R + 48#64) 8 a3
  r12 : (reg m .r12).toNat = a2
  r14 : (reg m .r14).toNat = a2 + 1

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
