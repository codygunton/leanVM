module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C8R
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import Bridge.ProverAsm.Statement.Bus.X64
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10Kit
public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverAsm.Contract.Bus.JumpTable

/-!
# C8 on a record: the bus balance, the products and the table sumcheck

The rows of the drafts `C8.01.lean` to `C8.10.lean`, one definition each, with the premises of their statements by key (`run.py premises CONSTANT`). C8.06 and C8.07 are in `W3C8R.lean`.

Each statement but C8.05:root and C8.10:column has the runtime's contracts `BusCalls rt S0 Sw tb cell offS` (`Bundles.lean`), checked at the row's
stop by `W3C8R.busCallsK`: `tb := sc.tbs 0`, `cell := Stop.workerIdCell`, `offS := sc.off`; `S0`, `Sw` the library's and the workers' stacks, free.
Where a statement has `RtPre rt S σ m` of its own (C8.01, C8.04:fold, C8.08), `S` is all of the thread's stack below RSP (`buildStack`) and
`W3C7R.rtPreK` checks its parts but `rt.Inv`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

section Shared

open ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

/-- The `ProverState` at `p` as the memory holds it (`psOf`, its heap headers). -/
def psArgsOf (s : Stop) (p : BitVec 64) : PsArgs :=
  match psOf s p with
  | some v => ⟨fsOf s p, v.proof, v.openings, v.heap⟩
  | none => ⟨fsOf s p, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩

/-! ## `TablePre`'s and `BalancePre`'s regions, on the ghosts that the record holds -/

/-- **A `TableInput` at `p`** as far as its regions go: its buffers as the memory holds them (the coefficients' and
the products' `Vec`s at `0` and `24`, the columns' slice at `72` with its count at `80`, each column a pointer and a
length), and its data with only the lengths read (`tau`, the numbers and the constant chosen `0`). -/
def tableInputOf (s : Stop) (p : BitVec 64) : TableInputBufs × TableInputData :=
  let sl := BitVec.ofNat 64 (wordVal s (p + 72#64) 8)
  let col := fun (j : Nat) ↦ sl + BitVec.ofNat 64 (16 * j)
  let n := wordVal s (p + 80#64) 8
  (⟨vecPtr s p, vecPtr s (p + 24#64), sl, (List.range n).map fun j ↦ BitVec.ofNat 64 (wordVal s (col j) 8)⟩,
    ⟨0, (List.range n).map fun j ↦ List.replicate (wordVal s (col j + 8#64) 8) 0,
      List.replicate (wordVal s (p + 16#64) 8) 0, List.replicate (wordVal s (p + 40#64) 8) (0, 0, 0), 0⟩)

/-- **`table_sumcheck::prove`'s ghost `a`** as far as its regions go: the six `TableInput`s at RSI
(`tableInputOf`), the point's length from RCX (its scalars chosen `0`), the `ProverState` at R8 (`psArgsOf`). -/
def tableGhost (s : Stop) : TableArgs where
  ts := (List.range 6).map fun i ↦ (tableInputOf s (s.reg .rsi + BitVec.ofNat 64 (tableInputBytes * i))).2
  bufs := (List.range 6).map fun i ↦ (tableInputOf s (s.reg .rsi + BitVec.ofNat 64 (tableInputBytes * i))).1
  zeta := List.replicate (s.reg .rcx).toNat 0
  ps := psArgsOf s (s.reg .r8)

/-- `TablePre`'s `rw`: `a.regions m` of the ghost `tableGhost s` (`TableArgs.regions`, with the stop's registers), and
`IN_TASK`'s byte. -/
def tableRw : Areas := fun h s ↦ letI : Host := h
  let a := tableGhost s
  ((s.reg .rdi, 24) :: a.ps.regions (s.reg .r8)) ++ [(s.reg .rsi, 6 * tableInputBytes), (s.reg .rdx, 24 * a.zeta.length)] ++
    ((a.bufs.zip a.ts).flatMap fun bt ↦ bt.1.regions bt.2) ++ [inTaskByte h s]

/-- `TablePre`'s `ro`: the two `tls_index`es, the constants, the vtables and the round constants. -/
def tableRo : Areas := fun h _ ↦ letI : Host := h
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions tableRodata ++
    vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- The number of columns of each of the six `TableInput`s at RSI, as the memory holds it. -/
def tableColCounts (s : Stop) : List (BitVec 64 × Nat) :=
  (List.range 6).map fun i ↦ let a := s.reg .rsi + BitVec.ofNat 64 (tableInputBytes * i + 80); (a, wordVal s a 8)

/-- `TablePre`'s clause on the tables' columns: each table has one, and fewer than `2 ^ 52`. -/
def tableColsPremise : Premise :=
  atHost "entry" "TablePre.forall#3" (fun _ s ↦ (tableColCounts s).all fun c ↦ mappedAtB s c.1 8 && decide (0 < c.2 ∧ c.2 < 2 ^ 52))
    fun _ s ↦ s!"the tables' columns: {(tableColCounts s).map (·.2)}"

/-- **The clauses of `TablePre` that keep the pool, the statics and the read-only data off the call's writes**, at
`table_sumcheck::prove`'s entry, `S = 2048` (as `RtPre`'s check), on the ghost `tableGhost s`; and the columns' count. -/
def tableShared : List Premise :=
  [tableColsPremise, rodataPremise "TablePre.RodataSafe" "entry" (fun h _ ↦ letI : Host := h
      tableRegions tableRodata ++ busShared ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
        vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables))),
    regionsRoPremise "TablePre.RegionsRo" "entry" 2048 tableRw tableRo,
    scratchPremise "TablePre.ScratchPre" "entry" (fun h s ↦ tableRw h s ++ tableRo h s),
    scratchStackPremise "TablePre.forall#4" "entry" 2048,
    sharedPremise "TablePre.SharedApart" "entry" 2048 (fun h s ↦ tableRw h s ++ tableRo h s) tableRo,
    onIndex "TablePre.TlsIndexAt" "entry" inTaskTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf inTaskTlsIndexLabel),
    onIndex "TablePre.TlsIndexAt#2" "entry" workerIdTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf workerIdTlsIndexLabel),
    atHost "entry" "TablePre.WordAt" (fun h s ↦ wordAtB s (inTaskByte h s).1 1 0) fun h s ↦ s!"IN_TASK at {(inTaskByte h s).1}"]

/-- `BalancePre`'s `rw`: the stack arguments, the result, the `ProverState` at the eighth stack word with its blocks
(`a.ps.regions`, read by `psOf`), and `IN_TASK`'s byte. -/
def balanceRw : Areas := fun h s ↦ letI : Host := h
  let ps := BitVec.ofNat 64 (wordVal s (s.reg .rsp + 64#64) 8)
  (s.reg .rsp + 8#64, 64) :: (s.reg .rdi, 120) :: (psArgsOf s ps).regions ps ++ [inTaskByte h s]

/-- `BalancePre`'s `ro`: the two `tls_index`es, the constants, the round constants and the two jump tables. -/
def balanceRo : Areas := fun h _ ↦ letI : Host := h
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize),
      ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms,
      ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.accumulateFormJT
        ProverAsm.Contract.Bus.accumulateFormArms]

/-- A jump table of the arms `arms` at `jt` (`JumpTab`, `jumpTabB`). -/
def jumpPremise (key id : String) (jt : Label) (arms : List Label) : Premise :=
  atHost id key (fun h s ↦ letI : Host := h; jumpTabB s jt arms.length fun i ↦ arms.getD i "")
    fun h _ ↦ letI : Host := h; s!"{jt} at {addrOf jt}"

/-- **The clauses of `BalancePre` that keep the pool, the statics and the read-only data off the call's writes**, at
`prove_balance`'s entry, `S = 2048`, the `ProverState` read at the eighth stack word. -/
def balanceShared : List Premise :=
  [regionsRoPremise "BalancePre.RegionsRo" "entry" 2048 balanceRw balanceRo,
    rodataPremise "BalancePre.RodataSafe#2" "entry" balanceRo,
    scratchPremise "BalancePre.ScratchPre#2" "entry" (fun h s ↦ balanceRw h s ++ balanceRo h s),
    scratchStackPremise "BalancePre.forall#3" "entry" 2048,
    sharedPremise "BalancePre.SharedApart" "entry" 2048 (fun h s ↦ balanceRw h s ++ balanceRo h s) balanceRo,
    onIndex "BalancePre.TlsIndexAt" "entry" inTaskTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf inTaskTlsIndexLabel),
    onIndex "BalancePre.TlsIndexAt#2" "entry" workerIdTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf workerIdTlsIndexLabel),
    atHost "entry" "BalancePre.WordAt" (fun h s ↦ wordAtB s (inTaskByte h s).1 1 0) fun h s ↦ s!"IN_TASK at {(inTaskByte h s).1}",
    jumpPremise "BalancePre.JumpTab" "entry" ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms,
    jumpPremise "BalancePre.JumpTab#2" "entry" ProverAsm.Contract.Bus.accumulateFormJT
      ProverAsm.Contract.Bus.accumulateFormArms]

end Shared

/-!
# C8.01

`DeploymentDraft.C8_01.BusCallInputs`. From directive 3748 of `prove_execution` to its call of `prove_balance`: `BalancePre` and `BalanceEntry` at the call are the conclusion. The premises are on the state at 3748.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `L : Layout`: a ghost: read from the record where a premise names its words, else chosen.
- `t : PsArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `rows : Vector ℕ 6`: a ghost: read from the record where a premise names its words, else chosen.
- `cols : List (List K)`: a ghost: read from the record where a premise names its words, else chosen.
- `colBufs : List (BitVec 64)`: a ghost: read from the record where a premise names its words, else chosen.
- `bc : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `stack : List K`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! proveBalanceLabel ∧ (fun m m' => ∃ σ' lines b, b.L = L ∧ b.ps = t ∧ b.cols = cols ∧ b.colBufs = colBufs ∧ stackArg m' 4 = bc.toNat ∧ stackArg m' 8 = (ps m).toNat ∧ BalanceP …
-/

def w3C801 : Row := Row.gid {
  id := "C8.01"
  thm := "DeploymentDraft.C8_01.BusCallInputs"
  draft := true
  work := ["C8.01"]
  stops := [atD "site" proveCode 3748]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "site"] ++ W3C8R.busCallsK "site" ++ W3C7R.rtPreK "site" ++ [
    keyed (dfAt "site" "") "df"] ++
    W3C7R.imageReadK "ImageRead" "site" ProverAsm.Contract.Prove.EntryImage.layoutImage buildStack (fun s ↦ [(s.reg .rsp, 2888)]) "areas := the frame (rspOf m, 2888)" ++
    W3C7R.imageReadK "ImageRead#2" "site" formatObjs buildStack (fun s ↦ [(s.reg .rsp, 2888)]) "formatImage = formatObjs; areas := the frame (rspOf m, 2888)" ++ [
    .notChecked "buildLayout" "needs the ghosts' values (read by their At-checks): buildLayout bytecode logMemory rows.toList = some L",
    .notChecked "KsAt.NoWrap" "needs ksAtB: NoWrap (stack m) (8 * stack.length)",
    .notChecked "KsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (stack m) (flatMap toBytes stack)",
    .notChecked "LayoutAt.LBlocksVecAt" "needs layoutAtB: LBlocksVecAt m.dmem (frameAt m 1896) (layoutOf logBytecode logMemory rows).push",
    .notChecked "LayoutAt.LBlocksVecAt#2" "needs layoutAtB: LBlocksVecAt m.dmem (off (frameAt m 1896) 24) (layoutOf logBytecode logMemory rows).pull",
    .notChecked "LayoutAt.LBlocksVecAt#3" "needs layoutAtB: LBlocksVecAt m.dmem (off (frameAt m 1896) 48) (layoutOf logBytecode logMemory rows).count",
    .notChecked "LayoutAt.exists" "needs layoutAtB: ∃ p, VecAt m.dmem (off (frameAt m 1896) 72) p (layoutOf logBytecode logMemory rows).placements.length ∧ ∀ (…",
    .notChecked "LayoutAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (frameAt m 1896) 96) (layoutOf logBytecode logMemory rows).shape.mu",
    .notChecked "LayoutAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (frameAt m 1896) 104) (layoutOf logBytecode logMemory rows).shape.nLanes",
    .notChecked "LayoutAt.Words6At" "needs layoutAtB: Words6At m.dmem (off (frameAt m 1896) 112) (layoutOf logBytecode logMemory rows).taus",
    .notChecked "LayoutAt.Words6At#2" "needs layoutAtB: Words6At m.dmem (off (frameAt m 1896) 160) (layoutOf logBytecode logMemory rows).rows",
    .notChecked "stackLen" "needs a check of this clause: stackLen m = stack.length",
    keyed (frameRangeAt "site" "" 2192 224) "Mapped",
    .notChecked "PsPre.ProverStateAt" "needs proverStateAtB: ProverStateAt σ m.dmem (ps m) t.sponge t.proof t.openings t.heap",
    .notChecked "PsPre.ground" "needs the ghosts' values (read by their At-checks): t.sponge.ground = none",
    .notChecked "PsPre.RcAt" "needs rcAtB: RcAt m.dmem",
    .notChecked "KsAt#2.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap bc (8 * length)",
    .notChecked "KsAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem bc (flatMap toBytes bytecode)",
    .notChecked "length" "needs the ghosts' values (read by their At-checks): colBufs.length = cols.length",
    .notChecked "forall" "needs ksAtB: ∀ c < cols.length, KsAt m.dmem (colBufs.getD c 0) (cols.getD c [])",
    poolReadyPremise "PoolReady" "site"] }

/-!
# C8.02

`DeploymentDraft.C8_02.LeavesAtProductsCall`. `prove_balance`'s entry (`BalancePre`, `BalanceEntry`) to its call of `prove_products_with`.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `Sb : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `Sg : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : BalanceArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! proveProductsLabel ∧ (fun m m' => ∃ w β sp σ' lines g, transcriptRun ((sampleN 16).bind fun w => bind fun β => ret (w, β)) a.ps.sponge = some ((w, β), sp, []) ∧ have leaves := specL
-/

def w3C802 : Row := Row.gid {
  id := "C8.02"
  thm := "DeploymentDraft.C8_02.LeavesAtProductsCall"
  draft := true
  work := ["C8.02"]
  stops := [entryStop leafCode]
  premises := [
    placedPremise "Placed" leafCode,
    codeAt (symOf leafCode) "entry"] ++ W3C8R.busCallsK "entry" ++ [
    keyed (dfAt "entry" "") "BalancePre.df",
    keyed (rspModAt "entry" "" 16 8) "BalancePre.eq_hMod",
    rtPreWholePremise "BalancePre.RtPre" "entry" 2048,
    poolReadyPremise "BalancePre.PoolReady" "entry",
    keyed (mappedAt "entry" "" "rdi" 120) "BalancePre.Mapped",
    keyed (frameRangeAt "entry" "" 8 64) "BalancePre.Mapped#2",
    .notChecked "BalancePre.InputsAt" "needs balanceInputsAtB: a.InputsAt m m.dmem",
    .notChecked "BalancePre.forall" "needs balanceInputsAtB: ∀ (d : DataMem), (∀ (p : BitVec 64), a.inputs p → get? d p = get? m.dmem p) → a.InputsAt m d",
    .notChecked "BalancePre.length" "needs the ghosts' values (read by their At-checks): a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits",
    .notChecked "BalancePre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ i < 3 * 2 ^ a.L.logBytecode, a.L.bytecode.getD i 0 = 0",
    .notChecked "BalancePre.le" "needs the ghosts' values (read by their At-checks): 5 ≤ a.cols.length",
    .notChecked "BalancePre.PsPre" "needs proverStateAtB: PsPre σ (ofNat 64 (stackArg m 8)) a.ps m.dmem",
    .notChecked "BalancePre.RodataPre" "needs rodataPreB: RodataPre Sb balanceRodata ((reg m rdi, 120) :: a.ps.regions (ofNat 64 (stackArg m 8))) m",
    .notChecked "BalancePre.VtablesAt" "needs vtablesAtB: VtablesAt m.dmem (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)",
    .notChecked "BalancePre.Regions" "needs regionsB: Regions σ m Sb ((reg m rdi, 120) :: a.ps.regions (ofNat 64 (stackArg m 8)))",
    .notChecked "BalancePre.ScratchPre" "needs scratchPreB: ScratchPre T sc ((reg m rdi, 120) :: a.ps.regions (ofNat 64 (stackArg m 8)))",
    .notChecked "BalancePre.PanicFree" "needs panicFreeB: PanicFree Sb ((reg m rdi, 120) :: a.ps.regions (ofNat 64 (stackArg m 8)) ++ tableRegions balanceRodata ++ […",
    .notChecked "BalancePre.RodataSafe" "needs rodataSafeB: RodataSafe σ pool wp T m.dmem (tableRegions balanceRodata ++ busShared)",
    .notChecked "BalancePre.forall#4" "needs a check of this clause: ∀ (p : BitVec 64), a.inputs p → ¬InRegions ((reg m rdi, 120) :: a.ps.regions (ofNat 64 (stackArg m 8))) p ∧…",
    keyed (dfAt "entry" "") "BalanceEntry.df",
    keyed (rspModAt "entry" "" 16 8) "BalanceEntry.align",
    rtPreWholePremise "BalanceEntry.rt" "entry" 2048,
    keyed (mappedAt "entry" "" "rdi" 120) "BalanceEntry.result",
    keyed (rspTopAt "entry" 72) "BalanceEntry.top",
    keyed (frameRangeAt "entry" "" 8 64) "BalanceEntry.args",
    .notChecked "BalanceEntry.ps" "needs proverStateAtB: PsPre σ (ofNat 64 (stackArg m 8)) a.ps m.dmem",
    .notChecked "BalanceEntry.regions" "needs regionsB: Regions σ m Sb (preRs m a ++ [(rcAddr, rcSize)])"] ++ balanceShared }

/-!
# C8.04

`DeploymentDraft.C8_04.LeaveGroupsOwned`. `QuaternaryLayerState::leave_groups`: its entry state (`LeaveGroupsPre` and the allocations' facts).

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `st : Layer`: a ghost: read from the record where a premise names its words, else chosen.
- `vp : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `vc : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `gp : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `gc : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sc : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sn : ℕ`: a ghost: read from the record where a premise names its words, else chosen.

What the theorem claims besides (not premises; the states are not checked):

- the contract alone
-/

def w3C804 : Row := Row.gid {
  id := "C8.04"
  thm := "DeploymentDraft.C8_04.LeaveGroupsOwned"
  draft := true
  work := ["C8.04"]
  stops := [entryStop leaveGroupsCode]
  premises := [
    placedPremise "Placed" leaveGroupsCode,
    codeAt (symOf leaveGroupsCode) "entry"] ++ W3C8R.busCallsK "entry" ++ [
    rtPreWholePremise "pre.LeaveGroupsPre.RtPre" "entry" 2048,
    .notChecked "pre.LeaveGroupsPre.LayerAt" "needs layerAtB: LayerAt m.dmem (reg m rdi) vp vc st",
    .notChecked "pre.LeaveGroupsPre.Or" "needs the ghosts' values (read by their At-checks): vc = 0 ∨ (vp, 24 * vc) ∈ σ.live",
    .notChecked "pre.LeaveGroupsPre.Regions" "needs regionsB: Regions σ m S [(reg m rdi, 104)]",
    .notChecked "pre.le" "needs a check of this clause: st.groups.size ≤ gc",
    .notChecked "pre.le#2" "needs the ghosts' values (read by their At-checks): sn ≤ sc",
    .notChecked "pre.VecAt" "needs vecAtB: VecAt m.dmem (off (reg m rdi) 24) gp st.groups.size",
    .notChecked "pre.UsizeAt.lt" "needs the ghosts' values (read by their At-checks): gc < 2 ^ 64",
    .notChecked "pre.UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off (reg m rdi) 24) (wordBytes gc.toUInt64)",
    .notChecked "pre.VecAt#2" "needs vecAtB: VecAt m.dmem (off (reg m rdi) 48) sp sn",
    .notChecked "pre.UsizeAt#2.lt" "needs the ghosts' values (read by their At-checks): sc < 2 ^ 64",
    .notChecked "pre.UsizeAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem (off (reg m rdi) 48) (wordBytes sc.toUInt64)",
    .notChecked "pre.exists" "needs liveBlocksB: ∃ op oc, VecAt m.dmem (off (reg m rdi) 72) op st.ones.length ∧ UsizeAt m.dmem (off (reg m rdi) 72) oc ∧ st.…",
    .notChecked "pre.forall" "needs the ghosts' values (read by their At-checks): ∀ b ∈ filter (fun r => r.2 != 0) [(vp, 24 * vc), (gp, 1536 * gc), (sp, 1536 * sc)], b ∈ σ.live",
    .notChecked "pre.Regions.forall" "needs a check of this clause: ∀ r ∈ (reg m rdi, 104) :: filter (fun r => r.2 != 0) [(vp, 24 * vc), (gp, 1536 * gc), (sp, 1536 * sc)], Off…",
    .notChecked "pre.Regions.Pairwise" "needs regionsB: Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ((reg m rdi, 104) :: filter (fun r => r.2 != 0) [(vp, 24 * v…",
    .notChecked "pre.Pairwise" "needs a check of this clause: Pairwise (fun r r' => r.1 ≤ r'.1) st.ones",
    .notChecked "pre.forall#2" "needs a check of this clause: ∀ (i : ℕ) (hi : i < st.groups.size), covered st.ones (16 * i) (16 * i + 16) = false → st.groups[i] ≠ none",
    keyed (dfAt "entry" "") "pre.df",
    .notChecked "pre.EsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap (addrOf oneLabel) (24 * [1].length)",
    .notChecked "pre.EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (addrOf oneLabel) (flatMap toBytes [1])",
    .notChecked "pre.OffStack.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap (addrOf oneLabel) 24",
    .notChecked "pre.OffStack.Apart" "needs regionsB: Apart (addrOf oneLabel) 24 (rspOf m - ofNat 64 S) (S + 8)"] }

/-!
# C8.04:fold

`DeploymentDraft.C8_04.VerticalFoldInstall`. The vertical fold's teardown, from directive 8350 of `prove_products_with` to 8474. The premises are on the state at 8350.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `trees : Fin 3 → Layer`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `eq : SplitEq`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `vp : Fin 3 → BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `gp : Fin 3 → BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Fin 3 → BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `vc : Fin 3 → ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `gc : Fin 3 → ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `sc : Fin 3 → ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = addrOf (k + 8474) ∧ (fun m m' => rspOf m' = rspOf m ∧ ∃ σ', RtAt rt σ' m'.dmem ∧ ∀ (t : Fin 3), LayerAt m'.dmem ((fun m t => frameAt m (1808 + 104 * ↑t)) m t) 8 0 ((foldAndMessage kernels 
-/

def w3C804Fold : Row := Row.gid {
  id := "C8.04:fold"
  thm := "DeploymentDraft.C8_04.VerticalFoldInstall"
  draft := true
  work := ["C8.04"]
  stops := [atD "fold" productsCode 8350]
  premises := [
    placedPremise "Placed" productsCode,
    codeAt (symOf productsCode) "fold"] ++ W3C8R.busCallsK "fold" ++ W3C7R.rtPreK "fold" ++ [
    keyed (dfAt "fold" "") "df",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): verticalRows ≤ (trees 0).logicalRows",
    .notChecked "forall" "needs vecAtB: ∀ (t : Fin 3), LayerAt m.dmem ((fun m t => frameAt m (1808 + 104 * ↑t)) m t) (vp t) (vc t) (trees t) ∧ VecA…"] }

/-!
# C8.05:root

`DeploymentDraft.C8_05.BalancedFingerprintsHaveSharedRoot`. A statement of the model alone (no state of a run in it): no stops.

The variables, and how each is read from the record:

- `D : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `push : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `pull : Array E`: a ghost: read from the record where a premise names its words, else chosen.

What the theorem claims besides (not premises; the states are not checked):

- ((treeLayers D push).getD D #[]).getD 0 0 = ((treeLayers D pull).getD D #[]).getD 0 0
-/

def w3C805Root : Row := Row.gid {
  id := "C8.05:root"
  thm := "DeploymentDraft.C8_05.BalancedFingerprintsHaveSharedRoot"
  draft := true
  work := ["C8.05"]
  stops := []
  premises := [
    .notChecked "lt" "needs the ghosts' values (read by their At-checks): 0 < D",
    .notChecked "size" "needs the ghosts' values (read by their At-checks): push.size = 2 ^ D",
    .notChecked "size#2" "needs the ghosts' values (read by their At-checks): pull.size = 2 ^ D",
    .notChecked "Perm" "needs the ghosts' values (read by their At-checks): push.toList.Perm pull.toList"] }

/-! ## C8.05's `SharedApart`, on the ghost `a` that the record holds -/

section ProductsShared

open ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

/-- The `Leaves`' buffers at `p` as the memory holds them (`LeavesAt`): each `Vec`'s pointer (its word `1`) and
capacity (its word `0`). -/
def leavesBufsOf (s : Stop) (p : BitVec 64) : LeavesBufs :=
  let v := fun (o : Nat) ↦ (vecPtr s (p + BitVec.ofNat 64 o), wordVal s (p + BitVec.ofNat 64 o) 8)
  ⟨v 0, v 24, v 48, v 72⟩

/-- **`prove_products_with`'s ghost `a`** as far as its regions go: the three `Leaves`' buffers at RSI
(`leavesBufsOf`) and the `ProverState` at RDX (`psArgsOf`). The trees and their depth are no region:
chosen empty. -/
def productsGhost (s : Stop) : ProductsArgs where
  D := 0
  P := fun _ ↦ #[]
  leaves := fun _ ↦ ⟨[], [], [], []⟩
  bufs := fun t ↦ leavesBufsOf s (s.reg .rsi + BitVec.ofNat 64 (leavesBytes * t.val))
  ps := psArgsOf s (s.reg .rdx)

/-- `ProductsPre`'s regions of `SharedApart`, `rs ++ tableRegions productsRodata`, for the ghost `productsGhost s`. -/
def productsAreas : Areas := fun h s ↦ letI : Host := h
  let a := productsGhost s
  ([(s.reg .rdi, productsBytes), (s.reg .rsi, 3 * leavesBytes)] ++ a.ps.regions (s.reg .rdx) ++ a.taken) ++
    [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata

/-- `ProductsPre`'s `ro`: what no code writes. -/
def productsRo : Areas := fun h _ ↦ letI : Host := h
  tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
    tableRegions productsRodata

/-- What only the jobs of `prove_products_with` read: the `tls_index` of `WORKER_ID` and the vtables (`ProductsPre`'s `jobs`). -/
def productsJobs : Areas := fun h _ ↦ letI : Host := h
  tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))

/-- What the call writes, which the jobs' read-only data is apart from: its regions and the thread's `IN_TASK`. -/
def productsWritten : Areas := fun h s ↦ letI : Host := h
  let a := productsGhost s
  ([(s.reg .rdi, productsBytes), (s.reg .rsi, 3 * leavesBytes)] ++ a.ps.regions (s.reg .rdx) ++ a.taken) ++ [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- **The check of `ProductsPre`'s `SharedApart`** at the stop, `S = 2048` (as `RtPre`'s check), the ghost
`productsGhost s`: its regions and `ro` as `ProductsPre` states them. -/
theorem productsShared_of [h : Host] {R : Rec} {s : Stop} (hf : fits s.dataRegions = true)
    (hc : sharedApartB R s 2048 (productsAreas h s) (productsRo h s) = true) :
    SharedApart (s.σP R) 2048 s.pool s.workers s.threadCount s.workerIdCell s.scratches
      ((productsGhost s).regions s.data ++ [(s.scratches.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
        tableRegions productsRodata) s.data
      (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
        tableRegions productsRodata) :=
  sharedApart_of hf hc

/-- **`SharedApart` with `ro` empty** at products' entry: with two threads or more and one `tls_index` for
the module (as the linker makes it), it is false, and this test row (`run.py --rows test:C8.05-oldRo check`) shows
`FAILS` on such a record. -/
def w3C805OldRo : Row := Row.gid {
  id := "test:C8.05-oldRo"
  thm := "DeploymentDraft.C8_05.PositiveDepthProducts"
  draft := true
  stops := [entryStop productsCode]
  premises := [sharedPremise "SharedApart, ro = []" "entry" 2048 productsAreas fun _ _ ↦ []] }

end ProductsShared

/-!
# C8.05

`DeploymentDraft.C8_05.PositiveDepthProducts`. `prove_products_with` at positive depth: `ProductsPre` at its entry.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : ProductsArgs`: a ghost: read from the record where a premise names its words, else chosen.

What the theorem claims besides (not premises; the states are not checked):

- the contract alone
-/

def w3C805 : Row := Row.gid {
  id := "C8.05"
  thm := "DeploymentDraft.C8_05.PositiveDepthProducts"
  draft := true
  work := ["C8.05"]
  stops := [entryStop productsCode]
  premises := [
    placedPremise "Placed" productsCode,
    codeAt (symOf productsCode) "entry"] ++ W3C8R.busCallsK "entry" ++ [
    .notChecked "lt" "needs the ghosts' values (read by their At-checks): 0 < a.D",
    .notChecked "Perm" "needs the ghosts' values (read by their At-checks): (a.P 0).toList.Perm (a.P 1).toList",
    keyed (dfAt "entry" "") "pre.ProductsPre.df",
    keyed (rspModAt "entry" "" 16 8) "pre.ProductsPre.eq_hMod",
    rtPreWholePremise "pre.ProductsPre.RtPre" "entry" 2048,
    poolReadyPremise "pre.ProductsPre.PoolReady" "entry",
    .notChecked "pre.ProductsPre.Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (reg m rdi) productsBytes",
    .notChecked "pre.ProductsPre.forall" "needs leavesAtB: ∀ (t : Fin 3), LeavesAt m.dmem (off (reg m rsi) (leavesBytes * ↑t)) (a.bufs t) (a.leaves t) ∧ LeavesOf (a.P…",
    .notChecked "pre.ProductsPre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ b ∈ a.taken, b ∈ σ.live",
    .notChecked "pre.ProductsPre.D" "needs the ghosts' values (read by their At-checks): a.D = log2Ceil (a.leaves 0).values.length",
    .notChecked "pre.ProductsPre.PsPre" "needs proverStateAtB: PsPre σ (reg m rdx) a.ps m.dmem",
    .notChecked "pre.ProductsPre.RodataPre" "needs rodataPreB: RodataPre S productsRodata (a.regions m) m",
    .notChecked "pre.ProductsPre.VtablesAt" "needs vtablesAtB: VtablesAt m.dmem (gkrVtables ++ fillEqVtables)",
    .notChecked "pre.ProductsPre.PanicFree" "needs panicFreeB: PanicFree S (a.regions m ++ sc.regions T) m",
    .notChecked "pre.ProductsPre.RodataSafe" "needs rodataSafeB: RodataSafe σ pool wp T m.dmem (tableRegions productsRodata ++ busShared ++ tlsIndexRegions [addrOf inTaskTl…",
    .notChecked "pre.ProductsPre.Regions" "needs regionsB: Regions σ m S (a.regions m ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskT…",
    .notChecked "pre.ProductsPre.ScratchPre" "needs scratchPreB: ScratchPre T sc (a.regions m ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTas…",
    .notChecked "pre.ProductsPre.forall#3" "needs a check of this clause: ∀ r ∈ sc.regions T, OffStack m S r.1 r.2",
    sharedPremise "pre.ProductsPre.SharedApart" "entry" 2048 productsAreas productsRo,
    .notChecked "pre.ProductsPre.Mapped#2" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16",
    .notChecked "pre.ProductsPre.WordAt" "needs wordAtB (exists: with the ghost word): WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0",
    .notChecked "pre.ProductsPre.WordAt#2" "needs wordAtB (exists: with the ghost word): WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0",
    atHost "entry" "pre.ProductsPre.TlsIndexAt" (fun h s ↦ letI : Host := h; tlsIndexAtB s (addrOf workerIdTlsIndexLabel)) fun _ _ ↦ "WORKER_ID's tls_index",
    rodataPremise "pre.ProductsPre.RodataSafe#2" "entry" productsJobs,
    regionsRoPremise "pre.ProductsPre.RegionsRo" "entry" 2048 productsWritten productsJobs,
    scratchPremise "pre.ProductsPre.ScratchPre#2" "entry" productsJobs,
    onPool "pre.ProductsPre.forall#4" "entry" true (fun h R s ↦ letI : Host := h; regionsApartB (productsJobs h s) (workerRanges R s)) fun h R s ↦ letI : Host := h
      eachArea (fun r ↦ regionsApartB [r] (workerRanges R s)) (productsJobs h s)] }

/-!
# C8.08

`DeploymentDraft.C8_08.TableInputCall`. From the return of the call of `prove_balance` in `prove_execution` (directive 4854 in the pinned code) to its call of `table_sumcheck::prove`.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : BalanceArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `taus : Vector ℕ 6`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `b : BusProof`: a ghost: read from the record where a premise names its words, else chosen.
- `p : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `t : PsArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! tableProveLabel ∧ (fun m m' => have draw := sampled t.sponge; ∃ σ' lines arg, map (fun i => (i.tau, i.cols, i.form.coeffs, i.form.prods, i.form.constant)) (map toInput arg.ts) = map
-/

def w3C808 : Row := Row.gid {
  id := "C8.08"
  thm := "DeploymentDraft.C8_08.TableInputCall"
  draft := true
  work := ["C8.08"]
  stops := [atD "site" proveCode (callIdx proveCode balanceSym 0 + 1)]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "site"] ++ W3C8R.busCallsK "site" ++ W3C7R.rtPreK "site" ++ [
    keyed (dfAt "site" "") "df",
    .notChecked "BusProofAt.exists" "needs vecAtB: ∃ p_1, VecAt m.dmem p p_1 b.claims.length ∧ ∀ (i : ℕ) (h : i < b.claims.length), ColumnClaimAt m.dmem (off …",
    .notChecked "BusProofAt.exists#2" "needs esAtB: ∃ p_1, VecEAt m.dmem (off p 24) p_1 b.point",
    .notChecked "BusProofAt.length" "needs the ghosts' values (read by their At-checks): b.forms.length = 3",
    .notChecked "BusProofAt.forall" "needs vecAtB: ∀ s < 3, ∃ p_1, VecAt m.dmem (off p (48 + 24 * s)) p_1 (b.forms.getD s #[]).size ∧ ∀ (t : ℕ) (h : t < (b.fo…",
    .notChecked "PsPre.ProverStateAt" "needs proverStateAtB: ProverStateAt σ m.dmem (ps m) t.sponge t.proof t.openings t.heap",
    .notChecked "PsPre.ground" "needs the ghosts' values (read by their At-checks): t.sponge.ground = none",
    .notChecked "PsPre.RcAt" "needs rcAtB: RcAt m.dmem",
    poolReadyPremise "PoolReady" "site",
    .notChecked "forall" "needs ksAtB: ∀ c < a.cols.length, KsAt m.dmem (a.colBufs.getD c 0) (a.cols.getD c [])",
    .notChecked "forall#2" "needs wordAtB (exists: with the ghost word): ∀ (j : Fin 6), WordAt m.dmem (frameAt m (2008 + 8 * ↑j)) 8 (taus.get j)"] }

/-!
# C8.09

`DeploymentDraft.C8_09.RoundsToClaims`. `table_sumcheck::prove`'s entry (`TablePre`) to its claims' phase (directive 5066).

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : TableArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = addrOf (k + 5066) ∧ (fun m m' => ∃ d sp bytes σ' lines sch, transcriptRun (roundScript a) a.ps.sponge = some (d, sp, bytes) ∧ transcriptRun (tableRounds a.zeta (map (fun x => x.tau) a.ts) 
-/

def w3C809 : Row := Row.gid {
  id := "C8.09"
  thm := "DeploymentDraft.C8_09.RoundsToClaims"
  draft := true
  work := ["C8.09"]
  stops := [entryStop tableCode]
  premises := [
    placedPremise "Placed" tableCode,
    codeAt (symOf tableCode) "entry"] ++ W3C8R.busCallsK "entry" ++ [
    keyed (dfAt "entry" "") "TablePre.df",
    keyed (rspModAt "entry" "" 16 8) "TablePre.eq_hMod",
    rtPreWholePremise "TablePre.RtPre" "entry" 2048,
    poolReadyPremise "TablePre.PoolReady" "entry",
    keyed (mappedAt "entry" "" "rdi" 24) "TablePre.Mapped",
    .notChecked "TablePre.length" "needs the ghosts' values (read by their At-checks): a.ts.length = 6",
    .notChecked "TablePre.length#2" "needs the ghosts' values (read by their At-checks): a.bufs.length = 6",
    .notChecked "TablePre.forall" "needs tableInputAtB: ∀ i < 6, TableInputAt m.dmem (off (reg m rsi) (tableInputBytes * i)) (a.bufs.getD i default) (a.ts.getD i d…",
    .notChecked "TablePre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ t ∈ a.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.p…",
    .notChecked "TablePre.toNat" "the ghost a.zeta.length is read from register rcx: it has no value to compare with",
    .notChecked "TablePre.EsAt" "needs esAtB: EsAt m.dmem (reg m rdx) a.zeta",
    .notChecked "TablePre.le" "needs the ghosts' values (read by their At-checks): a.n ≤ a.zeta.length",
    .notChecked "TablePre.PsPre" "needs proverStateAtB: PsPre σ (reg m r8) a.ps m.dmem",
    .notChecked "TablePre.RodataPre" "needs rodataPreB: RodataPre S tableRodata (a.regions m) m",
    .notChecked "TablePre.VtablesAt" "needs vtablesAtB: VtablesAt m.dmem (tableVtables ++ fillEqVtables)",
    .notChecked "TablePre.PanicFree" "needs panicFreeB: PanicFree S (a.regions m ++ sc.regions T) m"] ++ tableShared }

/-!
# C8.10:column

`DeploymentDraft.C8_10.OriginalColumnMleCall`. The evaluator's operands at directive 5287 of `table_sumcheck::prove` (the first arrival: table 0, column 0 is the model's choice).

The variables, and how each is read from the record:

- `a : TableArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `chi : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `t : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `c : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! mleEvalLabel ∧ (fun x e => ClaimMleArguments a chi t c e ∧ retOf e = addrOf (k + 5288)) m st.data ∨ AtStop st) { data := m, pc := addrOf (k + 5287) }
-/

def w3C810Column : Row := Row.gid {
  id := "C8.10:column"
  thm := "DeploymentDraft.C8_10.OriginalColumnMleCall"
  draft := true
  work := ["C8.10"]
  stops := [atD "call" tableCode 5287]
  premises := [
    placedPremise "Placed" tableCode,
    codeAt (symOf tableCode) "call",
    .notChecked "ClaimMleArguments.lt" "needs the ghosts' values (read by their At-checks): t < 6",
    .notChecked "ClaimMleArguments.lt#2" "needs the ghosts' values (read by their At-checks): c < (a.ts.getD t default).cols.length",
    .notChecked "ClaimMleArguments.reg" "needs a check of this clause: reg m rsi = (a.bufs.getD t default).cols.getD c 0",
    .notChecked "ClaimMleArguments.KsAt" "needs ksAtB: KsAt m.dmem (reg m rsi) ((a.ts.getD t default).cols.getD c [])",
    .notChecked "ClaimMleArguments.toNat" "needs a check of this clause: (reg m rdx).toNat = ((a.ts.getD t default).cols.getD c []).length",
    .notChecked "ClaimMleArguments.EsAt" "needs esAtB: EsAt m.dmem (reg m rcx) (take (a.ts.getD t default).tau chi)",
    .notChecked "ClaimMleArguments.toNat#2" "needs a check of this clause: (reg m r8).toNat = (take (a.ts.getD t default).tau chi).length"] }

/-!
# C8.10

`DeploymentDraft.C8_10.TableReturnAtCaller`. `table_sumcheck::prove`'s entry `m` (after the call at directive 5289 of `prove_execution` in the pinned code, the state `caller`) to the caller's next directive.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : TableArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `caller : MachineData`: a ghost: read from the record where a premise names its words, else chosen.
- `stack : List K`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `kt : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = addrOf (k + 5293) ∧ (fun m m' => rspOf m' = rspOf caller ∧ TablePost rt S σ T pool wp sc a m m' ∧ KsAt m'.dmem (stack caller) stack ∧ (∀ (p : BitVec 64), InRange (frameAt cal …
-/

def w3C810 : Row := Row.gid {
  id := "C8.10"
  thm := "DeploymentDraft.C8_10.TableReturnAtCaller"
  draft := true
  work := ["C8.10"]
  stops := [atD "caller" proveCode (callIdx proveCode tableProveSym 0),
    { id := "entry", sym := some (symOf tableCode), directive := some 0, after := some "caller", sameThread := true }]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "caller",
    placedPremise "Placed#2" tableCode,
    codeAt (symOf tableCode) "entry"] ++ W3C8R.busCallsK "entry" ++ [
    keyed (dfAt "entry" "") "TablePre.df",
    keyed (rspModAt "entry" "" 16 8) "TablePre.eq_hMod",
    rtPreWholePremise "TablePre.RtPre" "entry" 2048,
    poolReadyPremise "TablePre.PoolReady" "entry",
    keyed (mappedAt "entry" "" "rdi" 24) "TablePre.Mapped",
    .notChecked "TablePre.length" "needs the ghosts' values (read by their At-checks): a.ts.length = 6",
    .notChecked "TablePre.length#2" "needs the ghosts' values (read by their At-checks): a.bufs.length = 6",
    .notChecked "TablePre.forall" "needs tableInputAtB: ∀ i < 6, TableInputAt m.dmem (off (reg m rsi) (tableInputBytes * i)) (a.bufs.getD i default) (a.ts.getD i d…",
    .notChecked "TablePre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ t ∈ a.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.p…",
    .notChecked "TablePre.toNat" "the ghost a.zeta.length is read from register rcx: it has no value to compare with",
    .notChecked "TablePre.EsAt" "needs esAtB: EsAt m.dmem (reg m rdx) a.zeta",
    .notChecked "TablePre.le" "needs the ghosts' values (read by their At-checks): a.n ≤ a.zeta.length",
    .notChecked "TablePre.PsPre" "needs proverStateAtB: PsPre σ (reg m r8) a.ps m.dmem",
    .notChecked "TablePre.RodataPre" "needs rodataPreB: RodataPre S tableRodata (a.regions m) m",
    .notChecked "TablePre.VtablesAt" "needs vtablesAtB: VtablesAt m.dmem (tableVtables ++ fillEqVtables)",
    .notChecked "TablePre.PanicFree" "needs panicFreeB: PanicFree S (a.regions m ++ sc.regions T) m"] ++ tableShared ++ [
    atHost "entry" "retOf" (fun h s ↦ letI : Host := h
      match @placeOf h proveCode with
      | some k => wordAtB s (s.reg .rsp) 8 (Host.addrOf (k + callIdx proveCode tableProveSym 0 + 1)).toBitVec.toNat
      | none => false) (fun _ s ↦ s!"rsp = {regNat s "rsp"}"),
    { name := "eq_hAdd", stops := ["caller", "entry"], check := fun c ↦ c.at "caller" fun s ↦ c.at "entry" fun e ↦
      (verdictOf (decide (e.reg .rsp + 8#64 = s.reg .rsp)) s!"entry rsp {regNat e "rsp"}, caller rsp {regNat s "rsp"}", "") },
    .notChecked "Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (frameAt caller 2192) 224",
    .notChecked "KsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap (stack caller) (8 * stack.length)",
    .notChecked "KsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (stack caller) (flatMap toBytes stack)"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
