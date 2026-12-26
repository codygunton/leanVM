module

public import ProverX64V3Clmul.Runtime.DispKit.InitInv
import Elf.X64.Sym.Cfg.RtPost

/-!
# Inline pool dispatches: the dispatch whose test of `TOPOLOGY` initializes it (x86-64)

The first dispatch of a process finds `TOPOLOGY` as the image holds it: its `Once` word (at `16`) is not
`0`. Its head then takes the slow path at the test of that word: it calls
`OnceLock<Topology>::initialize` (`topologyInitLabel`) and jumps back to the directive after the test.
`POOL` is not initialized either (its setup reads `num_threads()`), so the kit's facts before
`POOL`'s setup (`HeadInvU`) hold there but for `TOPOLOGY`'s counts, which the call gives. This module
runs that path to the ends of `head_stepU`, the path with `TOPOLOGY` initialized:

- `TopoInitIn`: the initializer's contract as this path uses it. It is a hypothesis; nothing here
  proves the pinned initializer. It has the stops `Stp`, a caller's premise `Rd` on the entry state and
  other bytes `G` the call may write as parameters. `TopoInitIn.of_spec` gives it from `TopologyInitSpec`,
  for an `Rd` with what that contract asks beyond the head's facts (`TopoSetupIn`: the fresh or complete `Once`
  word, std's statics, the image's constants) and a `G` with the statics it writes besides `TOPOLOGY` (`topoStatics`);
- `HeadInvT`: the head's facts with neither static initialized;
- `HeadInvT.headInvU_of_topo`: `HeadInvU` after the call, with the `T` threads it detected (`topoCtx`);
- `cold_call`: a call on a slow path, back to the main path;
- `topo_step`: from the head to the inline path's head (`AtInlU`) or `POOL`'s test (`AtPoolU`), against
  a head's data `d1` (`TopoHead`: the head's registers, the call's memory with `IN_TASK` clear).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubBytes wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero writesIn get?_of_unwritten
  apart_of_not_inRange apart_symm)

@[expose] public section

/-- `TOPOLOGY`'s bytes: the two counts, the `Once` word and its padding. -/
abbrev topoSize : Nat := 24

/-! ## The initializer's contract -/

section
variable [Kraken.Labels]

/-- `TOPOLOGY` is not initialized: its `Once` word is data memory and not `0` (`COMPLETE`). The image
holds `3` (`INCOMPLETE`). -/
def TopologyUninit (d : DataMem) : Prop :=
  ∃ s, WordAt d (addrOf topologyLabel + 16#64) 4 s ∧ s ≠ 0

/-- **The initializer's precondition**, the runtime at `σ`: `TopologyInitSpec`'s, the direction flag clear
and RSP `8` modulo `16` (System V), and the premise `Rd`. -/
def TopoInitPre (rt : Runtime) (S : Nat) (Rd : RtState → MachineData → Prop) (σ : RtState)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (addrOf topologyLabel) topoSize ∧
    NoWrap (addrOf topologyLabel) topoSize ∧
    (∀ p, InRange (addrOf topologyLabel) topoSize p → ¬ scratchRet m S p) ∧
    GotApart (addrOf topologyLabel) topoSize ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ Rd σ m

/-- **The initializer's postcondition** at the runtime `σ'` and `T` threads: `TopologyInitSpec`'s, the
bytes `G` among those it may write. -/
def TopoInitPost (rt : Runtime) (S : Nat) (G : BitVec 64 → Prop) (σ : RtState) (m m' : MachineData)
    (σ' : RtState) (T : Nat) : Prop :=
  RtPost rt S σ σ' (fun q ↦ InRange (addrOf topologyLabel) topoSize q ∨ G q) m m' ∧ NoGift σ σ' m ∧
    KeepsLive σ σ' ∧ TopologyAt T m'.dmem ∧ T < 2 ^ 64 ∧ HoleKept m m' ∧ NewFromRt σ σ' m ∧
    StdUsable (σ.tls 0) m'.dmem ∧ RandomStatics m'.dmem

end

/-- **`TOPOLOGY`'s initializer, as the slow path uses it** (a hypothesis of its users): from
`TopoInitPre` it stops in `Stp` or returns with `TopoInitPost`, the direction flag clear. -/
def TopoInitIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat)
    (Rd : RtState → MachineData → Prop) (G : BitVec 64 → Prop) : Prop :=
  ∀ σ, CallOrStop Stp (Kraken.label! topologyInitLabel) (TopoInitPre rt S Rd σ)
    (fun m m' ↦ (∃ σ' T, TopoInitPost rt S G σ m m' σ' T) ∧ m'.df = false)

/-! ## The head's facts before `TOPOLOGY`'s initializer -/

/-- **The context's facts at the head with neither static initialized**, the runtime at `σ`, the
dispatcher's scratch at `c.X.tbs 0` holding `line`, `G` the other bytes the initializer may write:
`HeadInvU` but for `TOPOLOGY`'s counts (`c.X.T` is not read). `TOPOLOGY`'s `Once` word is not `0`; its
`24` bytes are data memory, not wrapping, no GOT slot's, and none of the call's stack, `IN_TASK`,
`WORKER_ID`, `POOL`, the panic count, the dispatcher's `SCRATCH` cell and the vtable's slot; so are the bytes
`G`. The dispatcher's `WORKER_ID` holds `0`, below any thread count. -/
structure HeadInvT [Kraken.Labels] (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (G : BitVec 64 → Prop) (d : MachineData) : Prop where
  fr : FrameOk K c
  stkMapped : ∀ q, K.Stk c q → (d.dmem.get? q).isSome
  stackX : ∀ q, K.Stk c q → ¬ SharedU c line q
  stkOwn : ∀ q, K.Stk c q → ¬ σ.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk c (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt c.rt σ d.dmem
  inTask : WordAt d.dmem c.X.it 1 0
  cellW : WordAt d.dmem c.X.cell 8 0
  w0 : c.X.w0 = 0
  poolNw : NoWrap (addrOf poolLabel) 16
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  itStatics : ¬ ProverX64V3Clmul.Runtime.Statics c.X.it
  itCell : ¬ InRange c.X.cell 8 c.X.it
  tls : TlsScratch σ 1 c.X.tbs c.X.off (fun _ ↦ line) d.dmem
  scr : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q →
    ¬ K.Stk c q ∧ q ≠ c.X.it
  own : ∀ q, SharedU c line q → ¬ σ.own q ∧
    (¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q → GotApart q 1)
  itGot : GotApart c.X.it 1
  mapped : ∀ q, SharedU c line q → (d.dmem.get? q).isSome
  lineApart : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ PubBytes c.X.it c.X.cell q
  vt : VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
    ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ SharedU c line (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  uninit : PoolUninit d.dmem
  noPanic : NoPanic d.dmem
  poolMap : Mapped d.dmem (addrOf poolLabel) 16
  poolGot : GotApart (addrOf poolLabel) 16
  poolOwn : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ σ.own q
  poolOff : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i
  topo : TopologyUninit d.dmem
  topoMap : Mapped d.dmem (addrOf topologyLabel) topoSize
  topoNw : NoWrap (addrOf topologyLabel) topoSize
  topoGot : GotApart (addrOf topologyLabel) topoSize
  topoOff : ∀ q, InRange (addrOf topologyLabel) topoSize q ∨ G q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf poolLabel) 16 q ∧
    ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i

/-- **The context after the initializer**, `T` threads detected. -/
def topoCtx (c : DispCtx) (T : Nat) : DispCtx := { c with X := { c.X with T := T } }

/-- **The head's data after the initializer**, from the head's `d0`, the runtime at `σ` and the
dispatcher's lines `line` there: the registers and the flag `d0`'s; `HeadInvU` for the `T` threads
detected; data memory kept but for the runtime's own; memory changed only at the head's walk's frame bytes, the callees' stack,
`TOPOLOGY`'s `24` bytes, `G`, the runtime's memory and unmapped bytes; the runtime owns nothing new but
unmapped bytes and keeps its live blocks; the hole left alone. `post` is the call's whole postcondition. -/
structure TopoHead [Kraken.Labels] (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (G : BitVec 64 → Prop) (d0 : MachineData) (σ' : RtState) (T : Nat) (d1 : MachineData) : Prop where
  regs : d1.regs = d0.regs
  df : d1.df = d0.df
  inv : HeadInvU K (topoCtx c T) σ' line d1
  kept : KeptOff σ.own d0.dmem d1.dmem
  same : SameOutside d0.dmem d1.dmem (fun q ↦ (HeadW K c q ∧ q ≠ c.X.it) ∨ InRange c.lo (c.S - 8) q ∨
    (InRange (addrOf topologyLabel) topoSize q ∨ G q) ∨ σ.own q ∨ (d0.dmem.get? q).isNone)
  own : ∀ q, σ'.own q → σ.own q ∨ (d0.dmem.get? q).isNone
  live : KeepsLive σ σ'
  hole : HoleKept d0 d1
  post : ∃ S m m', Kept d0.dmem m.dmem ∧ SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) ∧
    TopoInitPost c.rt S G σ m m' σ' T ∧ ∀ q, q ≠ c.X.it → d1.dmem.get? q = m'.dmem.get? q

/-! ## The walks' checks -/

/-- **The head's walk to the slow path**: at the call's block `s` with the head's writes done
(`leafOk`) and the registers `kr` kept. -/
def topoGood (K : DispSite) (kr : List Reg64) (s : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at s) && leafOk K (kr.map fun r ↦ (r, .reg r)) lf.S

/-- The head's ways off the slow path: `IN_TASK` set, `TOPOLOGY` initialized. -/
def topoBad : List (SBool × Bool) := [(cIT, true), (cTopo, false)]

/-- **A slow path's one leaf**, its call (`initLeaf`). -/
def coldOk (l : Label) (kr : List Reg64) (back : Nat) : List Leaf → Bool
  | [lf] => initLeaf l kr back lf
  | _ => false

/-- The state after `TOPOLOGY`'s test: the head's regions, RSP region `0`'s `16`. -/
def restS (K : DispSite) : SState :=
  initRo [2] [K.fsz, 1, topoBytes] [(.rsp, .ptr 0 16)] [(topologyLabel, 2)]

/-- **The rest of the head's walk, from `TOPOLOGY`'s counts**: to the inline path under fewer than
two tasks (`cN`) or threads (`cT`), or to `POOL`'s test (`pool`) under neither; nothing written, `kr`
kept. -/
def restGood (K : DispSite) (kr : List Reg64) (pool : Nat) (cN cT : SBool) (lf : Leaf) : Bool :=
  (decide (lf.stop = .at K.inl) ||
      (decide (lf.stop = .at pool) && decide ((cN, false) ∈ lf.conds) &&
        decide ((cT, false) ∈ lf.conds))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 16)) && writesIn [] lf.S && keepsAll lf.S kr

/-- **The site's numbers the slow path reads**: the registers `kr` are callee-saved; those the head's
walk names (`rs`) are among them, each its own value; the head's slots hold `IN_TASK`'s address; no
register holds the job's environment at `POOL`'s test. -/
def topoKrOk (K : DispSite) (rs : List (Reg64 × Sym)) (kr : List Reg64) : Bool :=
  kr.all (fun r ↦ calleeSaved r) && rs.all (fun r ↦ decide (r.2 = .reg r.1) && regIn kr r.1) &&
    K.hslots.all (fun s ↦ decide (s.2.2 = .it)) && decide (K.dataR = none)

/-- **At the head with neither static initialized**, `n` tasks: `AtHeadU`'s registers and counts. -/
structure AtHeadT [Host] (K : DispSite) (k : Nat) (c : DispCtx) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (K.headEnv c st.data) = c.X.it
  df : st.data.df = false

end

public section

/-- Fewer bytes of a range that does not wrap around. -/
theorem noWrap_le {a : BitVec 64} {n n' : Nat} (h : NoWrap a n) (hn : n' ≤ n) : NoWrap a n' :=
  Nat.le_trans (Nat.add_le_add_left hn _) h

/-- **What `TOPOLOGY`'s setup asks of its entry `m` beyond `TopoInitPre`**: `TopologyInitSpec`'s clauses on the loaded image and on
std's statics, with `S` bytes of stack, the runtime at `σ` and the dispatcher's block of thread-local storage at `tb`. -/
structure TopoSetupIn [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop where
  tls0 : σ.tls 0 = tb
  off : ∀ p, InRange (addrOf topologyLabel) topoSize p → ¬ σ.own p ∧ ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p
  once : WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem
  statics : StaticsReady S σ (topoStatics (σ.tls 0))
    (fun p ↦ InRange (addrOf topologyLabel) topoSize p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) m
  kept : StaticsReady S σ (topoKeptStatics (σ.tls 0))
    (fun p ↦ InRange (addrOf topologyLabel) topoSize p ∨ InStatics (topoStatics (σ.tls 0)) p) m
  std : StdUsable (σ.tls 0) m.dmem
  vtable : OnceVtable S σ topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) m
  random : RandomInit S σ m
  image : TopoImage S σ (σ.tls 0) m
  errno : OnceErrnoSlot S m
  errnoTopo : Apart (addrOf topologyLabel) topoSize (gotAddr "__errno_location") 8

/-- **`TopologyInitSpec` gives the slow path's contract**, in a host whose every step keeps the direction flag, for a
premise `Rd` that gives what it asks (`TopoSetupIn`) and bytes `G` that hold the statics it writes besides `TOPOLOGY`. -/
theorem TopoInitIn.of_spec [Host] (hdk : DfKept) {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : TopologyInitSpec rt S tb)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hRd : ∀ σ m, Rd σ m → TopoSetupIn S σ tb m)
    (hG : ∀ q, InStatics (topoStatics tb) q → G q) :
    TopoInitIn AtStop rt S Rd G := fun σ m ⟨h1, h2, h3, h4, h5, hdf, hal, hR⟩ ↦ by
  have hI := hRd σ m hR
  have hw : ∀ q, (InRange (addrOf topologyLabel) 24 q ∨ InStatics (topoStatics (σ.tls 0)) q) →
      InRange (addrOf topologyLabel) topoSize q ∨ G q := fun q hq ↦ hq.imp_right fun hq ↦ hG q (hI.tls0 ▸ hq)
  refine (Eventually.dfKept hdk (h σ m ⟨h1, hI.tls0, h2, h3, fun p hp ↦ ⟨h4 p hp, hI.off p hp⟩, h5, hI.once, hI.statics,
    hI.kept, hI.std, hI.vtable, hI.random, hI.image, hI.errno, hI.errnoTopo, hdf, hal⟩)).mono fun _ h' ↦ h'.1.imp_left ?_
  rintro ⟨hpc, hsp, σ', T, ⟨hsv, hinv, hla, hso, hown, hgot⟩, hpost⟩
  exact ⟨hpc, hsp, ⟨σ', T, ⟨hsv, hinv, hla, fun q hq ↦ hso q fun hx ↦ hq (hx.imp_right fun hx ↦
      hx.imp_right fun hx ↦ hx.imp_left (hw q)),
    fun q hq ↦ (hown q hq).imp_right fun hx ↦ hx.imp_right (hw q), hgot⟩, hpost⟩, h'.2.trans hdf⟩

/-! ## The call on the slow path -/

section
variable [Host] {code : List Directive} {k : Nat}

/-- **A call on a slow path**, from its block `s`, under the callee's contract (`P`, `Q`, stopping in
`Stp`), to a stop in `Stp` or the directive `s'` the code jumps back to from `back`, memory and the
registers `kr` the call's return's. -/
theorem cold_call (hp : Placed code k) {jt : List (Nat × Nat)} {cuts cuts' : List Nat}
    {s back s' fsz : Nat} {l : Label} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (callS fsz) = some lv) (hok : coldOk l kr back lv = true)
    (hw' : run code jt cuts' back (callS fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    {Stp : MachineState → Prop} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : CallOrStop Stp (Kraken.label! l) P Q) {base : BitVec 64}
    (hQk : ∀ m m', Q m m' → ∀ q, InRange base fsz q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (h16 : 16 ≤ fsz) (hnw : NoWrap base fsz) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = base + 16#64)
    (hmap : Mapped st.data.dmem base fsz)
    (hpre : ∀ m, AtSetupCall k back base kr st.data m → P m) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ m m', AtSetupCall k back base kr st.data m ∧
      Q m m' ∧ st'.pc = Host.addrOf (k + s') ∧ rspOf st'.data = base + 16#64 ∧
      (∀ q, st'.data.dmem.get? q = m'.dmem.get? q) ∧ (∀ r ∈ kr, reg st'.data r = reg m' r) ∧
      st'.data.df = m'.df) st := by
  set env : Env := Env.ofMachine st.data [(base, fsz)] (fun _ ↦ 0)
    (Host.addrOf (k + back)).toBitVec with henv
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmap, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (callS fsz) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = base + BitVec.ofInt 64 16
    exact hrsp, trivial⟩ trivial trivial trivial
  obtain ⟨lf, rfl⟩ : ∃ lf, lv = [lf] := by
    match lv, hok with
    | [lf], _ => exact ⟨lf, rfl⟩
    | [], h => simp [coldOk] at h
    | _ :: _ :: _, h => simp [coldOk] at h
  simp only [coldOk, initLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hstop, hrsp1⟩, hmem⟩, hwi⟩, hkeep⟩ := hok
  refine walk_cases hp hw hwf (fun lf1 hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop]; rfl) hpc hm0 fun lf1 hlf st1 h1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := h1
  rw [hstop] at hpc1
  obtain ⟨hpcl, hret1⟩ := hpc1
  have hb0 : env.regions[0]? = some (base, fsz) := rfl
  -- Memory: the return address at region `0`'s `8`, else as before.
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange base 16) := fun q hq ↦ by
    by_cases hin : InRange base fsz q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm1.mem 0 base fsz hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm1 hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hretw := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm1.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by omega)
      (wroteAt_get (by rw [hmem]; decide)))
  have hrspm : rspOf st1.data = base + 8#64 := (hm1.regs .rsp _ hrsp1).trans (by
    show base + BitVec.ofInt 64 8 = base + 8#64
    rfl)
  have hA : AtSetupCall k back base kr st.data st1.data :=
    ⟨hrspm, hretw, hret1, hm1.kept_ro hwf, hs,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr, hm1.df⟩
  obtain ⟨dm, pcm⟩ := st1
  have hpc0 : pcm = Kraken.label! l := hpcl
  subst hpc0
  refine Eventually.bind (hspec dm (hpre dm hA)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hq⟩ | hstop2
  swap
  · exact .done _ (.inl hstop2)
  -- The jump back.
  have hkm : Mapped st2.data.dmem base fsz := fun i hi ↦ hQk _ _ hq _ (inRange_of_lt _ hi) (hA.kept _ (hmap i hi))
  have hrsp2' : rspOf st2.data = base + 16#64 := by
    rw [hrsp2, hA.rsp, BitVec.add_assoc]
    rfl
  set env' : Env := Env.ofMachine st2.data [(base, fsz)] with henv'
  have hwf' : env'.WFRo := (Env.wf_of (env := env') ⟨⟨hkm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm2 : Match env' (callS fsz) st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st2.data .rsp = base + BitVec.ofInt 64 16
    exact hrsp2', trivial⟩ trivial trivial trivial
  obtain ⟨lf', rfl⟩ : ∃ lf', lv' = [lf'] := by
    match lv', hok' with
    | [lf'], _ => exact ⟨lf', rfl⟩
    | [], h' => simp [jmpOk] at h'
    | _ :: _ :: _, h' => simp [jmpOk] at h'
  simp only [jmpOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨-, hstop'⟩, hrsp'⟩, hwi'⟩, hkeep'⟩ := hok'
  refine walk_cases hp hw' hwf' (fun lf hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop']; trivial)
    (hpc2.trans hA.retA) hm2 fun lf hlf st3 h3 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc3⟩ := h3
  rw [hstop'] at hpc3
  refine .done _ (.inr ⟨dm, st2.data, hA, hq, hpc3, ?_, fun q ↦ ?_, fun r hr ↦ ?_, hm3.df⟩)
  · exact (hm3.regs .rsp _ hrsp').trans (by
      show base + BitVec.ofInt 64 16 = base + 16#64
      rfl)
  · exact get?_of_unwritten hm3 hwf' hwi' fun r hr ↦ by cases hr
  · exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep' hr

end

/-! ## The head's facts across the call -/

section
variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {σ : RtState} {line : BitVec 64 × Nat}
  {G : BitVec 64 → Prop} {d0 m : MachineData}

namespace HeadInvT

variable (hT : HeadInvT K c σ line G d0)
include hT

/-- `IN_TASK` is none of the call's stack. -/
theorem it_stk : ¬ K.Stk c c.X.it := fun hs ↦ hT.stackX _ hs sharedU_it

/-- **The runtime at the call**: memory changed since the head only on the call's stack and at
`IN_TASK`. -/
theorem rtAt (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it)) : RtAt c.rt σ m.dmem :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hT.rt hkm hsm
    (fun q hq ↦ hq.elim (hT.stkOwn q) fun e ↦ e ▸ (hT.own _ sharedU_it).1)
    fun l hl i hi hq ↦ hq.elim (hT.stkGot l hl i hi) fun e ↦ hT.itGot l hl i hi (e ▸ inRange_self _)

/-- **The initializer's precondition at its call** (RSP region `0`'s `8`, `S + 8 ≤ c.S`). -/
theorem topoInit_pre (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it))
    (hr : rspOf m = c.base + 8#64) (hdf : m.df = false) {S : Nat} (hS : S + 8 ≤ c.S)
    {Rd : RtState → MachineData → Prop} (hRd : Rd σ m) : TopoInitPre c.rt S Rd σ m := by
  have hrt := hT.rtAt hkm hsm
  have hf := hT.fr
  refine ⟨⟨stackOk_of hf hr hS fun q hq ↦ hkm q (hT.stkMapped q hq), hrt.1, hrt.2.1,
      fun q hq ↦ hT.stkOwn q (scratchRet_stk hf hr hS hq), hrt.2.2,
      fun l hl i hi hq ↦ hT.stkGot l hl i hi (scratchRet_stk hf hr hS hq)⟩,
    fun i hi ↦ hkm _ (hT.topoMap i hi), hT.topoNw,
    fun q hq hs ↦ (hT.topoOff q (.inl hq)).1 (scratchRet_stk hf hr hS hs), hT.topoGot, hdf, ?_, hRd⟩
  have := hf.top; have := hf.f16; have := hf.al
  rw [hr, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The head's facts before `POOL`'s setup, after the initializer** (`HeadInvU`), in the call's memory
with `IN_TASK` clear (`d1`), for the `T` threads the call detected. -/
theorem headInvU_of_topo (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it))
    {S : Nat} (hscr : ∀ q, scratch m S q → K.Stk c q) {m' d1 : MachineData} {σ' : RtState} {T : Nat}
    (hpost : TopoInitPost c.rt S G σ m m' σ' T) (hit : d1.dmem.get? c.X.it = some 0)
    (hd : ∀ q, q ≠ c.X.it → d1.dmem.get? q = m'.dmem.get? q) :
    HeadInvU K (topoCtx c T) σ' line d1 := by
  obtain ⟨hrtp, hng, hkl, htopo, -, -, hnew, -⟩ := hpost
  have hf := hT.fr
  have hs2 := hrtp.2.2.2.1
  have hitT : ¬ InRange (addrOf topologyLabel) topoBytes c.X.it := fun h ↦ hT.itStatics (.inl h)
  -- A byte mapped at the head and none of the runtime's is none of the runtime's after the call.
  have ownN : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q hs hn h ↦
    (hng q h).elim hn fun hx ↦ not_isNone_of_isSome (hkm q hs) hx
  have keep : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ K.Stk c q →
      ¬ (InRange (addrOf topologyLabel) topoSize q ∨ G q) → q ≠ c.X.it →
      d1.dmem.get? q = d0.dmem.get? q :=
    fun q hs ho hk ht hi ↦ (hd q hi).trans ((hs2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact ho hx
      · exact hk (hscr q hx)
      · exact ht hx
      · exact not_isNone_of_isSome (hkm q hs) hx).trans (hsm q fun hx ↦ hx.elim hk hi))
  -- The same for a shared byte.
  have keepS : ∀ q, SharedU c line q → ¬ (InRange (addrOf topologyLabel) topoSize q ∨ G q) →
      q ≠ c.X.it → d1.dmem.get? q = d0.dmem.get? q := fun q hq ↦
    keep q (hT.mapped q hq) (hT.own q hq).1 fun hs ↦ hT.stackX q hs hq
  have hkd : KeptOff σ.own d0.dmem d1.dmem := fun q ho hq ↦ by
    by_cases hi : q = c.X.it
    · rw [hi, hit]; rfl
    · rw [hd q hi]; exact hrtp.keptOff q ho (hkm q hq)
  have hitO : ¬ σ'.own c.X.it := ownN _ (hT.mapped _ sharedU_it) (hT.own _ sharedU_it).1
  have hitW : WordAt d1.dmem c.X.it 1 0 := wordAt_of_digits (by decide) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [show c.X.it + BitVec.ofNat 64 0 = c.X.it from BitVec.add_zero _, hit]
    rfl
  -- `POOL`'s and the panic count's bytes a dispatch reads are shared.
  have hP12 : ∀ q, InRange (addrOf poolLabel) poolStaticBytes q → SharedU c line q := fun q hq ↦
    .inr (.inl (.inr (.inl hq)))
  have hGpc : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q → SharedU c line q := fun q hq ↦
    .inr (.inl (.inr (.inr hq)))
  have hT0 := hT.tls 0 (by decide)
  have hcm : ∀ i < scratchCellBytes,
      (d0.dmem.get? (scratchCell (c.X.tbs 0) c.X.off + BitVec.ofNat 64 i)).isSome :=
    hT0.1.2.2.2.2.2.2.2.2.1
  refine
    { fr := ⟨hf.S8, hf.lo, hf.top, hf.f16, hf.al⟩
      stkMapped := fun q hq ↦ hkd q (hT.stkOwn q hq) (hT.stkMapped q hq)
      stackX := hT.stackX
      stkOwn := fun q hq ↦ ownN q (hT.stkMapped q hq) (hT.stkOwn q hq)
      stkGot := hT.stkGot
      rt := ?_
      pub :=
        { topo := ProverX64V3Clmul.Runtime.TopologyAt.of_agree htopo fun i hi ↦
            hd _ fun e ↦ hitT (e ▸ inRange_of_lt _ hi)
          inTask := hitW
          cellW := ?_
          w0 := ?_
          topoNw := noWrap_le hT.topoNw (by decide)
          poolNw := noWrap_le hT.poolNw (by decide)
          panicNw := hT.panicNw
          itStatics := hT.itStatics
          itCell := hT.itCell
          itOwn := hitO
          itGot := hT.itGot }
      tls := ?_
      scr := hT.scr
      own := fun q hq ↦ ⟨ownN q (hT.mapped q hq) (hT.own q hq).1, (hT.own q hq).2⟩
      mapped := fun q hq ↦ hkd q (hT.own q hq).1 (hT.mapped q hq)
      lineApart := hT.lineApart
      vt := ⟨⟨hT.vt.1.1.of_agree fun i hi ↦ ?_, hT.vt.1.2⟩, fun i hi ↦ ⟨(hT.vt.2 i hi).1,
        (hT.vt.2 i hi).2.1, ownN _ (hT.vt.1.1.1 i hi) (hT.vt.2 i hi).2.2⟩⟩
      uninit := ?_
      noPanic := ?_
      poolMap := fun i hi ↦ hkd _ (hT.poolOwn _ (inRange_of_lt _ hi)) (hT.poolMap i hi)
      poolNw := hT.poolNw
      poolGot := hT.poolGot
      poolOwn := fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact ownN _ (hT.poolMap i hi) (hT.poolOwn _ hq)
      poolOff := hT.poolOff }
  · -- the runtime: `IN_TASK` is none of its bytes
    refine ProverX64V3Clmul.Runtime.RtAt.of_same (W := (· = c.X.it)) hrtp.rtAt
      (fun q hq ↦ ?_) (fun q hq ↦ hd q hq) (fun q hq ↦ hq ▸ hitO)
      fun l hl i hi e ↦ hT.itGot l hl i hi (e ▸ inRange_self _)
    by_cases hi : q = c.X.it
    · rw [hi, hit]; rfl
    · rw [hd q hi]; exact hq
  · -- `WORKER_ID`
    show WordAt d1.dmem c.X.cell 8 c.X.w0
    rw [hT.w0]
    refine hT.cellW.of_agree fun i hi ↦ ?_
    have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    exact keepS _ (.inr (.inr (.inr hin))) (fun h ↦ (hT.topoOff _ h).2.2.1 hin)
      fun e ↦ hT.itCell (e ▸ hin)
  · -- `0` is below the thread count
    show c.X.w0 < T
    rw [hT.w0]
    obtain ⟨-, -, -, -, -, h1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts htopo
    exact h1
  · -- the dispatcher's scratch
    intro i hi
    obtain rfl : i = 0 := by omega
    obtain ⟨hsa, hll, -, hcl, ht0, hwd, hlv⟩ := hT0
    refine ⟨hsa.of_inScratch (R := fun q ↦ d1.dmem.get? q ≠ d0.dmem.get? q)
      (fun q hq ↦ hkd q (hq.elim (fun h ↦ (hcl q h).1) fun h ↦ (hT.own q (.inl h)).1))
      (fun q hq ↦ Classical.not_not.mp hq) fun j hj _ ↦ ?_, fun h ↦ hkl _ (hll h),
      fun j hj hne ↦ absurd (by omega) hne, fun q hq ↦ ⟨?_, (hcl q hq).2⟩,
      (congrFun hrtp.2.2.2.2.2.2.1 0).trans ht0,
      fun q hq ↦ ⟨hkd q (hwd q hq).2.1 (hwd q hq).1, ownN q (hwd q hq).1 (hwd q hq).2.1, (hwd q hq).2.2⟩, fun q hq b hb hin ↦ ?_⟩
    · have hin := inRange_of_lt (scratchCell (c.X.tbs 0) c.X.off) hj
      exact not_not_intro (keep _ (hcm j hj) (hcl _ hin).1 (hT.scr _ hin).1
        (fun h ↦ (hT.topoOff _ h).2.2.2.2.2.1 hin) (hT.scr _ hin).2)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact ownN _ (hcm j hj) (hcl _ hq).1
    · -- a new live block came from the runtime
      by_cases hb0 : b ∈ σ.live
      · exact hlv q hq b hb0 hin
      · have hmo : (d0.dmem.get? q).isSome ∧ ¬ σ.own q := by
          rcases hq with hq | hq
          · refine ⟨?_, (hcl q hq).1⟩
            obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
            exact hcm j hj
          · exact ⟨(hwd q hq).1, (hwd q hq).2.1⟩
        exact (hnew b hb hb0 q hin).elim hmo.2 (not_isNone_of_isSome (hkm q hmo.1))
  · -- the vtable's slot
    obtain ⟨h1, h2, h3⟩ := hT.vt.2 i hi
    exact keep _ (hT.vt.1.1.1 i hi) h3 h1 (fun h ↦ (hT.topoOff _ h).2.2.2.2.2.2 i hi rfl)
      fun e ↦ h2 (e ▸ sharedU_it)
  · -- `POOL`'s `Once` word
    refine WordAt.of_agree hT.uninit fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    have h16 : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 (8 + i)) :=
      inRange_of_lt _ (by omega)
    exact keepS _ (hP12 _ (inRange_of_lt _ (by unfold poolStaticBytes; omega)))
      (fun h ↦ (hT.topoOff _ h).2.2.2.1 h16) (hT.poolOff _ h16).2.1
  · -- the panic count
    refine WordAt.of_agree hT.noPanic fun i hi ↦ ?_
    have hin : InRange (addrOf globalPanicCountLabel) 8
        (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    exact keepS _ (hGpc _ hin) (fun h ↦ (hT.topoOff _ h).2.2.2.2.1 hin)
      fun e ↦ hT.itStatics (e ▸ .inr (.inr hin))

end HeadInvT

/-- **The count of threads is a word**: the initializer's postcondition states it. `POOL`'s setup asks for it. -/
theorem TopoHead.lt {σ' : RtState} {T : Nat} {d1 : MachineData} (h : TopoHead K c σ line G d0 σ' T d1) : T < 2 ^ 64 :=
  have ⟨_, _, _, _, _, h, _⟩ := h.post
  h.2.2.2.2.1

/-- **A frame byte off the head's walk's writes** is the head's after the initializer. -/
theorem TopoHead.frame (hT : HeadInvT K c σ line G d0) {σ' : RtState} {T : Nat} {d1 : MachineData}
    (h : TopoHead K c σ line G d0 σ' T d1) {q : BitVec 64} (hq : InRange c.base K.fsz q)
    (hw : ¬ HeadW K c q) : d1.dmem.get? q = d0.dmem.get? q := by
  have hs := hT.fr.frame_stk hq
  refine h.same q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx | hx
  · exact hw hx.1
  · have h1 := (hT.fr.out_stack hx).2
    have := hT.fr.top
    have := hT.fr.f16
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    omega
  · exact (hT.topoOff q hx).1 hs
  · exact hT.stkOwn q hs hx
  · exact not_isNone_of_isSome (hT.stkMapped q hs) hx

/-- **The head's environment is well formed**: the frame, `IN_TASK` and `TOPOLOGY` data memory, not
wrapping and apart. -/
theorem headEnv_wf (hf : FrameOk K c) {d : MachineData} (hfm : Mapped d.dmem c.base K.fsz)
    (him : (d.dmem.get? c.X.it).isSome) (htm : Mapped d.dmem (addrOf topologyLabel) topoBytes)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hfi : ∀ q, InRange c.base K.fsz q → q ≠ c.X.it)
    (hft : ∀ q, InRange c.base K.fsz q → ¬ InRange (addrOf topologyLabel) topoBytes q)
    (hit : ¬ InRange (addrOf topologyLabel) topoBytes c.X.it) : (K.headEnv c d).WFRo := by
  have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f16; omega)
    (by decide) fun i hi hin ↦ by
      obtain rfl : i = 0 := by omega
      rw [add_ofNat_zero] at hin
      exact hfi _ hin rfl
  have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
      hft _ hin (inRange_of_lt _ hi)
  have h12 : Apart c.X.it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hit (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ inRange_of_lt _ hi)
  refine Env.wf_of_ro (env := K.headEnv c d) ⟨⟨hfm, hf.frame_nw⟩, ⟨fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [add_ofNat_zero]; exact him, c.X.it.isLt⟩, ⟨htm, htn⟩, trivial⟩ ?_
  intro r r' b b' m m' hr hne h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hr01 : r = 0 ∨ r = 1 := by
    simp only [DispSite.headEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  rcases hr01 with rfl | rfl <;> cases h1
  · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact h01
    · exact h02
  · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact apart_symm h01
    · exact h12

end

/-! ## The dispatch's head through the initializer -/

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat} {σ : RtState} {line : BitVec 64 × Nat} {G : BitVec 64 → Prop}

/-- **The head with neither static initialized**: from the head (`AtHeadT`, `HeadInvT`), through
`TOPOLOGY`'s initializer (its block `s`, the call returning to `back`, the code back at `s'`), to a stop in
`Stp` or, against the head's data `d1` after the call (`TopoHead`), the ends of `head_stepU`: the inline
path's head or `POOL`'s test, for the `T` threads detected. The site gives its four walks with their
checks, the tests of its head's walk (`H`) and the count's test on the kept registers (`hcN`); the
caller the initializer's contract (`hinit`) and its premise at the call (`hRd`). -/
theorem topo_step (H : HeadCode code K rs) (hp : Placed code k) {jt : List (Nat × Nat)}
    {cA cB cC cD : List Nat} {s back s' : Nat} {kr : List Reg64} {lA lB lC lD : List Leaf}
    (wA : run code jt cA K.head K.headS = some lA) (okA : leavesOk (topoGood K kr s) topoBad lA = true)
    (wB : run code jt cB s (callS K.fsz) = some lB)
    (okB : coldOk topologyInitLabel kr back lB = true)
    (wC : run code jt cC back (callS K.fsz) = some lC) (okC : jmpOk s' kr lC = true)
    (wD : run code jt cD s' (restS K) = some lD)
    (okD : leavesOk (restGood K kr H.pool H.cN H.cT) [] lD = true)
    (hkr : topoKrOk K rs kr = true) (hsl : slotsOk K = true) (hhs : hslotsOk K = true)
    {Stp : MachineState → Prop} {S : Nat} (hS : S + 8 ≤ c.S) {Rd : RtState → MachineData → Prop}
    (hinit : TopoInitIn Stp c.rt S Rd G) {st : MachineState}
    (hcN : ∀ env : Env, (∀ r ∈ kr, env.regs r = reg st.data r) → H.cN.eval env = decide (n < 2))
    (hT : HeadInvT K c σ line G st.data) (h : AtHeadT K k c st)
    (hRd : ∀ m : MachineData, Kept st.data.dmem m.dmem →
      SameOutside st.data.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) → rspOf m = c.base + 8#64 →
      Rd σ m) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ' T d1, TopoHead K c σ line G st.data σ' T d1 ∧
      (AtInlU K k (topoCtx c T) rs d1 st' ∨ AtPoolU K rs k (topoCtx c T) H.pool n d1 st')) st := by
  have hf := hT.fr
  have := hf.top; have := hf.f16; have := hf.lo; have := hf.S8
  simp only [topoKrOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hkr
  obtain ⟨⟨⟨hsv, hrs⟩, hits⟩, hdat⟩ := hkr
  have hstF : ∀ q, InRange c.base K.fsz q → K.Stk c q := fun q hq ↦ hf.frame_stk hq
  have hlow : ∀ q, InRange c.base 16 q → InRange c.base K.fsz q := fun q hq ↦ low_frame hf hq
  have h20 : ∀ q, InRange (addrOf topologyLabel) topoBytes q →
      InRange (addrOf topologyLabel) topoSize q := fun _ hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hitF : ∀ q, InRange c.base K.fsz q → q ≠ c.X.it := fun q hq e ↦ hT.it_stk (e ▸ hstF q hq)
  have hftF : ∀ q, InRange c.base K.fsz q → ¬ InRange (addrOf topologyLabel) topoBytes q :=
    fun q hq ht ↦ (hT.topoOff q (.inl (h20 q ht))).1 (hstF q hq)
  have hitT : ¬ InRange (addrOf topologyLabel) topoBytes c.X.it := fun hx ↦ hT.itStatics (.inl hx)
  have hfm : Mapped st.data.dmem c.base K.fsz := fun i hi ↦ hT.stkMapped _ (hf.frame_stack hi)
  have hitS : (st.data.dmem.get? c.X.it).isSome := hT.mapped _ sharedU_it
  have hnw20 : NoWrap (addrOf topologyLabel) topoBytes := noWrap_le hT.topoNw (by decide)
  -- The head's walk: `IN_TASK` clear, `TOPOLOGY`'s `Once` word not `0`.
  have hwf : (K.headEnv c st.data).WFRo := headEnv_wf hf hfm hitS
    (fun i hi ↦ hT.topoMap i (Nat.lt_of_lt_of_le hi (by decide))) hnw20 hitF hftF hitT
  have hm0 : Match (K.headEnv c st.data) K.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show K.itS.eval (K.headEnv c st.data) = c.X.it + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h.it
  have c_it : cIT.eval (K.headEnv c st.data) = false := by
    have hL : (K.headEnv c st.data).load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
      show WordAt st.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0
      rw [add_ofNat_zero]; exact hT.inTask)
    show (!CmpOp.apply .eq .W8 ((K.headEnv c st.data).load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL]; decide
  have c_topo : cTopo.eval (K.headEnv c st.data) = true := by
    obtain ⟨v, hv, hv0⟩ := hT.topo
    have hlt : v < 2 ^ 32 := by
      have := ProverX64V3Clmul.Trace.wordOf_lt' st.data.dmem (addrOf topologyLabel + 16#64) 4
      rw [hv.2] at this
      exact this
    have hL : (K.headEnv c st.data).load 2 16 4 = BitVec.ofNat 64 v := eval_load (by
      show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 v
      exact hv)
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((K.headEnv c st.data).load 2 16 4)
      ((K.headEnv c st.data).load 2 16 4)) (BitVec.ofNat 64 0)) = true
    rw [hL, eq32_and_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
      Nat.mod_eq_of_lt hlt]
    simp [hv0]
  refine walk_cases hp wA hwf (leavesOk_retOk okA) h.pc hm0 fun lf hlf st1 h1 ↦ ?_
  obtain ⟨hm1, hcs1, hpc1⟩ := h1
  have hg := leaf_good okA (by
    intro x hx
    simp only [topoBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact c_it
    · exact c_topo) hlf hcs1
  simp only [topoGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  rw [hg.1] at hpc1
  obtain ⟨hrsp1, hdf1, hK1, hrg1⟩ := leaf_postU hf h.df h.it hwf hg.2 hm1
  have hrg1' : ∀ r ∈ kr, reg st1.data r = reg st.data r := fun r hr ↦
    hrg1 (r, .reg r) (List.mem_map_of_mem hr)
  have hsm1 : SameOutside st.data.dmem st1.data.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) := fun q hq ↦
    hK1.same q fun hx ↦ hx.elim (fun e ↦ hq (.inr e)) fun hin ↦ hq (.inl (hstF q hin))
  -- The call, from the head's memory.
  have hAk : ∀ m, AtSetupCall k back c.base kr st1.data m → Kept st.data.dmem m.dmem ∧
      SameOutside st.data.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) := fun m hA ↦
    ⟨fun q hq ↦ hA.kept q (hK1.kept q hq), fun q hq ↦
      (hA.same q fun h16 ↦ hq (.inl (hstF q (hlow q h16)))).trans (hsm1 q hq)⟩
  refine Eventually.bind (cold_call hp wB okB wC okC (hinit σ)
    (fun m m' hq q hin ↦ by obtain ⟨⟨_, _, hq⟩, -⟩ := hq; exact hq.1.keptOff q (hT.stkOwn q (hstF q hin)))
    (by omega) hf.frame_nw hpc1 hrsp1
    (fun i hi ↦ hK1.kept _ (hfm i hi)) fun m hA ↦
      hT.topoInit_pre (hAk m hA).1 (hAk m hA).2 hA.rsp (hA.df.trans hdf1) hS
        (hRd m (hAk m hA).1 (hAk m hA).2 hA.rsp)) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨m, m', hA, ⟨⟨σ', T, hpost⟩, hdf'⟩, hpc2, hrsp2, hmem2, hregs2, hdf2⟩
  · exact .done _ (.inl h2)
  obtain ⟨hkm, hsm⟩ := hAk m hA
  have hs2 := hpost.1.2.2.2.1
  -- The head's data after the call: the call's memory with `IN_TASK` clear.
  obtain ⟨dd, hd0, hd1⟩ := exists_set m'.dmem c.X.it 0
  have hInv := hT.headInvU_of_topo hkm hsm (fun q hq ↦ (callee_low hf hA.rsp hS hq).elim
    (fun h16 ↦ hstF q (hlow q h16)) fun hlo ↦ (hf.out_stack hlo).1) (d1 := { st.data with dmem := dd })
    hpost hd0 hd1
  have hnoneO : ∀ q, (m.dmem.get? q).isNone → (st.data.dmem.get? q).isNone := fun q ↦ isNone_of_kept hkm
  -- What the call keeps: a byte off its stack, `TOPOLOGY`, `G` and the runtime's memory.
  have hk2 : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange c.base 16 q →
      ¬ InRange c.lo (c.S - 8) q → ¬ (InRange (addrOf topologyLabel) topoSize q ∨ G q) →
      m'.dmem.get? q = st1.data.dmem.get? q := fun q hs ho h16 hlo ht ↦ (hs2 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact ho hx
    · exact (callee_low hf hA.rsp hS hx).elim h16 hlo
    · exact ht hx
    · exact not_isNone_of_isSome (hkm q hs) hx).trans (hA.same q h16)
  have hkd : KeptOff σ.own st.data.dmem dd := fun q ho hq ↦ by
    by_cases hi : q = c.X.it
    · rw [hi, hd0]; rfl
    · rw [hd1 q hi]; exact hpost.1.keptOff q ho (hkm q hq)
  have hHead : TopoHead K c σ line G st.data σ' T { st.data with dmem := dd } := by
    refine ⟨rfl, rfl, hInv, hkd, fun q hq ↦ ?_, fun q hq ↦ (hpost.2.1 q hq).imp_right (hnoneO q),
      hpost.2.2.1, fun q hqh hn ↦ ?_, ⟨S, m, m', hkm, hsm, hpost, hd1⟩⟩
    · by_cases hi : q = c.X.it
      · subst hi
        exact hd0.trans (by
          have hw := hT.inTask.1 0 (by decide)
          have h0 := ProverX64V3Clmul.Runtime.wordOf_zero_byte hT.inTask.2 (i := 0) (by decide)
          rw [add_ofNat_zero] at hw h0
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hw
          rw [hb, Option.getD_some] at h0
          rw [hb, h0])
      · have hs : (st.data.dmem.get? q).isSome := by
          cases hx : st.data.dmem.get? q with
          | none => exact (hq (.inr (.inr (.inr (.inr (by rw [hx]; rfl)))))).elim
          | some _ => rfl
        have hnW : ¬ HeadW K c q := fun hx ↦ hq (.inl ⟨hx, hi⟩)
        refine (hd1 q hi).trans ((hk2 q hs (fun hx ↦ hq (.inr (.inr (.inr (.inl hx)))))
          (fun hx ↦ hnW (.inr (.inl hx))) (fun hx ↦ hq (.inr (.inl hx)))
          fun hx ↦ hq (.inr (.inr (.inl hx)))).trans ?_)
        by_cases hin : InRange c.base K.fsz q
        · exact hK1.frame q hnW hin
        · exact hK1.same q fun hx ↦ hx.elim hi hin
    · -- the hole: unmapped at the head, so off the frame and `IN_TASK`
      have hi : q ≠ c.X.it := fun e ↦ not_isNone_of_isSome hitS (e ▸ hn)
      have hnk : ¬ (K.Stk c q ∨ q = c.X.it) := fun hx ↦
        hx.elim (fun hx ↦ not_isNone_of_isSome (hT.stkMapped q hx) hn) hi
      show (dd.get? q).isNone
      rw [hd1 q hi]
      exact hpost.2.2.2.2.2.1 q hqh (by rw [hsm q hnk]; exact hn)
  -- Memory since the head's data after the call.
  have hKU : ∀ d : DataMem, (∀ q, d.get? q = m'.dmem.get? q) →
      KeepU K (topoCtx c T) { st.data with dmem := dd } d := fun d hd ↦ by
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, fun q _ hin ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hd q]
      by_cases hi : q = c.X.it
      · subst hi; exact hpost.1.keptOff _ (hT.own _ sharedU_it).1 (hkm _ hitS)
      · rw [← hd1 q hi]; exact hq
    · exact (hd q).trans (hd1 q fun e ↦ hq (.inl e)).symm
    · exact (hd _).trans ((hk2 _ hitS (hT.own _ sharedU_it).1 (fun hx ↦ hitF _ (hlow _ hx) rfl)
        (fun hx ↦ hT.it_stk (hf.out_stack hx).1) fun hx ↦ (hT.topoOff _ hx).2.1 rfl).trans hK1.it)
    · exact (hd q).trans (hd1 q (hitF q hin)).symm
    · have hs' := of_decide_eq_true (List.all_eq_true.mp hhs s hs)
      have hb := of_decide_eq_true (List.all_eq_true.mp hsl s hs')
      have hw0 := hK1.slots s hs
      rw [hits s hs] at hw0 ⊢
      refine WordAt.of_agree hw0 fun i hi ↦ ?_
      show d.get? (c.base + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 i) = _
      have e : (topoCtx c T).base + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (s.1 + i) := by
        show c.base + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 i = _
        rw [add_add_ofNat]
      rw [add_add_ofNat, e]
      obtain ⟨f1, f2, f3⟩ := frame_hi hf (o := s.1 + i) (by omega) (by omega)
      exact (hd _).trans (hk2 _ (hT.stkMapped _ f1) (hT.stkOwn _ f1) f2 f3
        fun hx ↦ (hT.topoOff _ hx).1 f1)
  have hregs : ∀ r ∈ kr, reg st2.data r = reg st.data r := fun r hr ↦
    (hregs2 r hr).trans ((hpost.1.1.1 r (hsv r hr)).trans ((hA.regs r hr).trans (hrg1' r hr)))
  -- The rest of the head, from `TOPOLOGY`'s counts.
  have htopo2 : TopologyAt T st2.data.dmem :=
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree hpost.2.2.2.1 fun i _ ↦ hmem2 _
  obtain ⟨perf, eff, hperf, heff, hTT, -⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts htopo2
  have hk02 : KeptOff σ.own st.data.dmem st2.data.dmem := fun q ho hq ↦ by
    rw [hmem2 q]; exact hpost.1.keptOff q ho (hkm q hq)
  have hwf2 : (K.headEnv c st2.data).WFRo := headEnv_wf hf (fun i hi ↦ hk02 _ (hT.stkOwn _ (hf.frame_stack hi)) (hfm i hi))
    (hk02 _ (hT.own _ sharedU_it).1 hitS) (ProverX64V3Clmul.Runtime.TopologyAt.mapped htopo2) hnw20 hitF hftF hitT
  have hm2 : Match (K.headEnv c st2.data) (restS K) st2.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st2.data = c.base + BitVec.ofInt 64 16
    exact hrsp2
  have c_N : H.cN.eval (K.headEnv c st2.data) = decide (n < 2) := hcN _ hregs
  have c_T : H.cT.eval (K.headEnv c st2.data) = decide ((eff + perf) % 2 ^ 64 < 2) :=
    H.cT_eval _ perf eff
      (eval_load (by
        show WordAt st2.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
        rw [add_ofNat_zero]; exact hperf))
      (eval_load (by
        show WordAt st2.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
        exact heff))
  refine walk_cases hp wD hwf2 (leavesOk_retOk okD) hpc2 hm2 fun lf hlf st3 h3 ↦ ?_
  obtain ⟨hm3, hcs3, hpc3⟩ := h3
  have hg3 := leaf_good okD (fun x hx ↦ absurd hx List.not_mem_nil) hlf hcs3
  simp only [restGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg3
  obtain ⟨⟨⟨hst, hrspL⟩, hwi⟩, hkp⟩ := hg3
  have hrsp3 : rspOf st3.data = c.base + 16#64 := (hm3.regs .rsp _ hrspL).trans (by
    show c.base + BitVec.ofInt 64 16 = c.base + 16#64
    rfl)
  have hdf3 : st3.data.df = false := hm3.df.trans (hdf2.trans hdf')
  have hmem3 : ∀ q, st3.data.dmem.get? q = m'.dmem.get? q := fun q ↦
    (get?_of_unwritten hm3 hwf2 hwi fun r hr ↦ by cases hr).trans (hmem2 q)
  have hrg3 : ∀ r ∈ rs, reg st3.data r.1 =
      r.2.eval (K.headEnv (topoCtx c T) { st.data with dmem := dd }) := fun r hr ↦ by
    obtain ⟨he, hin⟩ := hrs r hr
    have hin' := regIn_iff.mp hin
    rw [he]
    exact (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkp hin').trans (hregs r.1 hin')
  rcases hst with hst | ⟨⟨hst, hcn⟩, hct⟩
  · rw [hst] at hpc3
    exact .done _ (.inr ⟨σ', T, _, hHead, .inl ⟨hpc3, hrsp3, hdf3, hKU _ hmem3, hrg3⟩⟩)
  · rw [hst] at hpc3
    have hn : H.cN.eval (K.headEnv c st2.data) = false := mem_of_allOf hcs3 hcn
    have ht : H.cT.eval (K.headEnv c st2.data) = false := mem_of_allOf hcs3 hct
    rw [c_N] at hn
    rw [c_T] at ht
    have hn2 := of_decide_eq_false hn
    have ht2 := of_decide_eq_false ht
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    refine .done _ (.inr ⟨σ', T, _, hHead, .inr ⟨hpc3, by omega, ?_, hrsp3, hdf3, hKU _ hmem3, hrg3,
      fun r hr ↦ ?_⟩⟩)
    · show 2 ≤ T
      omega
    · rw [hdat] at hr
      cases hr

end

#guard_axioms TopoInitIn.of_spec
#guard_axioms cold_call
#guard_axioms HeadInvT.headInvU_of_topo
#guard_axioms topo_step

end ProverX64V3Clmul.DispKit
