module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MalCommon
public import ProverX64V3Clmul.Trace.Append.Body.MulCopy
public import ProverX64V3Clmul.Trace.Append.Mul

/-!
# The `MUL` table's allocation setup and loop, in the body's form (x86-64)

`tab_r72` and `tab_mal_loop` hold for a table's code `T` at a layout `Y` (`RszLay`: the registers' renamings and the directives),
from its walks read so (`RszAs`). `Tab.RszOk.as` gives these for the `MUL`, `SET`, `DEREF` and `JUMP` tables (`mulLayR`: no
register renamed); the `KECCAK` table has its own layout.

`tab_r72`: for the `MUL` table, from `.LBB507_116` (directive 17 of `mulTab.seg`, `mulTab.lAlloc`, where the reserve returns and where the entry goes
with room), with the body's `AState` at the table's `c0` chunks (`MR72`), `RowSet::append` sets RBP to the chunks' buffer, RBX past
chunk `c0`'s capacity, R14 to `malloc` from its GOT slot, R13 to `c0` (from R12), then RELOADS R12 from the frame's word at `F + 8`
(`movq 8(%rsp), %r12`, `RFacts.wtls`: `X.tls`), and reaches the allocation loop's head (`.LBB507_117`, `MLoopAt 26`) at chunk
`c0`, memory unchanged. The walk is the main branch's (`mulTab_rszOk.r72`, `r72L mulTab`); the proof is `xr72_spec`'s with
`mulTab`'s directives. The state at 17 is the reserve's post (R12 the table's length) or the entry's with room.

`tab_mal_loop`: `mal_loopR` at the table's directives; for the `MUL` table in `mulTab.seg` (the
loop's head `.LBB507_117`, 26; `malloc`'s return, 30; the copy's start `.LBB507_122`, 55) and its walks (`mulTab_rszOk.mal`,
`.malPost`, `.fail`), the extra leaf after `malloc` (`.LBB507_132`'s test, R13 + 1 = 0) ruled out; the end is the copy's start
`CStart mulCuts`, R12 kept. A failed `malloc` goes out to `mulTab.fail` (b848, `.LRowSetAppend_690`, `mulFail_label`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- **A table's allocation leaves**: `malloc`'s call (`MalLeaf`) and the four leaves after it (`PostLeafOk`), each table's by its
own constants. -/
structure MalOk (T : Tab) : Prop where
  mal : ∀ L ∈ malL T, MalLeaf T 30 L
  post : ∀ lf ∈ malPostL T, PostLeafOk T 26 55 lf

/-- **A resize's layout**: the renamings of the registers (`RegRen`) at the setup and the reserve (`r`), and at the allocation loop,
the copy and the job (`c`); whether R12 holds the frame's word at `F + 8` from the setup on (`tls`); the directives of the setup,
the loop's head, `malloc`'s return, the copy (with its start and the job, `cc`) and the drop (ruled out). -/
structure RszLay where
  r : RegRen
  c : RegRen
  tls : Bool
  iAl : Nat
  iLp : Nat
  iRet : Nat
  cc : CopyCuts
  iDrop : Nat

/-- The `MUL`, `SET`, `DEREF` and `JUMP` tables' layout: no register renamed. -/
def mulLayR : RszLay := ⟨.id, .id, true, 17, 26, 30, mulCuts, 79⟩

/-- The `SET` table's directives as the layout's. -/
def RszLay.map (Y : RszLay) (i : Nat) : Nat :=
  if i = 17 then Y.iAl else if i = 26 then Y.iLp else if i = 55 then Y.cc.dst else if i = 203 then Y.cc.job else
  if i = 79 then Y.iDrop else i

/-- The resize's entry's leaves for `T` (`rszL`) at the layout `Y`, each with the registers that the proof reads. -/
noncomputable def rszLR (T : Tab) (Y : RszLay) : List (RegRen × Leaf) :=
  [(Y.c, (leafAt Y.map rszB.L0).only []), (Y.c, (leafAt Y.map rszB.L1).only [.rsp, .rax, .r13] Y.tls),
    (Y.c, (leafAt Y.map rszB.L2).only [.rsp, .rbp, .r13] Y.tls),
    (Y.r, ((rszB.L3.withReg .rdi (hbSym T.H)).withStop (.out T.lRsv)).only [.rsp, .rbx, .r15, .rdi] true),
    (Y.r, (leafAt Y.map rszB.L4).only [.rsp, .rbx, .r15] true)]

/-- The setup's leaf for `T` at the layout `Y`. -/
noncomputable def r72LR (Y : RszLay) : List Leaf :=
  [(leafAt Y.map r72B.L0).only [.rsp, .rbx, .r13, .r14, .r15, .rbp] Y.tls]

/-- **What the resize's proof takes of a table's code**, at the layout `Y`: its walks read through the layout's renamings
(`WalkAs`), the leaves the `SET` table's. `Tab.RszOk.as` gives it from the walks of a table with no register renamed. -/
structure RszAs [Host] (T : Tab) (Y : RszLay) : Prop where
  abiR : Y.r.Abi
  abiC : Y.c.Abi
  rsz : WalksAs .id T.seg 0 (rszS T.H) (rszLR T Y)
  r72 : WalkAs Y.r Y.c T.seg Y.iAl (rsz72S T.H) (r72LR Y)
  mal : ∃ L, WalkAs Y.c Y.c T.seg Y.iLp malS [L] ∧ MalLeaf T Y.iRet L
  malPost : ∃ Ls, WalkAs Y.c Y.c T.seg Y.iRet (malPostS T.H) Ls ∧ ∀ lf ∈ Ls, PostLeafOk T Y.iLp Y.cc.dst lf
  rsv : WalkAs Y.r Y.r T.rsv 0 frS rsvB
  rsvPost : WalkAs Y.r Y.r T.rsv 7 (rsvPostS T.H) (rsvPostL T)
  lRsv : T.rsv[0]? = some (.label T.lRsv)
  lAlloc : T.seg[Y.iAl]? = some (.label T.lAlloc)
  cb64 : T.cb < 2 ^ 64
  cbPos : 0 < T.cb

end

public section

/-- **A table's walks with no register renamed are the layout `mulLayR`'s.** -/
theorem _root_.ProverX64V3Clmul.Trace.Append.Tab.RszOk.as [Host] {T : Tab} (h : T.RszOk) (hM : MalOk T) : RszAs T mulLayR where
  abiR := RegRen.id_abi
  abiC := RegRen.id_abi
  rsz := WalksAs.only (WalkAs.of_run h.rsz) <| by
    simp only [rszL, List.map, rszLR, OnlyOf]
    exact ⟨⟨rfl, _, _, rfl⟩, ⟨rfl, _, _, rfl⟩, ⟨rfl, _, _, rfl⟩, ⟨rfl, _, _, rfl⟩, ⟨rfl, _, _, rfl⟩, trivial⟩
  r72 := WalksAs.only (WalkAs.of_run h.r72) <| by
    simp only [r72L, List.map, r72LR, OnlyOf]
    exact ⟨⟨rfl, _, _, rfl⟩, trivial⟩
  mal := ⟨_, WalkAs.of_run h.mal, hM.mal _ (List.mem_singleton_self _)⟩
  malPost := ⟨_, WalkAs.of_run h.malPost, hM.post⟩
  rsv := WalkAs.of_run h.rsv
  rsvPost := WalkAs.of_run h.rsvPost
  lRsv := h.lRsv
  lAlloc := h.lAlloc
  cb64 := h.cb64
  cbPos := h.cbPos

/-- A table's failed allocation ends at a stop, from its walk. -/
theorem _root_.ProverX64V3Clmul.Trace.Append.Tab.RszOk.failStops [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} (h : T.RszOk) {k1 : Nat} (hp1 : Placed T.fail k1) :
    FailStops Stp T := fun h1 h2 h3 h4 h5 ↦ fail_stop (Stp := Stp) h.fail rfl ⟨_, rfl, by decide⟩ h.lFail hp1 h1 h2 h3 h4 h5

end

section
variable [Host]

/-- At `.LBB507_116` (directive 17, `Y.iAl`), in the body's form: as `XR72`, at the layout `Y`. -/
@[expose] public def MR72 (Y : RszLay) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + Y.iAl) ∧ X.c0 < chunksOf X.E ∧ ∃ σ hc,
    AState rt S m0 K X σ hc X.cp0 X.c0 X.c0 st.data.dmem ∧ reg (Y.r.view st.data) .rsp = X.F ∧
    st.data.df = false ∧ reg (Y.r.view st.data) .rbx = X.sf ∧ reg (Y.r.view st.data) .r12 = BitVec.ofNat 64 X.c0 ∧
    reg (Y.r.view st.data) .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0)

end

public section

variable [Host]

/-- **To a table's allocation loop** (`.LBB507_116` to `.LBB507_117` for the `MUL` table): the buffer, past the table's
chunks, `malloc` from its GOT slot; R12 reloaded from `F + 8` (`X.tls`). -/
theorem tab_r72 {T : Tab} {Y : RszLay} (hR : RszAs T Y) {k : Nat} (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {st : MachineState}
    (h : MR72 Y k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MLoopAt Y.c Y.iLp k rt S m0 K X X.c0 st' ∧
      (Y.tls = true → reg (Y.c.view st'.data) .r12 = X.tls)) st := by
  obtain ⟨hpc, hlt, σ, hc, hs, hrsp, hdf, hrbx, hr12, hr15⟩ := h
  have hF := hy.frame
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine (Y.r.view st.data) [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi ↦ inRange_off0 hi (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨fun i hi ↦ (hs.rs.hdrOk _ (hHd i hi)).1, hy.hdrNw⟩,
      ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.got _ (by simp [runtimeSyms]) i hi
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl
      · exact frame_apart hF (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hm0 : Match env (rsz72S T.H) (Y.r.view st.data) := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg (Y.r.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg (Y.r.view st.data) .rbx = X.hb + BitVec.ofInt 64 (-(T.H : Int))
      rw [hrbx]
      exact (sf_of_hb0 hx.hbT).symm
  have hptr : env.load 1 8 8 = hc.ptr := by
    rw [eval_load (by rw [show env.base 1 = X.hb from rfl]; exact hs.vec.2), ofNat_toNat']
  refine hR.r72 hp hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
  refine .done _ ⟨⟨rfl, Nat.le_refl _, hlt, σ, hc, X.cp0, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
    hm'.df.trans hdf, ?_, ?_, hr15 ▸ hm'.regs .r15 _ rfl, ?_, ?_⟩, ?_⟩
  · refine (hm'.regs .rbx _ rfl).trans ?_
    show BinOp.apply .add .W64 (env.load 1 8 8) _ = _
    rw [hptr, add_apply]
    show hc.ptr + BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg (Y.r.view st.data) .r12)
      (BinOp.apply .mul .W64 (reg (Y.r.view st.data) .r12) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 16) = _
    rw [hr12, centry_eval]
  · refine (hm'.regs .r13 _ rfl).trans hr12
  · refine (hm'.regs .r14 _ rfl).trans ?_
    show env.load 2 0 8 = _
    rw [eval_load (by rw [show env.base 2 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']
  · exact (hm'.regs .rbp _ rfl).trans hptr
  · -- `movq 8(%rsp), %r12`: the reserve's (or the entry's) R12, `c0`, is used above, then R12 is reloaded from `F + 8`.
    intro htls
    exact (hm'.regs .r12 (.load 0 16 8) (by rw [htls]; rfl)).trans
      ((frame_load (o := 8) rfl rfl (hs.word hF (by omega) hx.wtls)).trans (ofNat_toNat' _))

end


/-- `MUL`'s leaves after `malloc`. -/
theorem mulPostLeaves : ∀ lf ∈ malPostL mulTab, PostLeafOk mulTab 26 55 lf := by
  intro lf hlf
  simp only [malPostL, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;>
    dsimp only [Leaf.withAl, Leaf.withStop, malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]
  · post_fail
  · post_next
  · post_last
  · post_dead

public section

/-- The chunk's failure exit is `.LRowSetAppend_690`. -/
theorem mulFail_label : mulTab.lFail = ".LRowSetAppend_690" ∧ mulTab.fail[0]? = some (.label ".LRowSetAppend_690") :=
  ⟨rfl, mulTab_rszOk.lFail⟩

variable [Host]

/-- The common end at the copy's start, with a chunk, is `CStart`. -/
theorem MEndAt.cstart {ρ : RegRen} {cc : CopyCuts} {k : Nat} {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {st : MachineState} (h : MEndAt ρ cc.dst k rt S m0 K X st) (hC : 0 < chunksOf X.E) :
    CStart ρ cc k rt S m0 K X st :=
  have ⟨hpc, σ, hc, cp, hs, h1, h2, h3, h4⟩ := h
  ⟨hpc, hC, σ, hc, cp, hs, h1, h2, h3, h4⟩

omit [Host] in
/-- `MUL`'s allocation leaves. -/
theorem mulMalOk : MalOk mulTab := ⟨fun L hL ↦ by rw [List.mem_singleton.mp hL]; decide +kernel, mulPostLeaves⟩

/-- **A table's allocation loop**, from chunk `j`: the chunks allocated, at the copy's start, R12 kept; or a stop. -/
theorem tab_mal_loop {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {Y : RszLay} (hR : RszAs T Y) (hfail : FailStops Stp T) {k : Nat} (hp : Placed T.seg k)
    {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {j : Nat} {st : MachineState}
    (h : MLoopAt Y.c Y.iLp k rt S m0 K X j st) {w : BitVec 64} (hw : reg (Y.c.view st.data) .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ (MEndAt Y.c Y.cc.dst k rt S m0 K X st' ∧ reg (Y.c.view st'.data) .r12 = w) ∨
      Stp st') st :=
  have ⟨_, w1, l1⟩ := hR.mal
  have ⟨_, w2, l2⟩ := hR.malPost
  mal_loopR (Stp := Stp) hR.abiC hp w1 l1 w2 l2 hfail hR.cb64 hR.cbPos hmal hy hx _ j rfl st h hw

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_r72
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_mal_loop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulMalOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulFail_label
