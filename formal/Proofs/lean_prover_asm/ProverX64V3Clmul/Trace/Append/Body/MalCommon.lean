module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.Resize
public import ProverX64V3Clmul.Trace.Append.Body.Ren
public import ProverX64V3Clmul.Trace.Append.States
public import ProverX64V3Clmul.Trace.Append.Resize
public import ProverX64V3Clmul.Trace.Append.Leaves
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac
import ProverAsm.Runtime.X64.AllocStop

/-!
# A chunk's allocation in a table's resize, in the body's form, once for every table (x86-64)

`mal_step_gen`: from the allocation loop's head (`MLoopAt i0`), the table `T`'s code calls `malloc(T.cb)` through R14 (back at
`i1`), writes chunk `j`'s `Vec` `{2^14, p, 0}` and goes to the next chunk (`i0`) or, after the last, stores the header's length
and goes to `iL` (`MEndAt iL`); or `malloc` fails and the code reaches `T.fail` and a stop. The state is the body's `AState`, with
`malloc`'s `Allocated` post threaded by `AState.malloc`, the new chunk's `new` and `sep` (`AState.sep_step`).

What differs between the tables is a hypothesis: the code `T.seg`, its directives `i0`, `i1`, `iL`, the call's walk and leaf
(`MalLeaf`), the walk after `malloc` and its leaves' kinds (`PostLeafOk`: the failure, the next chunk, the last, or a leaf whose
condition `R13 + 1 = 0` cannot hold), the failure's walk and label. `mal_loop_gen` is the loop, by the chunks left.

The registers are read through a renaming `ρ` (`Ren.lean`): `mal_stepR` and `mal_loopR` take the walks read so (`WalkAs`), for the
`KECCAK` table; `mal_step_gen` and `mal_loop_gen` are they with no register renamed.

R12 IS KEPT. Both take R12 `w` at the head and give R12 `w` at the next head and at the end: the walks do not write R12 (`MalLeaf`,
`PostLeafOk`) and `malloc` keeps it (callee-saved, `Saved`). `w` is what the table's setup leaves in R12. In the `MUL` table's
path it is not the reserve's: the reserve's return writes R12 (`c0`), and the setup at `.LBB507_116` uses it, then reloads R12
from `F + 8` (`movq 8(%rsp), %r12`) before the loop's head `.LBB507_117`. So `MUL`'s `w` is the frame's word at `F + 8`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

section
variable [Host]

/-- The allocation loop's head at directive `i0`, `j` chunks: RBX past chunk `j`'s capacity, R13 `j`, R15 the chunks to go, R14
`malloc`, RBP the buffer. -/
@[expose] public def MLoopAt (ρ : RegRen) (i0 k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + i0) ∧ X.c0 ≤ j ∧ j < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp j X.c0 st.data.dmem ∧ reg (ρ.view st.data) .rsp = X.F ∧ st.data.df = false ∧
    reg (ρ.view st.data) .rbx = centry hc.ptr j + 16#64 ∧
    reg (ρ.view st.data) .r13 = BitVec.ofNat 64 j ∧ reg (ρ.view st.data) .r15 = BitVec.ofNat 64 (chunksOf X.E - j) ∧
    reg (ρ.view st.data) .r14 = (Kraken.label! "malloc").toBitVec ∧ reg (ρ.view st.data) .rbp = hc.ptr

/-- The chunks allocated, at directive `iL`: `end`'s chunks, the header's length theirs; RBP the buffer, R13 the chunks. -/
@[expose] public def MEndAt (ρ : RegRen) (iL k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + iL) ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg (ρ.view st.data) .rsp = X.F ∧
    st.data.df = false ∧ reg (ρ.view st.data) .rbp = hc.ptr ∧ reg (ρ.view st.data) .r13 = BitVec.ofNat 64 (chunksOf X.E)

end

@[expose] public section

/-- `malloc` returned `0`. -/
def mAcond : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The chunk was the last: R15 less one is `0`. -/
def mBcond : SBool := .cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)

/-- R13 plus one is `0`. -/
def mDcond : SBool := .cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.reg .r13) (.lit 1))
  (.bin .add .W64 (.reg .r13) (.lit 1))) (.lit 0)

/-- A stop at a directive. -/
def isAtStop : Stop → Bool
  | .at _ => true
  | _ => false

/-- **The call's leaf**: `malloc` through R14 with RDI the chunk's bytes, back at `i1`; only the return address pushed; RBX, RBP,
R12, R13, R15 kept. -/
abbrev MalLeaf (T : Tab) (i1 : Nat) (L : Leaf) : Prop :=
  L.stop = .call "malloc" i1 ∧ L.S.reg .rsp = some (.ptr 0 0) ∧ L.S.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesIn [0] L.S = true ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], L.S.reg r = some (.reg r)) ∧
    L.S.reg .rdi = some (.lit T.cb) ∧ L.S.reg .r14 = some (.label "malloc")

/-- **A leaf after `malloc`**: the failure (out to `T.lFail`); the next chunk (to `i0`); the last (to `iL`, the length stored); or a
leaf whose condition `R13 + 1 ≠ 0` is false. Each with its writes: chunk `j`'s `Vec` in region 1, the length in region 2; R12
kept. -/
abbrev PostLeafOk (T : Tab) (i0 iL : Nat) (lf : Leaf) : Prop :=
  (lf.stop = .out T.lFail ∧ (mAcond, true) ∈ lf.conds ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
  (lf.stop = .at i0 ∧ (SBool.not mBcond, true) ∈ lf.conds ∧ (mAcond, false) ∈ lf.conds ∧
    writesIn [1, 2] lf.S = true ∧
    (∀ i < 8, findWrite 1 (0 + i) lf.S.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) lf.S.mem = some (.reg .rax, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 i lf.S.mem = none) ∧
    lf.S.reg .rsp = some (.ptr 0 8) ∧ lf.S.reg .r14 = some (.label "malloc") ∧ lf.S.reg .rbp = some (.reg .rbp) ∧
    lf.S.reg .rbx = some (.bin .add .W64 (.lit 24) (.reg .rbx)) ∧
    lf.S.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    lf.S.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧ lf.S.reg .r12 = some (.reg .r12)) ∨
  (lf.stop = .at iL ∧ (SBool.not mBcond, false) ∈ lf.conds ∧ (mAcond, false) ∈ lf.conds ∧
    writesIn [1, 2] lf.S = true ∧
    (∀ i < 8, findWrite 1 (0 + i) lf.S.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) lf.S.mem = some (.reg .rax, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 (0 + i) lf.S.mem = some (.bin .add .W64 (.reg .r13) (.lit 1), i)) ∧
    lf.S.reg .rsp = some (.ptr 0 8) ∧ lf.S.reg .r14 = some (.label "malloc") ∧ lf.S.reg .rbp = some (.reg .rbp) ∧
    lf.S.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧ lf.S.reg .r12 = some (.reg .r12)) ∨
  ((SBool.not mDcond, false) ∈ lf.conds ∧ isAtStop lf.stop = true)

end

/-- The four kinds of `PostLeafOk`, for a concrete leaf. -/
scoped macro "post_fail" : tactic => `(tactic| exact .inl ⟨rfl, by simp [mAcond], by decide +kernel⟩)
scoped macro "post_next" : tactic => `(tactic| exact .inr (.inl ⟨rfl, by simp [mAcond, mBcond], by simp [mAcond, mBcond],
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩))
scoped macro "post_last" : tactic => `(tactic| exact .inr (.inr (.inl ⟨rfl, by simp [mAcond, mBcond], by simp [mAcond, mBcond],
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)))
scoped macro "post_dead" : tactic => `(tactic| exact .inr (.inr (.inr ⟨by simp [mDcond], rfl⟩)))

public section

variable [Host]

/-- **A table's failed allocation ends at a stop**: from `T.lFail`, RSP the frame. -/
@[expose] def FailStops (Stp : MachineState → Prop) (T : Tab) : Prop :=
  ∀ {F : BitVec 64} {st : MachineState}, st.pc = Kraken.label! T.lFail → reg st.data .rsp = F →
    Mapped st.data.dmem (F - 8#64) 176 → NoWrap (F - 8#64) 176 → Host.refuses → Eventually (step1 Host.exe) Stp st

/-- **A step of a table's allocation loop**, the registers read through `ρ`: `malloc(T.cb)`, chunk `j`'s `Vec` written, to the next chunk or, after the last, the
length stored and on to `iL`, R12 kept; or, the allocation failing, a stop. -/
theorem mal_stepR {Stp : MachineState → Prop} [AllocEnds Stp] {ρ : RegRen} (hρ : ρ.Abi) {T : Tab} {i0 i1 iL k : Nat} {L : Leaf} {Ls : List Leaf}
    (hp : Placed T.seg k) (hmw : WalkAs ρ ρ T.seg i0 malS [L]) (hL : MalLeaf T i1 L)
    (hpw : WalkAs ρ ρ T.seg i1 (malPostS T.H) Ls)
    (hLs : ∀ lf ∈ Ls, PostLeafOk T i0 iL lf) (hfail : FailStops Stp T)
    (hcb64 : T.cb < 2 ^ 64) (hcbPos : 0 < T.cb) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {j : Nat} {st : MachineState}
    (h : MLoopAt ρ i0 k rt S m0 K X j st) {w : BitVec 64} (hw : reg (ρ.view st.data) .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ ((if j + 1 = chunksOf X.E then MEndAt ρ iL k rt S m0 K X st'
      else MLoopAt ρ i0 k rt S m0 K X (j + 1) st') ∧ reg (ρ.view st'.data) .r12 = w) ∨ Stp st') st := by
  obtain ⟨hpc, hj0, hjC, σ, hc, cp, hs, hrsp, hdf, hrbx, hr13, hr15, hr14, hrbp⟩ := h
  obtain ⟨hLstop, hLrsp, hLmem, hLwi, hLregs, hLrdi, hLr14⟩ := hL
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hcC := hs.capC
  have hcap := hs.cap63
  have hcne : hc.cap ≠ 0 := cap_ne (show j < hc.cap.toNat by omega)
  have hC64 : C < 2 ^ 64 := by have := hc.cap.isLt; omega
  -- The call of `malloc` through R14.
  let env : Env := Env.ofMachine (ρ.view st.data) [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + i1)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env malS (ρ.view st.data) := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hr14, trivial⟩ trivial trivial trivial
    show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine hmw hp hwf.toWFRo ⟨by show L.stop.RetOk env k; rw [hLstop]; rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hst1⟩
  rw [hLstop] at hst1
  obtain ⟨hpc1, hret1⟩ := hst1
  rw [ρ.view_retOf] at hret1
  have hpc1' : pc1 = Kraken.label! "malloc" := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 :=
    (ρ.view_rsp _).symm.trans ((hm1.regs .rsp (.ptr 0 0) hLrsp).trans (add_ofInt_zero _))
  have hdf1 : d1.df = false := hm1.df.trans hdf
  -- The push wrote the return slot only.
  have hd1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = st.data.dmem.get? q :=
    push_only hF hm1 hwf rfl hLmem hLwi
  have hs1 : AState rt S m0 K X σ hc cp _ _ d1.dmem := hs.of_low hy (hm1.kept hwf) hd1
  have hk1 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg (ρ.view d1) r = reg (ρ.view st.data) r := fun r hr ↦
    hm1.regs r (.reg r) (hLregs r hr)
  have hrdi : (reg d1 .rdi).toNat = X.cb := by
    have e : reg d1 .rdi = BitVec.ofNat 64 T.cb :=
      (hρ.view_reg d1 (r := .rdi) rfl).symm.trans (hm1.regs .rdi (.lit T.cb) hLrdi)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb64, hx.cbT]
  refine Eventually.bind (hmal σ d1 ⟨hs1.rs.rtPre hy hrsp1, by rw [hrdi, hx.cbT]; exact hcbPos, (.of_push hy.frame.al hrsp1 hdf1)⟩)
    fun st2 ⟨hpc2, hrsp2, ⟨σ', ha⟩, hdf2⟩ ↦ ?_
  have hsv := ha.1.1
  obtain ⟨hs2, hnew⟩ := hs1.malloc hy hrsp1 ha
  rw [hrdi] at hnew
  have hal : reg st2.data .rax ≠ 0 → MallocAligned X.cb (reg st2.data .rax) := fun h0 ↦ by
    rcases ha.2.1 with ⟨e, -⟩ | ⟨-, -, hal, -⟩
    · exact absurd e h0
    · rwa [hrdi] at hal
  have hcau : reg st2.data .rax = 0 → Host.refuses := fun h0 ↦ ProverAsm.Runtime.cause_of_null ha.2.1 h0
  have hrsp2' : reg (ρ.view st2.data) .rsp = X.F := by
    rw [ρ.view_rsp]
    show rspOf st2.data = X.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hk2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg (ρ.view st2.data) r = reg (ρ.view st.data) r :=
    fun r hr ↦ (hρ.view_saved hsv.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk1 r hr)
  have hr14' : reg (ρ.view st2.data) .r14 = (Kraken.label! "malloc").toBitVec :=
    (hρ.view_saved hsv.1 (r := .r14) rfl).trans (hm1.regs .r14 (.label "malloc") hLr14)
  have hpc2' : st2.pc = Host.addrOf (k + i1) := hpc2.trans hret1
  rw [← hρ.view_reg st2.data (r := .rax) rfl] at hnew hal hcau
  set p := reg (ρ.view st2.data) .rax with hpdef
  -- After `malloc`: chunk `j`'s `Vec` and the chunks' length.
  obtain ⟨hbl, hbm, hbnw⟩ := buf_live hs2.live hcne
  have hEin : ∀ i < 24, InRegions (hc.block 24) (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    centry_inBlock (by omega) hi hcap
  have hEl : ∀ i < 24, InLive σ' (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    inLive_of_block hs2.live (hEin i hi)
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have hLh : ∀ i < 8, hdr X.hb (X.hb + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [e80]; exact hHd (by omega)
  have hEnw : NoWrap (centry hc.ptr j) 24 := by
    have := centry_toNat (show j < hc.cap.toNat by omega) hbnw
    unfold NoWrap at hbnw ⊢
    omega
  have hLnw : NoWrap (X.hb + 16#64) 8 := by
    have h := hy.hdrNw
    unfold NoWrap at h ⊢
    rw [e80, toNat_add_ofNat _ _ (by omega)]
    omega
  let env2 : Env := Env.ofMachine (ρ.view st2.data)
    [(X.F - 8#64, 176), (centry hc.ptr j, 24), (X.hb + 16#64, 8)]
  have hfm2 : Mapped st2.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs2.rs.lowOk _ (frame_low hF hi)).1
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨hfm2, hF.noWrap⟩,
      ⟨fun i hi ↦ (hEl i hi).mapped hs2.rs.rt.2.1, hEnw⟩,
      ⟨fun i hi ↦ (hs2.rs.hdrOk _ (hLh i hi)).1, hLnw⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact frame_apart hF (by simp) fun i hi hl ↦ (hs2.rs.lowOk _ hl).2.2 (hEl i hi)
      · exact frame_apart hF (by simp) fun i hi hl ↦ hy.hdrLow _ (hLh i hi) hl
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      refine apart_of_not_inRange (by simp) (by simp) fun i hi hin ↦ ?_
      refine (hs2.rs.hdrOk _ (hLh i hi)).2.2 ?_
      rw [addr_of_sub (centry hc.ptr j) (X.hb + 16#64 + BitVec.ofNat 64 i)]
      exact hEl _ hin
  have hb1 : env2.regions[1]? = some (centry hc.ptr j, 24) := rfl
  have hb2 : env2.regions[2]? = some (X.hb + 16#64, 8) := rfl
  have hm2 : Match env2 (malPostS T.H) (ρ.view st2.data) := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg (ρ.view st2.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp2', fb_add8]
    · exact hr14'
    · show reg (ρ.view st2.data) .rbx = centry hc.ptr j + BitVec.ofInt 64 16
      rw [hk2 .rbx (by simp), hrbx]
      rfl
    · show env2.load 0 88 8 = X.hb + 16#64 + BitVec.ofInt 64 (-((T.H + 16 : Nat) : Int))
      rw [frame_load (o := 80) rfl rfl (hs2.word hF (by omega) hx.wsf), ofNat_toNat']
      exact (sf_of_hb hx.hbT 16).symm
  have hr13' : reg (ρ.view st2.data) .r13 = BitVec.ofNat 64 j := (hk2 .r13 (by simp)).trans hr13
  have hr15' : reg (ρ.view st2.data) .r15 = BitVec.ofNat 64 (C - j) := (hk2 .r15 (by simp)).trans hr15
  have hr12' : reg (ρ.view st2.data) .r12 = w := (hk2 .r12 (by simp)).trans hw
  have hA : mAcond.eval env2 =
      decide (p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = _
    rw [and_self_apply, eq_zero_apply]
  have hB : mBcond.eval env2 =
      decide (j + 1 = C) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg (ρ.view st2.data) .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hr15', sub_ofNat_apply (by omega) (by omega), eq_apply (by omega) (by decide)]
    simp only [decide_eq_decide]
    omega
  have hD : mDcond.eval env2 = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .add .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 1))
      (BinOp.apply .add .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
    rw [hr13', add_ofNat_apply, and_self_apply, eq_apply (by omega) (by decide)]
    simp
  -- The state after the walk: chunk `j` written, the length `len'`.
  let cp' : Nat → BitVec 64 := fun c ↦ if c = j then p else cp c
  have post : ∀ {S' : SState} {d : MachineData} {len' : Nat}, Match env2 S' d →
      writesIn [1, 2] S' = true → (p ≠ 0) →
      (∀ i < 8, findWrite 1 (0 + i) S'.mem = some (.lit 16384, i)) →
      (∀ i < 8, findWrite 1 (8 + i) S'.mem = some (.reg .rax, i)) →
      (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (.lit 0, i)) →
      WordAt d.dmem (X.hb + 16#64) 8 len' →
      AState rt S m0 K X σ' hc cp' (j + 1) len' d.dmem := by
    intro S' d len' hm hwi hp0 hw0 hw8 hw16 hlen
    obtain ⟨hpl, hpn⟩ := hnew hp0
    have hag : ∀ q, ¬ InRange (centry hc.ptr j) 24 q → ¬ InRange (X.hb + 16#64) 8 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      get?_of_unwritten hm hwf2.toWFRo hwi fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · cases hb; exact h1 hin
        · cases hb; exact h2 hin
    have hnE : ∀ q, ¬ InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q := fun q hq hin ↦ by
      rw [addr_of_sub (centry hc.ptr j) q] at hq
      exact hq (hEl _ hin)
    have hnL : ∀ q, ¬ hdr X.hb q → ¬ InRange (X.hb + 16#64) 8 q := fun q hq hin ↦ by
      rw [addr_of_sub (X.hb + 16#64) q] at hq
      exact hq (hLh _ hin)
    have hagL : ∀ q, InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      hag q h2 (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h1)
    have hwE : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) S'.mem = some (v, i)) →
        WordAt d.dmem (centry hc.ptr j + BitVec.ofNat 64 o) 8 (v.eval env2).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm.bytesAt_write hb1 ho hw)
    -- Another chunk's word, kept.
    have hcw : ∀ {c o v : Nat}, c < j → o + 8 ≤ 24 →
        WordAt st2.data.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v →
        WordAt d.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v := fun hcj ho hw ↦
      hw.of_agree fun i hi ↦ by
        rw [add_ofNat_add_ofNat]
        exact hagL _ (inLive_of_block hs2.live (centry_inBlock (by omega) (by omega) hcap))
          (centry_apart (N := hc.cap.toNat) (by omega) (by omega) (by omega) (by omega) hbnw)
    have hkept : Kept st2.data.dmem d.dmem := hm.kept hwf2
    have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
    refine ⟨hs2.rs.of_agree hy hkept fun q _ hh hl ↦ hag q (hnE q hl) (hnL q hh),
      fun q hq ↦ ?_, ⟨?_, ?_⟩, hlen, hs2.capC, by omega, hs2.cap63,
      fun b hb ↦ ⟨(hs2.live b hb).1, fun i hi ↦ hkept _ ((hs2.live b hb).2.1 i hi), (hs2.live b hb).2.2⟩,
      fun c hc0 ↦ ?_, fun c hcj ↦ ?_, fun c h0 hcj ↦ ?_, fun c hcj ↦ ?_, fun q h1 h2 ↦ ?_,
      fun c h0 hcj q hq hl ↦ ?_, hs2.blk, hs2.ownR, hs2.growR,
      fun q hq ↦ (hag q (fun hin ↦ by
        rw [addr_of_sub (centry hc.ptr j) q] at hq
        exact hq (.inr (.inr (hs2.buf_w (hEin _ hin))))) (hnL q fun hh ↦ hq (.inr (.inl hh)))).trans
        (hs2.same q hq), fun c hc' q hq ↦ ?_, fun c hc0 hcE i hi ↦ ?_,
      fun q hn hm ↦ hkept q (hs2.kept q hn hm), hs2.threads, hs2.bufAl, fun c h0 hcj ↦ ?_⟩
    · have hl := low_of_frame hF (frame_of_inRange hF hq)
      have h3 := (hs2.rs.lowOk q hl).2.2
      rw [hag q (hnE q h3) (hnL q fun hh ↦ hy.hdrLow q hh hl)]
      exact hs2.frame q hq
    · refine hs2.vec.1.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + BitVec.ofNat 64 i) := by
        simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega),
        toNat_add_ofNat (X.hb) i (by omega)] at hin
      omega
    · refine hs2.vec.2.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + 8#64 + BitVec.ofNat 64 i) := by rw [e8]; exact hHd (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega), e8,
        add_ofNat_add_ofNat, toNat_add_ofNat (X.hb) (8 + i) (by omega)] at hin
      omega
    · have hne : c ≠ j := by omega
      simp only [cp', hne, ↓reduceIte]
      exact hs2.old c hc0
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        have := hwE (o := 8) (by omega) hw8
        rwa [← e8] at this
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        rw [e8]
        exact hcw (by omega) (by omega) (by rw [← e8]; exact hs2.ptrs c (by omega))
    · by_cases hcj' : c = j
      · subst hcj'
        refine ⟨?_, ?_⟩
        · have := hwE (o := 0) (by omega) hw0
          rwa [add_ofNat_zero] at this
        · have := hwE (o := 16) (by omega) hw16
          rwa [← e16] at this
      · obtain ⟨h1, h2⟩ := hs2.fresh c h0 (by omega)
        refine ⟨?_, ?_⟩
        · rw [← add_ofNat_zero (centry hc.ptr c)]
          exact hcw (by omega) (by omega) (by rw [add_ofNat_zero]; exact h1)
        · rw [e16]
          exact hcw (by omega) (by omega) (by rw [← e16]; exact h2)
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        exact hpl
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        exact hs2.chunks c (by omega)
    · obtain ⟨h3, h4, h5⟩ := hs2.fixed q h1 h2
      refine ⟨h3, h4, ?_⟩
      rw [← h5]
      refine hag q (fun hin ↦ h4 ?_) (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h3)
      rw [addr_of_sub (centry hc.ptr j) q]
      exact hEin _ hin
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte] at hq
        by_contra hb
        have := hpn (q - p).toNat hq
        rw [← addr_of_sub p q] at this
        exact this.2.2.2 (hs1.fixed q hl hb).1
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte] at hq
        exact hs2.new c h0 (by omega) q hq hl
    · exact AState.sep_step hs1 hs2 hpn hc' hq
    · exact (hagL _ (inLive_of_block hs2.live (centry_inBlock (by omega) hi hcap))
        (centry_apart (N := hc.cap.toNat) (by omega) (by omega) (by omega) hi hbnw)).trans
        (hs2.ents c hc0 hcE i hi)
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        exact ⟨hp0, hal hp0⟩
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        exact hs2.newAl c h0 (by omega)
  have hregs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .r14 = some (.label "malloc") → S'.reg .rbp = some (.reg .rbp) →
      reg d .rsp = X.F ∧ reg d .r14 = (Kraken.label! "malloc").toBitVec ∧ reg d .rbp = hc.ptr :=
    fun hm h1 h2 h3 ↦
    ⟨(hm.regs .rsp _ h1).trans (fb_add8 X.F), (hm.regs .r14 _ h2),
      (hm.regs .rbp _ h3).trans ((hk2 .rbp (by simp)).trans hrbp)⟩
  refine hpw.cases hp hwf2.toWFRo (fun lf hlf ↦ ?_) hpc2' hm2 fun lf hlf st3 hH ↦ ?_
  · rcases hLs lf hlf with h | h | h | ⟨-, h⟩
    · rw [h.1]; trivial
    · rw [h.1]; trivial
    · rw [h.1]; trivial
    · revert h
      cases lf.stop <;> simp [isAtStop, Stop.RetOk]
  obtain ⟨hm3, hcs, hst3⟩ := hH
  rcases hLs lf hlf with ⟨hstop, hc0, hrsp3⟩ |
    ⟨hstop, hb, ha, hw1, hw0, hw8, hw16, hn, hs3, hs14, hsbp, hsbx, hs13, hs15, hs12⟩ |
    ⟨hstop, hb, ha, hw1, hw0, hw8, hw16, hwl, hs3, hs14, hsbp, hs13, hs12⟩ | ⟨hd, -⟩
  · -- `malloc` failed.
    rw [hstop] at hst3
    have hc1 := mem_of_allOf hcs hc0
    simp only at hc1
    rw [hA] at hc1
    have h0 : p = 0 := by simpa using hc1
    exact Eventually.mono (hfail hst3 ((ρ.view_rsp _).symm.trans ((hm3.regs .rsp _ hrsp3).trans (fb_add8 X.F)))
      (fun i hi ↦ hm3.kept hwf2 _ (hfm2 i hi)) hF.noWrap (hcau h0)) fun _ h ↦ .inr h
  · -- The next chunk.
    rw [hstop] at hst3
    have hc1 := mem_of_allOf hcs hb
    have hc2 := mem_of_allOf hcs ha
    simp only at hc1 hc2
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc1
    rw [hA] at hc2
    have hne : ¬ j + 1 = C := by simpa using hc1
    have hp0 : p ≠ 0 := by simpa using hc2
    have hlen : WordAt st3.data.dmem (X.hb + 16#64) 8 X.c0 :=
      hs2.len.of_agree fun i hi ↦ by
        have := hm3.mem 2 _ 8 hb2 i hi
        unfold memByte at this
        rw [plain_mem, hn i hi] at this
        exact this
    obtain ⟨g1, g2, g3⟩ := hregs hm3 hs3 hs14 hsbp
    refine .done _ (.inl ⟨?_, (hm3.regs .r12 _ hs12).trans hr12'⟩)
    simp only [hne, ↓reduceIte]
    refine ⟨hst3, by omega, by omega, σ', hc, cp', post (d := ρ.view st3.data) hm3 hw1 hp0 hw0 hw8 hw16 hlen, g1, hm3.df.trans hdf2,
      ?_, ?_, ?_, g2, g3⟩
    · refine (hm3.regs .rbx _ hsbx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg (ρ.view st2.data) .rbx) = _
      rw [hk2 .rbx (by simp), hrbx, centry_succ]
    · refine (hm3.regs .r13 _ hs13).trans ?_
      show BinOp.apply .add .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 1) = _
      rw [hr13', add_ofNat_apply]
    · refine (hm3.regs .r15 _ hs15).trans ?_
      show BinOp.apply .sub .W64 (reg (ρ.view st2.data) .r15) (BitVec.ofNat 64 1) = _
      rw [hr15', sub_ofNat_apply (by omega) (by omega), Nat.sub_sub]
  · -- The last chunk: the length stored.
    rw [hstop] at hst3
    have hc2 := mem_of_allOf hcs hb
    have hc3 := mem_of_allOf hcs ha
    simp only at hc2 hc3
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc2
    rw [hA] at hc3
    have hlast : j + 1 = C := by simpa using hc2
    have hp0 : p ≠ 0 := by simpa using hc3
    have hlen : WordAt st3.data.dmem (X.hb + 16#64) 8 C := by
      have := wordAt_of_bytesAt (hm3.bytesAt_write hb2 (o := 0)
        (v := .bin .add .W64 (.reg .r13) (.lit 1)) (by omega) hwl)
      rw [add_ofNat_zero, ρ.view_dmem] at this
      convert this using 1
      show C = (BinOp.apply .add .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 1)).toNat
      rw [hr13', add_ofNat_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨g1, -, g3⟩ := hregs hm3 hs3 hs14 hsbp
    refine .done _ (.inl ⟨?_, (hm3.regs .r12 _ hs12).trans hr12'⟩)
    simp only [hlast, ↓reduceIte]
    have hst := post (d := ρ.view st3.data) hm3 hw1 hp0 hw0 hw8 hw16 hlen
    rw [hlast] at hst
    refine ⟨hst3, σ', hc, cp', hst, g1, hm3.df.trans hdf2, g3, ?_⟩
    refine (hm3.regs .r13 _ hs13).trans ?_
    show BinOp.apply .add .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 1) = _
    rw [hr13', add_ofNat_apply, hlast]
  · -- R13 wrapping to `0`: ruled out.
    have hc := mem_of_allOf hcs hd
    simp only at hc
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hD] at hc
    exact absurd hc (by decide)

/-- **The allocation loop**, from chunk `j`, R12 `w`: the chunks allocated, at `iL`, R12 `w`; or a stop. -/
theorem mal_loopR {Stp : MachineState → Prop} [AllocEnds Stp] {ρ : RegRen} (hρ : ρ.Abi) {T : Tab} {i0 i1 iL k : Nat} {L : Leaf} {Ls : List Leaf}
    (hp : Placed T.seg k) (hmw : WalkAs ρ ρ T.seg i0 malS [L]) (hL : MalLeaf T i1 L)
    (hpw : WalkAs ρ ρ T.seg i1 (malPostS T.H) Ls)
    (hLs : ∀ lf ∈ Ls, PostLeafOk T i0 iL lf) (hfail : FailStops Stp T)
    (hcb64 : T.cb < 2 ^ 64) (hcbPos : 0 < T.cb) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) :
    ∀ n j, chunksOf X.E - j = n → ∀ st, MLoopAt ρ i0 k rt S m0 K X j st → ∀ {w : BitVec 64}, reg (ρ.view st.data) .r12 = w →
      Eventually (step1 Host.exe) (fun st' ↦ (MEndAt ρ iL k rt S m0 K X st' ∧ reg (ρ.view st'.data) .r12 = w) ∨ Stp st') st := by
  intro n
  induction n with
  | zero => intro j hj st h; exact absurd h.2.2.1 (by omega)
  | succ n ih =>
    intro j hj st h w hw
    refine Eventually.bind (mal_stepR (Stp := Stp) hρ hp hmw hL hpw hLs hfail hcb64 hcbPos hmal hy hx h hw) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, hw1⟩ | h1
    · by_cases hl : j + 1 = chunksOf X.E
      · simp only [hl, ↓reduceIte] at h1
        exact .done _ (.inl ⟨h1, hw1⟩)
      · simp only [hl, ↓reduceIte] at h1
        exact ih (j + 1) (by omega) st1 h1 hw1
    · exact .done _ (.inr h1)

/-- `mal_stepR`, no register renamed, from the walks. -/
theorem mal_step_gen {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {i0 i1 iL k k1 : Nat} {cuts : List Nat} {L : Leaf} {Ls : List Leaf}
    (hp : Placed T.seg k) (hp1 : Placed T.fail k1)
    (hmw : run T.seg (jumpTable T.seg) cuts i0 malS = some [L]) (hL : MalLeaf T i1 L)
    (hpw : run T.seg (jumpTable T.seg) cuts i1 (malPostS T.H) = some Ls)
    (hLs : ∀ lf ∈ Ls, PostLeafOk T i0 iL lf)
    (hfw : run T.fail (jumpTable T.fail) [] 0 frS = some (failL T)) (hfl : T.fail[0]? = some (.label T.lFail))
    (hcb64 : T.cb < 2 ^ 64) (hcbPos : 0 < T.cb) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {j : Nat} {st : MachineState}
    (h : MLoopAt .id i0 k rt S m0 K X j st) {w : BitVec 64} (hw : reg st.data .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ ((if j + 1 = chunksOf X.E then MEndAt .id iL k rt S m0 K X st'
      else MLoopAt .id i0 k rt S m0 K X (j + 1) st') ∧ reg st'.data .r12 = w) ∨ Stp st') st :=
  mal_stepR (Stp := Stp) RegRen.id_abi hp (WalkAs.of_run hmw) hL (WalkAs.of_run hpw) hLs (fun h1 h2 h3 h4 h5 ↦ fail_stop (Stp := Stp) hfw rfl ⟨_, rfl, by decide⟩ hfl hp1 h1 h2 h3 h4 h5) hcb64 hcbPos
    hmal hy hx h hw

/-- `mal_loopR`, no register renamed, from the walks. -/
theorem mal_loop_gen {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {i0 i1 iL k k1 : Nat} {cuts : List Nat} {L : Leaf} {Ls : List Leaf}
    (hp : Placed T.seg k) (hp1 : Placed T.fail k1)
    (hmw : run T.seg (jumpTable T.seg) cuts i0 malS = some [L]) (hL : MalLeaf T i1 L)
    (hpw : run T.seg (jumpTable T.seg) cuts i1 (malPostS T.H) = some Ls)
    (hLs : ∀ lf ∈ Ls, PostLeafOk T i0 iL lf)
    (hfw : run T.fail (jumpTable T.fail) [] 0 frS = some (failL T)) (hfl : T.fail[0]? = some (.label T.lFail))
    (hcb64 : T.cb < 2 ^ 64) (hcbPos : 0 < T.cb) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) :
    ∀ n j, chunksOf X.E - j = n → ∀ st, MLoopAt .id i0 k rt S m0 K X j st → ∀ {w : BitVec 64}, reg st.data .r12 = w →
      Eventually (step1 Host.exe) (fun st' ↦ (MEndAt .id iL k rt S m0 K X st' ∧ reg st'.data .r12 = w) ∨ Stp st') st :=
  mal_loopR (Stp := Stp) RegRen.id_abi hp (WalkAs.of_run hmw) hL (WalkAs.of_run hpw) hLs (fun h1 h2 h3 h4 h5 ↦ fail_stop (Stp := Stp) hfw rfl ⟨_, rfl, by decide⟩ hfl hp1 h1 h2 h3 h4 h5) hcb64 hcbPos
    hmal hy hx

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mal_step_gen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mal_loop_gen
