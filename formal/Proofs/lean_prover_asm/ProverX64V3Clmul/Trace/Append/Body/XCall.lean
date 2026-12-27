module

public import ProverX64V3Clmul.Trace.Append.Body.XWake
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWake
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# `drain`'s call in the `XOR` table's publication, and what the pool's contract asks there (x86-64)

`append_xcall`: from `drain`'s call (`AtXDrain`, `.LBB507_50`, block 56), `RowSet::append` puts the pool `C.p` in RDI and
`IN_TASK`'s address (the frame's word at `F + 8`) in RBX, and calls `parallel::drain`: at its entry (`AtXDrainEntry`) RSP is
`F - 8`, the return address (block 57) at RSP, memory changed only there.

THE POOL'S CONTRACT IS NOT ENTERED HERE. `DrainSpecMachine`'s conclusion starts at `o`, the instruction that opens the dispatch
(`QuietOpen.shut` and `opens`: the store of `0` to `Pool::entry`), which is `movq $0, 256(%r13)`, directive 8 of block 54, inside
the window (`append_xwin`). The machine at `drain`'s entry is the contract's SEQUENTIAL VIEW `m` of the call, not its entry.
`XDrainPre` proves the contract's premises on that view that our state gives.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `drain`'s call (block 56) and its return (block 57). -/
def xcallSeg : List Directive := b56 ++ b57

theorem xcallSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xcallSeg (K + b56Offset) :=
  Placed.infix hp (isInfixAt_append_of' b56_in_code b56_next b57_in_code)
    (append_ne_nil (ne_nil_of_length b56_length (by decide)))

/-- The return of `drain` is block 57's first directive. -/
theorem xret_eq : b56Offset + 5 = b57Offset := rfl

/-- The call's start: region 0 the frame (RSP its `8`). -/
def xcallS : SState := initRo [] [176] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

-- `drain`'s call.
sym_walk wXCall := run xcallSeg (jumpTable xcallSeg) [] 0 xcallS

@[expose] public section

section
variable [Host]

/-- **At `drain`'s entry** (the pool's contract's sequential view of the call): the state at the lock (`XHead` at `mL`), the
window (`XWin` to `mW`), the workers woken (`XWoken` to `md0`, the machine at the call), and from `md0` only the return slot
at `F - 8` written; RSP `F - 8`, the return address block 57, RDI the pool, R13 the pool, RBP `0`, the direction flag clear,
RBX the frame's word at `F + 8` at the call (`movq 8(%rsp), %rbx`). -/
def AtXDrainEntry (K0 : Nat) (rt : Runtime) (S Sw : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL mW md0 : MachineData, st.pc = Kraken.label! drainLabel ∧
    retOf st.data = Host.addrOf (K0 + b57Offset) ∧ 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW ∧
    XWoken C Sw mW md0 ∧ Kept md0.dmem st.data.dmem ∧ SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8) ∧
    rspOf st.data = C.F - 8#64 ∧ reg st.data .rdi = C.p ∧ reg st.data .r13 = C.p ∧ reg st.data .rbp = 0 ∧
    st.data.df = false ∧ reg st.data .rbx = BitVec.ofNat 64 (wordOf md0.dmem (slot C.F 8) 8)

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-! ## The call -/

/-- **`drain`'s call in `RowSet::append`'s `XOR` publication** (x86-64): from `AtXDrain`, the pinned code, placed at `K0`, reaches
`drain`'s entry (`AtXDrainEntry`). -/
theorem append_xcall {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrain K0 rt S Sw C m st) : Eventually (step1 Host.exe) (AtXDrainEntry K0 rt S Sw C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, hpc, hn, hT, r, x, w⟩ := hs
  have hp : Placed xcallSeg (K0 + b56Offset) := xcallSeg_placed hcode
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hfm : Mapped st.data.dmem (C.F - 8#64) 176 := fun i hi ↦
    w.woken.1 _ (x.kept _ (r.rs.lowOk _ (frame_low hF hi)).1)
  let env : Env :=
    Env.ofMachine st.data [(C.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (K0 + b56Offset + 5)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (C.F - 8#64, 176) := rfl
  have hm0 : Match env xcallS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
    rw [w.rsp, fb_add8]
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      keepsOff 0 176 [(0, 8)] S'.mem = true → S'.reg .rsp = some (.ptr 0 0) → S'.reg .rdi = some (.reg .r13) →
      S'.reg .r13 = some (.reg .r13) → S'.reg .rbp = some (.reg .rbp) → S'.reg .rbx = some (.load 0 16 8) →
      Kept st.data.dmem d.dmem ∧ SameOutside st.data.dmem d.dmem (InRange (C.F - 8#64) 8) ∧ rspOf d = C.F - 8#64 ∧
        reg d .rdi = C.p ∧ reg d .r13 = C.p ∧ reg d .rbp = 0 ∧ d.df = false ∧
        reg d .rbx = BitVec.ofNat 64 (wordOf st.data.dmem (slot C.F 8) 8) := by
    intro S' d hm hwi hko hsp hdi h13 hbp hbx
    refine ⟨hm.kept_ro hwf.toWFRo, fun q hq ↦ frame_same hm hwf.toWFRo hb0 (rs := []) hwi (P := fun i ↦ i < 8)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab hab' ↦ hP (by
        rw [List.mem_singleton] at hab
        subst hab
        exact hab'.2)) (fun hin hP ↦ hq (by unfold InRange; exact hP)) fun _ hr ↦ absurd hr List.not_mem_nil,
      (hm.regs .rsp _ hsp).trans (add_ofInt_zero _), (hm.regs .rdi _ hdi).trans w.r13, (hm.regs .r13 _ h13).trans w.r13,
      (hm.regs .rbp _ hbp).trans w.rbp, hm.df.trans w.df, (hm.regs .rbx _ hbx).trans ?_⟩
    show env.load 0 16 8 = _
    rw [load_eq_wordOf', show env.base 0 = C.F - 8#64 from rfl, show (16 : Nat) = 8 + 8 from rfl, slot_eq]
    rfl
  refine walk_then hp wXCall hwf.toWFRo ⟨rfl, trivial⟩ (hpc.trans (by rw [Nat.add_zero])) hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc', hret⟩
  obtain ⟨hk, hsm, hrsp, hrdi, h13, hbp, hdf, hbx⟩ :=
    post hm' (by decide) (by decide) rfl rfl rfl rfl rfl
  exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, st.data, hpc',
    hret.trans (by rw [Nat.add_assoc K0 b56Offset 5, xret_eq]), hn, hT, r, x, w, hk, hsm, hrsp, hrdi, h13, hbp, hdf, hbx⟩

end

end

#guard_axioms append_xcall

end ProverX64V3Clmul.Trace.Append.Body
