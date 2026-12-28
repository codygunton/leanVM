module

public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.Hints.Extend.Step
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import all ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# `RawVec<F64>::grow_one` and its `finish_grow` (`pcs`) under a run (x86-64)

`RawVecInner::finish_grow` of the `pcs` crate is not `lean_vm_core`'s (`Runtime/X64/FinishGrow.lean`): it calls `malloc` or `realloc`
when `align < 17 && align ≤ n`, `n` the new block's size, and else `posix_memalign`. Here the alignment is at most `8` and at most `n`
(`FgPreAl`), so the test holds (`no_posix17`) and `posix_memalign` is never called.

Its frame is `lean_vm_core`'s, of 80 bytes, and on these paths it does what `lean_vm_core`'s does, with other registers. Its cuts are
`FinishGrow.lean`'s: the entry, `mal` before the call of `malloc` (directive 50, inside a block), `postR` and `postM` after the calls
(37 and 52). The leaves' lemmas are `FinishGrow.lean`'s and `GrowOne.lean`'s.

- `fg_run`: `finish_grow` under the run `C`, for every such alignment;
- `grow_one_run`: `RawVec<F64>::grow_one` under `C` (`GrowIn`), its error a stop; `grow_one_spec`: in the program's own run.
-/

namespace ProverX64V3Clmul.Hints.GrowProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Runtime.X64.FinishGrow (fgEntry fgMid nbytes cOk cLe cLe_spec frameWords FgPreAl FgPre FgPostAl
  FgArgs Rls Out NoH Done MalP PostP ghosts size_ok entry_at no_dangling entry_mal frameRs entry_regions mid_regions
  entry_realloc mal_call post_ok post_err entry_err MallocP ReallocP)
open ProverAsm.Runtime.X64.GrowOneCopies (pcsFgSym f64GrowOneSym)
open ProverX64V3Clmul.Std.RawVecInnerFinishGrow
open ProverX64V3Clmul.Hints.ExtendProof (GrowIn)
open ProverX64V3Clmul.KeccakGkr (inRange_num)

set_option Elab.async false

@[expose] public section

/-- The entry: the frame of 80 bytes; the call of `realloc` returns to directive 37. -/
def entry : Cut2 := fgEntry 80 37

/-- The registers at a cut inside the function: `out` in RBX, the size in R14, the old block in
R15, the error `1` in R13, the alignment in RBP. -/
def midRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 12)]

/-- A cut inside the function at `i`, its calls returning to `ret`, RAX `rax`. -/
abbrev mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 := fgMid 80 midRegs frameWords i ret rax

/-- Before the call of `malloc`, the alignment moved to RBP. -/
def mal : Cut2 := mid 50 52 []

/-- After the call of `realloc`: RAX its result (ghost 20). -/
def postR : Cut2 := mid 37 0 [(.rax, .var 20)]

/-- After the call of `malloc`: RAX its result (ghost 20). -/
def postM : Cut2 := mid 52 0 [(.rax, .var 20)]

/-- `testb` of two flags set in the low bytes of registers that held `x` and `y`: one of `p` and
`q` is false. -/
def cNotBoth (x y : Sym) (p q : SBool) : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite p (.lit 1) (.lit 0)))
    (.bin .merge .W8 y (.ite q (.lit 1) (.lit 0)))) (.lit 0)

/-- The alignment is below `17`. -/
def cLt17 : SBool := .cmp .ult .W64 (.var 8) (.lit 17)

end

sym_walk wEntry := run code (jumpTable code) [50] entry.i entry.S

sym_walk wMal := run code (jumpTable code) [] mal.i mal.S

sym_walk wPostR := run code (jumpTable code) [] postR.i postR.S

sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

public section

/-- Two flags that are set pass the test. -/
theorem cNotBoth_spec [Kraken.Labels] {env : Env} {x y : Sym} {p q : SBool}
    (hp : p.eval env = true) (hq : q.eval env = true) : (cNotBoth x y p q).eval env = false := by
  simp [cNotBoth, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow, hp, hq]

theorem cLt17_spec [Kraken.Labels] {env : Env} (h : (env.vars 8).toNat < 17) :
    cLt17.eval env = true := by
  simp only [cLt17, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  exact decide_eq_true h

section
variable [Host] {C : RunCfg} {k : Nat} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **No `posix_memalign`**: the alignment is below `17` and at most a size that passed its test. -/
theorem no_posix17 (hpre : FgArgs size m0) {g : Nat → BitVec 64} (hf : Fixed m0 80 g)
    {env : Env} (hv : env.vars = g) {x y : Sym}
    (ht : (cNotBoth x y cLt17 cLe).eval env = true) (hok : cOk.eval env = true) : False := by
  obtain ⟨-, hn⟩ := size_ok hv hpre hf hok
  obtain ⟨⟨-, ha8, hle⟩, -⟩ := ghosts hpre hf
  rw [← hv] at ha8 hle
  have h17 : cLt17.eval env = true := cLt17_spec (by omega)
  have hle' : (env.vars 8).toNat ≤ (nbytes.eval env).toNat := by rw [hn]; exact hle
  have hcl : cLe.eval env = true :=
    (cLe_spec (env := env) (b := cLe.eval env) rfl).trans (decide_eq_true hle')
  exact Bool.false_ne_true ((cNotBoth_spec h17 hcl).symm.trans ht)

/-- **The run's bytes in `finish_grow`**: its stack and `out`. -/
structure FgMine (C : RunCfg) (S : Nat) (m : MachineData) : Prop where
  stk : C.OnStk S m
  out : ∀ q, InRange (reg m .rdi) 24 q → C.Mine q

/-- **A cut's regions are the run's**: the frame, `out`, and the GOT slots of `malloc` and `realloc` (read only). -/
theorem cut_in (hC : C.OkW) (hM : FgMine C S m0) (hpre : FgPreAl C.rt S size σ0 m0) (hS : 80 ≤ S) {c : Cut2} {g : Nat → BitVec 64}
    (hrs : c.regions g = frameRs 80 m0) (hro : c.ro = [2, 3]) (d : DataMem) : c.In (C.Rd d) (C.Wr d) g := by
  intro r b n hb i hi
  obtain ⟨hT, htop, -⟩ := hpre.2.1.1
  rw [hrs] at hb
  match r, hb with
  | 0, hb =>
    cases hb
    have h80 : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := KeccakGkr.toNat_sub_of_le (by omega)
    have hm : C.Mine (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i) := hC.stk_mine (hM.stk _ (by
      rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by rw [h80]; omega), h80]; omega))
    exact ⟨(hm d).1, fun _ ↦ (hm d).2⟩
  | 1, hb => cases hb; exact ⟨(hM.out _ (inRange_off0 hi) d).1, fun _ ↦ (hM.out _ (inRange_off0 hi) d).2⟩
  | 2, hb =>
    cases hb
    exact ⟨hC.got d "malloc" (by decide) (by decide) _ (inRange_off0 hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  | 3, hb =>
    cases hb
    exact ⟨hC.got d "realloc" (by decide) (by decide) _ (inRange_off0 hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  | r + 4, hb => simp [frameRs] at hb

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `mal`; else the call of `realloc`. The
`posix_memalign` paths need an alignment above `16` or above the size, the dangling block a size `0`. -/
theorem entry_step (hC : C.OkW) (hp : NativeRustcX64.Placed code k) (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl C.rt S size σ0 m0) (hM : FgMine C S m0) :
    Eventually C.tr (fun st' ↦ Done C.rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP C.rt σ0 size m0) g' st') ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP C.rt σ0 S size m0) g' st' (rtRel (Rls σ0 size m0))))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS80 37
  refine At2.walkE hC.toOk hp hA (cut_in hC hM hpre hS80 (entry_regions 80 37 m0) rfl _) (cuts := [50]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro _ ⟨_, hc, _⟩
    exact (no_posix17 hpre.args hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (.inl ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS80 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩))
  · intro _ ⟨_, hc, _⟩
    exact (no_posix17 hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    exact (entry_realloc (regs := midRegs) (words := frameWords) (hC.realloc Sr hSb σ0 _)
      (fun m h hr ↦ ⟨⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, fun q _ ↦ hC.thaw _ q⟩,
        hM.stk.below hr hS hpre.2.1.1.1 hpre.2.1.1.2.1⟩) hS hpre hA hm hpc hc.2.1
      hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)).monoR
      fun _ h ↦ .inr (.inr h)
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inl (entry_err hpre hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hC : C.OkW) (hp : NativeRustcX64.Placed code k) (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl C.rt S size σ0 m0) (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP C.rt σ0 size m0) g st) :
    Eventually C.tr
      (fun st' ↦ ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP C.rt σ0 S size m0) g' st' (rtRel (Rls σ0 size m0)))
      st := by
  refine At2.walkE hC.toOk hp hA (cut_in hC hM hpre (by omega) (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wMal
    ⟨rfl, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ ↦ mal_call (hC.malloc Sr hSb σ0)
    (fun m h hr ↦ ⟨h, hM.stk.below hr hS hpre.2.1.1.1 hpre.2.1.1.2.1⟩) hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel), trivial⟩

/-- **After `realloc`.** -/
theorem postR_step (hC : C.OkW) (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl C.rt S size σ0 m0)
    (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP C.rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually C.tr (Done C.rt S size σ0 m0) st := by
  refine At2.walkE hC.toOk hp hA (cut_in hC hM hpre hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wPostR
    ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **After `malloc`.** -/
theorem postM_step (hC : C.OkW) (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl C.rt S size σ0 m0)
    (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP C.rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually C.tr (Done C.rt S size σ0 m0) st := by
  refine At2.walkE hC.toOk hp hA (cut_in hC hM hpre hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wPostM
    ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

end

variable [Host] {C : RunCfg}

/-- **`finish_grow` of `pcs` under the run `C`**, for every alignment of at most `8` and at most the new block's size. -/
theorem fg_run (hC : C.OkW) {k : Nat} (hp : NativeRustcX64.Placed code k) {S Sr size : Nat} (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S)
    (σ0 : RtState) : SpecR C.tr (Kraken.label! pcsFgSym) (fun m ↦ FgPreAl C.rt S size σ0 m ∧ FgMine C S m)
      (fun m ↦ FgPostAl (reg m .r8).toNat C.rt S size σ0 m) := by
  intro m0 ⟨hpre, hM⟩
  rw [show Kraken.label! pcsFgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bindR (entry_step hC hp hSb hS hpre hM) fun st h ↦ ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bindR (mal_step hC hp hSb hS hpre hM h) fun _ ⟨_, h'⟩ ↦
      postM_step hC hp (by omega) hpre hM h'
  · exact postR_step hC hp (by omega) hpre hM h

open ProverAsm.Runtime.X64 in
/-- **`RawVec<F64>::grow_one` of `pcs` under the run `C`**, with `128` bytes more of stack than the allocator's: its error stops at
`handle_error`, which `Stp` holds. -/
theorem grow_one_run (hC : C.OkW) {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k)
    (hpf : NativeRustcX64.Placed code kf) {Stp : MachineState → Prop}
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → Stp st)
    {S Sr : Nat} (hSb : C.rt.budget ≤ Sr) (hS : Sr + 128 ≤ S) : GrowIn C Stp S := by
  intro σ0 h m0 ⟨⟨hpre, _⟩, hown⟩ hstk
  obtain ⟨hT, htop, -⟩ := hpre.2.1.1
  have h48 : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := KeccakGkr.toNat_sub_of_le (by omega)
  have hfrm : ∀ i < 56, C.Mine (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := fun i hi ↦ hC.stk_mine (hstk _ (by
    rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by rw [h48]; omega), h48]; omega))
  have hin : ∀ {c : Cut2} {g : Nat → BitVec 64} (d : DataMem), c.regions g = Reserve.frameR m0 → c.In (C.Rd d) (C.Wr d) g := by
    intro c g d hrs r b n hb i hi
    rw [hrs] at hb
    match r, hb with
    | 0, hb => cases hb; exact ⟨(hfrm i hi d).1, fun _ ↦ (hfrm i hi d).2⟩
    | 1, hb => cases hb; exact ⟨(hown _ (inRange_off0 hi) d).1, fun _ ↦ (hown _ (inRange_off0 hi) d).2⟩
    | r + 2, hb => simp [Reserve.frameR] at hb
  rw [show Kraken.label! growOneLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hA0 := GrowOne.entry_atG (k := k) (ret := 16) hpre (by omega)
  have hfg : SpecR C.tr (Kraken.label! pcsFgSym) (fun m ↦ (FgPreAl C.rt (Sr + 80) 8 σ0 m ∧ FgMine C (Sr + 80) m) ∧ (reg m .r8).toNat = 8)
      (FgPostAl 8 C.rt (Sr + 80) 8 σ0) := by
    intro m ⟨hm, hr⟩
    refine (fg_run hC hpf hSb (Nat.le_refl _) σ0 m hm).monoR fun st h ↦ ⟨h.1, h.2.1, ?_⟩
    have h3 : FgPostAl (reg m .r8).toNat C.rt (Sr + 80) 8 σ0 m st.data := h.2.2
    rwa [hr] at h3
  have hbr : ∀ m, GrowOne.FgCore C.rt (Sr + 80) 8 σ0 h m → rspOf m = rspOf m0 - BitVec.ofNat 64 48 →
      reg m .rdi = rspOf m0 - BitVec.ofNat 64 48 + 8#64 → reg m .r8 = BitVec.ofNat 64 8 →
      (∀ b, some 8 = some b → reg m .r9 = BitVec.ofNat 64 b) →
      (FgPreAl C.rt (Sr + 80) 8 σ0 m ∧ FgMine C (Sr + 80) m) ∧ (reg m .r8).toNat = 8 := by
    intro m hc hr hdi h8 h9
    have hr8 : (reg m .r8).toNat = 8 := by rw [h8]; rfl
    have hr9 : (reg m .r9).toNat = 8 := by rw [h9 8 rfl]; rfl
    have hpre' : FgPre C.rt (Sr + 80) 8 σ0 m := ⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩
    refine ⟨⟨hpre'.al, hstk.below hr (by omega) hT htop, fun q hq ↦ ?_⟩, hr8⟩
    have h56 : (rspOf m0 - BitVec.ofNat 64 48 + 8#64).toNat = (rspOf m0).toNat - 40 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, KeccakGkr.toNat_add_of_lt (by rw [h48]; omega), h48]; omega
    rw [hdi, inRange_num h56 (by omega)] at hq
    exact hC.stk_mine (hstk _ (by rw [KeccakGkr.scratchRet_iff hT htop]; omega))
  refine Eventually.bindR (At2.walkE hC.toOk hp hA0 (hin _ GrowOne.entry_regionsR) (cuts := [])
    (jt := jumpTable ProverX64V3Clmul.Field.Gf264F64GrowOne.code)
    (GrowOneCopies.f64WE.trans (rfl : _ = some [GrowOne.callLeaf pcsFgSym 8 (some 8) 16])) ⟨rfl, trivial⟩ ⟨fun st1 h1 ↦
      GrowOne.entry_call hfg (by decide) hbr (by omega) (by decide) hpre h1, trivial⟩) fun st ⟨g, hA⟩ ↦ ?_
  refine At2.walkE hC.toOk hp hA (hin _ (Reserve.cut_regionsR (c := GrowOne.post 16) rfl hA.fixed)) (cuts := [])
      (jt := jumpTable ProverX64V3Clmul.Field.Gf264F64GrowOne.code) (GrowOneCopies.f64WP.trans rfl) ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inr (hpc.call_stop hstp)), fun st' h' ↦
        .done _ (.inl (GrowOne.post_ret hpre (by omega) (by decide) (by decide) hA h')), trivial⟩

/-- **`RawVec<F64>::grow_one` meets its contract** in the program's own run. -/
theorem grow_one_spec {rt : Runtime} (hC : (seqCfg rt).OkW) {k kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k) (hpf : NativeRustcX64.Placed code kf) {S Sr : Nat}
    (hSb : rt.budget ≤ Sr) (hS : Sr + 128 ≤ S) : GrowIn (seqCfg rt) AtAllocFailure S :=
  grow_one_run hC hp hpf (fun _ h ↦ ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], h⟩) hSb hS

end

#guard_axioms ProverX64V3Clmul.Hints.GrowProof.grow_one_run

end ProverX64V3Clmul.Hints.GrowProof
