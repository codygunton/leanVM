module

public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import ProverAsm.Heavy

/-!
# `finish_grow` of `pcs`, for an alignment of at most `8`, by its cuts

`RawVecInner::finish_grow` of the `pcs` crate is not `lean_vm_core`'s (`FinishGrow.lean`): it calls
`malloc` or `realloc` when `align < 17 && align ≤ n`, `n` the new block's size, and else
`posix_memalign`. `FinishGrowPcs.lean` proves it for the alignment `64`, where the test fails. Here
the alignment is at most `8` and at most `n` (`FgPreAl`), so the test holds (`no_posix17`) and
`posix_memalign` is never called.

Its frame is `lean_vm_core`'s, of 80 bytes (six pushes, 24 bytes of locals, the callee's return
slot), and on these paths it does what `lean_vm_core`'s does, with other registers. Its cuts are
`FinishGrow.lean`'s: the entry, `mal` before the call of `malloc` (directive 50, inside a block),
`postR` and `postM` after the calls (37 and 52). The leaves' lemmas are `FinishGrow.lean`'s
(`entry_mal`, `entry_realloc`, `mal_call`, `post_ok`, `post_err`, `entry_err`, `no_dangling`).

`fg_specAl_pcs` is the contract for every such alignment, `fg_spec_pcs8` the one `grow_one`'s proof
takes, and `growOne_spec` the contract of `RawVec<F64>::grow_one` of `pcs`, from the allocator's.
-/

namespace ProverAsm.Runtime.X64.FinishGrowPcsSmall

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (fgEntry fgMid nbytes cOk cLe cLe_spec frameWords FgPreAl
  FgSpec FgSpecAl fgSpec_of_al Out NoH Done MalP PostP ghosts size_ok entry_at no_dangling entry_mal
  entry_realloc mal_call post_ok post_err entry_err)
open ProverAsm.Runtime.X64.GrowOneCopies (pcsFgSym f64GrowOneSym f64_spec)
open ProverX64V3Clmul.Std.RawVecInnerFinishGrow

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
variable [Host] {k : Nat} {rt : Runtime} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **No `posix_memalign`**: the alignment is below `17` and at most a size that passed its test. -/
theorem no_posix17 (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} (hf : Fixed m0 80 g)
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

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `mal`; else
the call of `realloc`. The `posix_memalign` paths need an alignment above `16` or above the size,
the dangling block a size `0`. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g' st') ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g' st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS80 37
  refine At2.walk hp hA (cuts := [50]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling hpre hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro _ ⟨_, hc, _⟩
    exact (no_posix17 hpre hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (.inl ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS80 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩))
  · intro _ ⟨_, hc, _⟩
    exact (no_posix17 hpre hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    exact (entry_realloc (regs := midRegs) (words := frameWords) hre hS hpre hA hm hpc hc.2.1
      hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      fun _ h => .inr (.inr h)
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inl (entry_err hpre hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g' st')
      st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wMal ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => mal_call hmal hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel), trivial⟩

/-- **After `realloc`.** -/
theorem postR_step (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostR ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **After `malloc`.** -/
theorem postM_step (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostM ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

end

/-- **`finish_grow` of `pcs` meets its contract for every alignment of at most `8`** and at most
the new block's size, given the allocator's. -/
theorem fg_specAl_pcs [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpecAl pcsFgSym rt S size := by
  intro σ0 m0 hpre
  rw [show Kraken.label! pcsFgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hre hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bind (mal_step hp hmal hS hpre h) fun _ ⟨_, h'⟩ =>
      postM_step hp (by omega) hpre h'
  · exact postR_step hp (by omega) hpre h

/-- **`finish_grow` of `pcs` meets the contract `grow_one` calls it under**, given the
allocator's. -/
theorem fg_spec_pcs8 [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpec pcsFgSym rt S size :=
  fgSpec_of_al (fg_specAl_pcs hp hmal hre hS)

/-- **`RawVec<F64>::grow_one` of `pcs` meets `GrowOneSpecFor`**, given the allocator's contracts
with `128` bytes less of stack. -/
theorem growOne_spec [Host] {k kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k) (hpf : NativeRustcX64.Placed code kf)
    {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 128 ≤ S) : GrowOneSpecFor f64GrowOneSym 8 8 rt S :=
  f64_spec hp (fg_spec_pcs8 hpf hmal hre (Nat.le_refl _)) (by omega)

end

#guard_axioms fg_specAl_pcs

#guard_axioms growOne_spec

end ProverAsm.Runtime.X64.FinishGrowPcsSmall
