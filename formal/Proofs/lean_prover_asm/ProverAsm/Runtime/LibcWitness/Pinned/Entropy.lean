module

public import ProverAsm.Runtime.LibcWitness.Pinned.EntropyCode
public meta import ProverAsm.Runtime.LibcWitness.Pinned.EntropyCode
public import ProverAsm.Runtime.LibcWitness.Pinned.Moved
public import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public meta import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.LibcWitness.Pinned.Parts
public import ProverAsm.Runtime.X64.Hrk.Contract
public meta import Kraken.X64.Parser
import ProverAsm.Heavy

/-!
# The witness's functions for the random keys meet their contracts

`EntropyCode.lean` has `getrandom`, `read`, `__errno_location` and `open64`. On each host that places them and whose
steps keep the direction flag, they meet the contracts of `HrkLibc`, for each runtime whose invariant is that of the
model library's (`OwnsBump`: it owns the bump word), at each stack.

- `errno_spec`, `getrandom_spec`, `read_spec`, `open64_spec`: the four contracts.
- `syscall_spec`: the fifth, for the model library's `syscall`, which returns the count asked.
- `hrkLibc_of`: `HrkLibc`, from the four functions and the library.
- `no_refused`, `no_open_failed`, `no_read_failed`: no failure is possible with these relations (`seenE`). So neither
  refusal of the random keys has a cause.

**What this shows, and what it does not.** The contracts can be met beside the model library. The functions are a
witness's: they write no byte, so the random words are the bytes that the buffer had. It says nothing of the C library
or the kernel.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.Hrk
open Kraken.X64.Parser

@[expose] public section

def gr0 : List Directive := ⸨prog|
getrandom:
  movq %rsi, %rax ⸩

def rd0 : List Directive := ⸨prog|
read:
  movq %rdx, %rax ⸩

def er0 : List Directive := ⸨prog|
__errno_location:
  movl $0x10000000, %eax ⸩

def op3 : List Directive := ⸨prog|
  movl $3, %eax ⸩

/-- The path's byte `12`, one region. -/
def sPath : SState := init [1] [(.rdi, .ptr 0 (-12))]

/-- The runtime owns the bump word, where `errno` is. -/
def OwnsBump (rt : Runtime) : Prop :=
  ∀ σ d, rt.Inv σ d → Mapped d bumpW 4 ∧ ∀ i < 4, σ.own (bumpW + BitVec.ofNat 64 i)

/-- No result is asked again, so nothing bounds how often. -/
def againE (rt : Runtime) : Retries rt := ⟨fun _ _ _ ↦ True, fun _ _ _ ↦ ⟨0, trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩

/-- **What the functions do**: none fails, and `read` gives bytes. -/
def seenE : Seen where
  getrandom := fun _ m' ↦ reg m' .rax ≠ -1#64
  syscall := fun _ m' ↦ reg m' .rax ≠ -1#64
  read := fun _ m' ↦ reg m' .rax ≠ -1#64 ∧ reg m' .rax ≠ 0#64
  open64 := fun _ m' ↦ (reg m' .rax).setWidth 32 ≠ -1#32

end

public section

/-! ## No failure -/

theorem no_refused {e : BitVec 64} : ¬ Refused seenE e := fun ⟨_, _, ⟨_, _, h, hax, _⟩, _⟩ ↦
  h.elim (fun h ↦ h.1 hax) fun h ↦ h.1 hax

theorem no_open_failed {e : BitVec 64} : ¬ OpenFailed seenE e := fun ⟨_, _, h, hax, _⟩ ↦ h hax

theorem no_read_failed {e : BitVec 64} : ¬ ReadFailed seenE e := fun ⟨_, _, h, hax⟩ ↦ hax.elim (fun hax ↦ h.1 hax.1) h.2

/-- The runtime of a process that has its pool owns the bump word. -/
theorem ownsBump_pooled (B : Nat) : OwnsBump (pooled (wrt B)) := fun σ d ⟨⟨_, h⟩, _⟩ ↦
  ⟨fun i hi ↦ h.bump.1 i (by omega), fun i hi ↦ h.ownBump i (by omega)⟩

/-- So it does with the workers' blocks of thread-local storage at another place. -/
theorem ownsBump_moved (B : Nat) (cur : BitVec 64) : OwnsBump (pooled (currentAt (wrt B) cur)) := fun σ d ⟨h, _⟩ ↦
  have ⟨_, h⟩ := h.1
  ⟨fun i hi ↦ h.bump.1 i (by omega), fun i hi ↦ h.ownBump i (by omega)⟩

set_option Elab.async false

sym_block e_gr0 := exec gr0 (init [])
sym_block e_rd0 := exec rd0 (init [])
sym_block e_er0 := exec er0 (init [])
sym_block e_op3 := exec op3 (init [])
sym_block e_opr := exec gv1 sRet
sym_block e_opf := exec op0 sPath

section
variable [Host] {rt : Runtime} {k S : Nat} {σ : RtState} {m m' : MachineData}

omit [Host] in
/-- A load of one byte. -/
theorem load_one {env : Env} {r off v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 1 v) :
    env.load r off 1 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- **A block that puts a value in RAX, and `ret`.** -/
theorem move_run {b : List Directive} {S1 : SState} {v : Sym} (h0 : b.IsInfixAt Host.prog k)
    (h1 : gv1.IsInfixAt Host.prog (k + b.length)) (hx : exec b (init []) = some (S1, .fall)) (hmem : S1.mem = [])
    (hsp : S1.reg .rsp = some (.reg .rsp)) (hax : S1.reg .rax = some v) (hk : keeps (init []) S1 = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf k) (hs : StackOk m 0) (hr : reg st.data .rsp = rspOf m)
    (hd : st.data.dmem = m.dmem) (hsv : Saved m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = m.dmem ∧ Saved m st'.data ∧ reg st'.data .rax = v.eval (Env.ofMachine st.data [])) st := by
  refine exec_at h0 hx (Env.wf_nil _) (fun _ h ↦ nomatch h) hpc (match_nil _) fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) hmem).trans hd
  have hs1 : Saved m st1.data := hsv.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl hk)
  have hr1 : reg st1.data .rsp = rspOf m := (hm1.regs .rsp _ hsp).trans hr
  have ha1 : reg st1.data .rax = v.eval (Env.ofMachine st.data []) := hm1.regs .rax _ hax
  exact (ret_then h1 e_opr rfl rfl rfl (by decide) hpc1 hs hr1 fun _ _ ↦ by rw [hd1]).mono
    fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3.trans hd1, hs1.trans h5, h4.trans ha1⟩

/-- **From a function's entry**, on a host whose steps keep the direction flag. -/
theorem fn_run (hdf : DfKept) {b : List Directive} {l : Label} {S1 : SState} {v : Sym}
    (hp : NativeRustcX64.Placed (b ++ gv1) k) (hl : (b ++ gv1)[0]? = some (.label l))
    (hx : exec b (init []) = some (S1, .fall)) (hmem : S1.mem = []) (hsp : S1.reg .rsp = some (.reg .rsp))
    (hax : S1.reg .rax = some v) (hk : keeps (init []) S1 = true) (h : CallPre rt S σ m) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = m.dmem ∧ Saved m st'.data ∧ reg st'.data .rax = v.eval (Env.ofMachine m []) ∧
        st'.data.df = false) ⟨m, Kraken.label! l⟩ := by
  rw [show Kraken.label! l = Host.addrOf k from hp.label (j := 0) hl]
  exact ((move_run hp.1.append.1 hp.1.append.2 hx hmem hsp hax hk (st := ⟨m, _⟩) rfl (stackOk_zero h.1.1) rfl rfl
    (Saved.refl _)).dfKept hdf).mono fun _ ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6.trans h.2.1⟩

/-- A run that keeps the memory and the callee-saved registers meets a wrapper's return, if its result is not asked
again. -/
theorem io_ok (h : CallPre rt S σ m) {G : BitVec 64 → Prop} {again : MachineData → Prop} (hd : m'.dmem = m.dmem)
    (hs : Saved m m') (hf : m'.df = false) (ha : ¬ again m') : IoPost (againE rt) S σ G again m m' :=
  ⟨⟨σ, rtPost_same h.1 hs hd _, fun _ hp ↦ .inl hp, rfl, holeKept_of_eq hd, fun h ↦ absurd h ha⟩, hf⟩

omit [Host] in
theorem len_ne {x : BitVec 64} (h : LenOk x) : x ≠ -1#64 ∧ x ≠ 0#64 := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> rintro rfl
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)

/-! ## The contracts -/

/-- **`__errno_location`**: the bump word's address, 4 bytes of the runtime's. -/
theorem errno_spec (hdf : DfKept) (hp : NativeRustcX64.Placed errnoCode k) (ho : OwnsBump rt) (S : Nat) :
    ErrnoLocationSpec rt S bumpW := fun σ m h ↦
  (fn_run (b := er0) hdf hp rfl e_er0 rfl rfl rfl (by decide) h).mono
    fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      obtain ⟨o1, o2⟩ := ho σ m.dmem h.1.2.1
      exact ⟨h1, h2, ⟨fun _ _ ↦ by rw [h3], h4⟩, h5, ⟨by rw [h3]; exact o1, by unfold NoWrap; decide, o2⟩, h6⟩

/-- **`getrandom`** returns the count asked. -/
theorem getrandom_spec (hdf : DfKept) (hp : NativeRustcX64.Placed getrandomCode k) (S : Nat) (e : BitVec 64) :
    GetrandomSpec (againE rt) S e seenE.getrandom := fun σ m ⟨_, h, hl, _⟩ ↦
  (fn_run (b := gr0) hdf hp rfl e_gr0 rfl rfl rfl (by decide) h).mono
    fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      have h5 : reg _ .rax = reg m .rsi := h5
      obtain ⟨n1, n2⟩ := len_ne hl
      refine ⟨h1, h2, io_ok h h3 h4 h6 ?_, .inr (Nat.le_of_eq (congrArg BitVec.toNat h5)), fun h ↦ n1 (h5.symm.trans h)⟩
      rintro (⟨h, -⟩ | h)
      · exact n1 (h5.symm.trans h)
      · exact n2 (h5.symm.trans h)

/-- **`syscall`** 318 of the model library returns the count asked. -/
theorem syscall_spec {N : Names} (hdf : DfKept) (hp : NativeRustcX64.Placed (libcOf N) k) (S : Nat) (e : BitVec 64) :
    GetrandomSyscallSpec (againE rt) S e seenE.syscall := fun σ m ⟨h, _, hl, _⟩ ↦
  have hb : (sy0 ++ gv1).IsInfixAt (libcOf N) (off 16) := in_libc (N := N) (i := 16) rfl
  (fn_run (b := sy0) hdf (placed_block hp hb (by simp [sy0, sysc])) rfl e_sy0 rfl rfl rfl (by decide) h).mono
    fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      have h5 : reg _ .rax = reg m .rdx := h5
      obtain ⟨n1, n2⟩ := len_ne hl
      refine ⟨h1, h2, io_ok h h3 h4 h6 ?_, .inr (Nat.le_of_eq (congrArg BitVec.toNat h5)), fun h ↦ n1 (h5.symm.trans h)⟩
      rintro (⟨h, -⟩ | h)
      · exact n1 (h5.symm.trans h)
      · exact n2 (h5.symm.trans h)

/-- **`read`** returns the count asked. -/
theorem read_spec (hdf : DfKept) (hp : NativeRustcX64.Placed readCode k) (S : Nat) (e : BitVec 64) :
    ReadSpec (againE rt) S e seenE.read := fun σ m ⟨h, hl, _⟩ ↦
  (fn_run (b := rd0) hdf hp rfl e_rd0 rfl rfl rfl (by decide) h).mono
    fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      have h5 : reg _ .rax = reg m .rdx := h5
      obtain ⟨n1, n2⟩ := len_ne hl
      exact ⟨h1, h2, io_ok h h3 h4 h6 fun h ↦ n1 (h5.symm.trans h.1), .inr (Nat.le_of_eq (congrArg BitVec.toNat h5)),
        fun h ↦ n1 (h5.symm.trans h), fun h ↦ n2 (h5.symm.trans h)⟩

/-- **`open64("/dev/urandom")`** returns `3`: byte `12` of the path is its zero byte. -/
theorem open64_spec (hdf : DfKept) (hp : NativeRustcX64.Placed openCode k) (S : Nat) (e : BitVec 64) :
    Open64Spec (againE rt) S e seenE.open64 := fun σ m ⟨h, _, hb, _⟩ ↦ by
  have b0 : op0.IsInfixAt Host.prog k := hp.1.append.1
  have b1 : (op3 ++ gv1).IsInfixAt Host.prog (k + op0.length) := hp.1.append.2.append.1
  have hb : m.dmem.get? (reg m .rdi + 12#64) = some 0 := hb 12 (by decide)
  rw [show Kraken.label! "open64" = Host.addrOf k from hp.label (j := 0) rfl]
  have run : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = m.dmem ∧ Saved m st'.data ∧ reg st'.data .rax = 3#64) ⟨m, Host.addrOf k⟩ := by
    let env := Env.ofMachine m [(reg m .rdi + 12#64, 1)]
    have w : WordAt m.dmem (reg m .rdi + 12#64) 1 0 := by
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · obtain rfl : i = 0 := by omega
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
        rfl
      · have hb' : m.dmem[reg m .rdi + 12#64]? = some 0 := hb
        simp [wordOf, hb']
    have hwf : env.WF := Env.wf_of ⟨⟨w.1, by unfold NoWrap; exact (reg m .rdi + 12#64).isLt⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm : Match env sPath m := match_ofMachine ⟨rfl, trivial⟩ ⟨by
      simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      show reg m .rdi = reg m .rdi + 12#64 + BitVec.ofInt 64 (-12)
      generalize reg m .rdi = x
      bv_decide, trivial⟩ trivial trivial trivial
    refine exec_at (st := ⟨m, Host.addrOf k⟩) b0 e_opf hwf (fun _ h ↦ nomatch h) rfl hm fun st1 hm1 hpc1 ↦ ?_
    have hl : env.load 0 0 1 = 0#64 := load_one (v := 0) (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
      exact w)
    have hpc1 := pc_cond (P := False) hpc1 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, hl]
      rfl)
    rw [ite_eq_right not_false] at hpc1
    exact move_run b1.append.1 b1.append.2 e_op3 rfl rfl rfl (by decide) hpc1 (stackOk_zero h.1.1)
      (Match.reg_eq hm hm1 rfl rfl) (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide))
  refine (run.dfKept hdf).mono fun st' ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ ↦ ?_
  have hn : (reg st'.data .rax).setWidth 32 ≠ -1#32 := by
    rw [h5]
    decide
  exact ⟨h1, h2, io_ok h h3 h4 (h6.trans h.2.1) fun h ↦ hn h.1, hn⟩

/-- **`HrkLibc`** for the witness's functions, beside the model library. -/
theorem hrkLibc_of {N : Names} {kl : Nat} (hdf : DfKept) (hp : NativeRustcX64.Placed entropyCode k) (hl : NativeRustcX64.Placed (libcOf N) kl)
    (ho : OwnsBump rt) (S : Nat) : HrkLibc (againE rt) S bumpW seenE := by
  obtain ⟨p1, p⟩ := placed_append hp
  obtain ⟨p2, p⟩ := placed_append p
  obtain ⟨p3, p4⟩ := placed_append p
  exact ⟨errno_spec hdf p3 ho S, getrandom_spec hdf p1 S _, syscall_spec hdf hl S _, read_spec hdf p2 S _, open64_spec hdf p4 S _⟩

end

end

#guard_axioms hrkLibc_of

end ProverAsm.Runtime.LibcWitness
