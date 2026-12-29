module

public import ProverAsm.Runtime.X64.Hrk.WitnessHost
public import ProverAsm.Runtime.X64.Hrk.Steps
public meta import ProverAsm.Runtime.X64.Hrk.WitnessHost
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import all ProverAsm.Runtime.X64.Hrk.WitnessHost

/-!
# The witness host's library meets `HrkLibc`

`rtW`: a runtime whose memory is the 4 bytes of `errno`, with no live block and no thread named. `seenW`: what the five
functions do, none fails. `libc_ok`: `HrkLibc` for them, with no stack below the return address and no result that is asked
again. `no_refused`, `no_device`: so the function's two stops have no cause.
-/

namespace ProverAsm.Runtime.Hrk.Witness

open NativeRustcX64 NativeRustcX64.Sym.Cfg NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

@[expose] public section

/-- `errno`'s address. -/
abbrev eW : BitVec 64 := BitVec.ofNat 64 errW

theorem eW_noWrap : NoWrap eW 4 := by
  unfold NoWrap
  decide

/-- **The runtime**: it owns `errno`. -/
def rtW : Runtime where
  budget := 0
  current := 0
  pre := fun _ ↦ True
  Inv := fun σ d ↦ (∀ p, σ.own p ↔ InRange eW 4 p) ∧ Mapped d eW 4 ∧ σ.live = [] ∧ ∀ i, σ.tls i = 0
  inv_frame := fun _ _ _ ⟨h1, h2, h3, h4⟩ hf ↦ ⟨h1, fun i hi ↦ by
    rw [hf _ ((h1 _).mpr (inRange_at eW_noWrap hi))]
    exact h2 i hi, h3, h4⟩
  inv_rec := fun _ _ h i _ hi ↦ absurd (h.2.2.2 i) hi
  inv_tls := fun _ _ _ h _ i hi _ ↦ absurd (h.2.2.2 i) hi

/-- No result is asked again, so nothing bounds how often. -/
def againW : Retries rtW := ⟨fun _ _ _ ↦ True, fun _ _ _ ↦ ⟨0, trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩

/-- **What the functions do**: none fails, and `read` gives bytes. -/
def seenW : Seen where
  getrandom := fun _ m' ↦ reg m' .rax ≠ -1#64
  syscall := fun _ m' ↦ reg m' .rax ≠ -1#64
  read := fun _ m' ↦ reg m' .rax ≠ -1#64 ∧ reg m' .rax ≠ 0#64
  open64 := fun _ m' ↦ (reg m' .rax).setWidth 32 ≠ -1#32

/-- A function's entry. -/
def libS : SState := init [8] [(.rsp, .ptr 0 0)]

set_option Elab.async false

sym_walk wErrno := run errnoFn [] [] 0 libS
sym_walk wGetrandom := run getrandomFn [] [] 0 libS
sym_walk wSyscall := run syscallFn [] [] 0 libS
sym_walk wRead := run readFn [] [] 0 libS
sym_walk wOpen := run openFn [] [] 0 libS

end

public section

/-- A closed walk keeps each register but RSP and RAX. -/
local macro "regs_kept" : tactic => `(tactic| (intro r h1 h2; cases r <;> first
  | exact absurd rfl h1
  | exact absurd rfl h2
  | rfl))

theorem no_refused {e : BitVec 64} : ¬ Refused seenW e := fun ⟨_, _, ⟨_, _, h, hax, _⟩, _⟩ ↦
  h.elim (fun h ↦ h.1 hax) fun h ↦ h.1 hax

theorem no_device [Kraken.Labels] {e : BitVec 64} {m : MachineData} : ¬ NoDevice seenW e m := fun ⟨_, h⟩ ↦
  h.elim (fun ⟨_, _, h, hax, _⟩ ↦ h hax) fun ⟨_, _, h, hax⟩ ↦ hax.elim (fun hax ↦ h.1 hax.1) h.2

section
variable [Host] {k : Nat} {σ : RtState} {m m' : MachineData}

/-- **A function's run**: RAX `v`, every other register but RSP and the memory kept. -/
theorem lib_run {code : Program} (hp : NativeRustcX64.Placed code k) {S1 : SState} {v : Sym}
    (hw : run code [] [] 0 libS = some [⟨[], S1, .ret (.load 0 0 8)⟩]) (hmem : S1.mem = [])
    (hsp : S1.reg .rsp = some (.ptr 0 8)) (hax : S1.reg .rax = some v)
    (hreg : ∀ r, r ≠ .rsp → r ≠ .rax → S1.reg r = some (.reg r)) (hs : StackOk m 0) {l : Label}
    (hl : code[0]? = some (.label l)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = m.dmem ∧ (∀ r, r ≠ .rsp → r ≠ .rax → reg st'.data r = reg m r) ∧ st'.data.df = m.df ∧
      reg st'.data .rax = v.eval (Env.ofMachine m [(rspOf m, 8)] (fun _ ↦ 0) 0)) ⟨m, Kraken.label! l⟩ := by
  have hmap : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ by
    have := hs.2.2 i (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
  have hwf : (Env.ofMachine m [(rspOf m, 8)] (fun _ ↦ 0) 0).WFRo :=
    wfRo_split [(rspOf m, 8)] [] rfl rfl
      (fun r hr ↦ by
        rw [List.append_nil, List.mem_singleton] at hr
        subst hr
        exact ⟨hmap, hs.2.1⟩) (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr
  have hm : Match (Env.ofMachine m [(rspOf m, 8)] (fun _ ↦ 0) 0) libS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial (aliases := []) trivial
  refine walk_run (st := ⟨m, _⟩) hp hw hwf (fun lf hlf ↦ ?_) (hp.label (j := 0) hl) hm [] (fun lf hlf ↦ ?_)
    fun lf hlf st' h _ _ ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · rw [writesWithin, hmem]
    rfl
  obtain ⟨hm', -, hpc⟩ := h
  refine .done _ ⟨(show st'.pc = Int64.ofBitVec _ from hpc).trans ?_, hm'.regs .rsp _ hsp, hm'.dmem_eq_ro hwf hmem,
    fun r h1 h2 ↦ hm'.regs r _ (hreg r h1 h2), hm'.df, hm'.regs .rax _ hax⟩
  rw [show (Sym.load 0 0 8).eval (Env.ofMachine m [(rspOf m, 8)] (fun _ ↦ 0) 0) = _ from
    load_reg (BitVec.add_zero _) (wordAt_ret hmap)]
  exact Int64.ofBitVec_toBitVec _

/-- A run that keeps the memory and the callee-saved registers meets a wrapper's return, if its result is not asked
again. -/
theorem io_ok (h : CallPre rtW 0 σ m) {G : BitVec 64 → Prop} {again : MachineData → Prop} (hd : m'.dmem = m.dmem)
    (hr : ∀ r, r ≠ .rsp → r ≠ .rax → reg m' r = reg m r) (hf : m'.df = m.df) (ha : ¬ again m') :
    IoPost againW 0 σ G again m m' := by
  obtain ⟨⟨-, h1, h2, -, h3, -⟩, hdf, -⟩ := h
  refine ⟨⟨σ, ⟨⟨fun r hr' ↦ hr r (by rintro rfl; exact absurd hr' (by decide)) (by rintro rfl; exact absurd hr' (by decide)),
    fun p _ hp ↦ by rw [hd]; exact hp⟩, by rw [hd]; exact h1, by rw [hd]; exact h2, fun p _ ↦ by rw [hd],
    fun p hp ↦ .inl hp, by rw [hd]; exact h3, rfl, rfl⟩, fun p hp ↦ .inl hp, rfl, fun p _ hp ↦ by rw [hd]; exact hp,
    fun h ↦ absurd h ha⟩, hf.trans hdf⟩

omit [Host] in
theorem len_ne {x : BitVec 64} (h : LenOk x) : x ≠ -1#64 ∧ x ≠ 0#64 := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> rintro rfl
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)

/-- **The library of the witness host** meets `HrkLibc`. -/
theorem libc_ok {k1 k2 k3 k4 k5 : Nat} (h1 : NativeRustcX64.Placed errnoFn k1) (h2 : NativeRustcX64.Placed getrandomFn k2)
    (h3 : NativeRustcX64.Placed syscallFn k3) (h4 : NativeRustcX64.Placed readFn k4)
    (h5 : NativeRustcX64.Placed openFn k5) : HrkLibc againW 0 eW seenW where
  errno := fun σ m h ↦ (lib_run h1 wErrno rfl rfl rfl (by regs_kept) h.1.1 rfl).mono
    fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦ by
      refine ⟨a1, a2, ⟨fun p _ ↦ by rw [a3], fun r hr ↦ a4 r (by rintro rfl; exact absurd hr (by decide))
        (by rintro rfl; exact absurd hr (by decide)), by rw [a3]; exact fun _ h ↦ h⟩, a6, ?_, a5.trans h.2.1⟩
      obtain ⟨i1, i2, -⟩ := h.1.2.1
      exact ⟨by rw [a3]; exact i2, eW_noWrap, fun i hi ↦ (i1 _).mpr (inRange_at eW_noWrap hi)⟩
  getrandom := fun σ m ⟨_, h, hl, _⟩ ↦ (lib_run h2 wGetrandom rfl rfl rfl (by regs_kept) h.1.1 rfl).mono
    fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦ by
      have a6 : reg st'.data .rax = reg m .rsi := a6
      obtain ⟨n1, n2⟩ := len_ne hl
      refine ⟨a1, a2, io_ok h a3 a4 a5 ?_, .inr (Nat.le_of_eq (congrArg BitVec.toNat a6)), ?_⟩
      · rintro (⟨h, -⟩ | h) <;> rw [a6] at h
        · exact n1 h
        · exact n2 h
      · show reg st'.data .rax ≠ _
        rw [a6]
        exact n1
  syscall := fun σ m ⟨h, _, hl, _⟩ ↦ (lib_run h3 wSyscall rfl rfl rfl (by regs_kept) h.1.1 rfl).mono
    fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦ by
      have a6 : reg st'.data .rax = reg m .rdx := a6
      obtain ⟨n1, n2⟩ := len_ne hl
      refine ⟨a1, a2, io_ok h a3 a4 a5 ?_, .inr (Nat.le_of_eq (congrArg BitVec.toNat a6)), ?_⟩
      · rintro (⟨h, -⟩ | h) <;> rw [a6] at h
        · exact n1 h
        · exact n2 h
      · show reg st'.data .rax ≠ _
        rw [a6]
        exact n1
  read := fun σ m ⟨h, hl, _⟩ ↦ (lib_run h4 wRead rfl rfl rfl (by regs_kept) h.1.1 rfl).mono
    fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦ by
      have a6 : reg st'.data .rax = reg m .rdx := a6
      obtain ⟨n1, n2⟩ := len_ne hl
      refine ⟨a1, a2, io_ok h a3 a4 a5 ?_, .inr (Nat.le_of_eq (congrArg BitVec.toNat a6)), ?_⟩
      · rintro ⟨h, -⟩
        exact n1 (a6.symm.trans h)
      · show reg st'.data .rax ≠ _ ∧ _
        rw [a6]
        exact ⟨n1, n2⟩
  open64 := fun σ m ⟨h, _⟩ ↦ (lib_run h5 wOpen rfl rfl rfl (by regs_kept) h.1.1 rfl).mono
    fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦ by
      have a6 : reg st'.data .rax = 3#64 := a6
      have hn : (reg st'.data .rax).setWidth 32 ≠ -1#32 := by
        rw [a6]
        decide
      exact ⟨a1, a2, io_ok h a3 a4 a5 fun h ↦ hn h.1, hn⟩

end

end

end ProverAsm.Runtime.Hrk.Witness
