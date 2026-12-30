module

public import ProverAsm.Runtime.X64.TlsStubRun
import all ProverAsm.Runtime.X64.TlsStub
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# One thread-local pair on the dispatcher, with the linker's move

- `SiteOk`: what a thread's state must have at a pair. `Inside`: a place inside the move's 12 bytes.
- `pair_can`: on a host with the open function, the state after the move is one that the model can reach from the pair.
- `pair_run`: so a whole run with the move reaches what the model reaches, or a state of `Off`.
- `outside_end`: the end of a function's run, a return or a stop entry, is no place of the pair or of the function.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

@[expose] public section

/-- **What a thread's state must have at a pair**, `tp` the thread's pointer and `ld` the pair's `tls_index`.

No theorem here shows it of the deployed process. Who could supply each part, for each thread:
- `stack`: the proof of the function that has the pair (its frame is in the thread's stack).
- `self`: the C library and the loader. They write the thread pointer's own word when the thread starts; no code may
  write it again.
- `offset`: the layout, which places the `tls_index` in a page that the process maps read-only (`TlsIndexAt`), and the
  kernel, which keeps that page.
- `apart`: the layout and the stack's place. -/
structure SiteOk [Kraken.Labels] (tp : BitVec 64) (ld : Label) (m : MachineData) : Prop where
  stack : ∀ i < 8, (m.dmem.get? (rspOf m - 8#64 + BitVec.ofNat 64 i)).isSome
  self : WordAt m.dmem tp 8 tp.toNat
  offset : WordAt m.dmem ((Kraken.label! ld).toBitVec + 8#64) 8 0
  apart : ∀ i < 8, ¬ InRange (rspOf m - 8#64) 8 ((Kraken.label! ld).toBitVec + 8#64 + BitVec.ofNat 64 i)

/-- The model's own need at the call: the GOT slot of `__tls_get_addr` holds it, off the stack. The runtime's contracts
ask the same (`GotSlots`). The machine reads no such slot. -/
structure GotOk [Kraken.Labels] (m : MachineData) : Prop where
  word : WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat
  apart : ∀ i < 8, ¬ InRange (rspOf m - 8#64) 8 (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i)

/-- **A place inside the move at `k`**, after its first byte. A machine that is there does not run the move. Who could
exclude it: a check that no jump table, function pointer or return address of the file has such a value; direct jumps go
to labels, and the checker refuses a label there. -/
def Inside [Host] (k : Nat) (s : MachineState) : Prop := ∃ i, 0 < i ∧ i < 12 ∧ s.pc = Host.addrOf k + Int64.ofNat i

/-- The GOT slot of `__tls_get_addr`, from the next instruction. -/
abbrev gotOperand : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label (gotLabel "__tls_get_addr")) .after_current_instruction }

/-- The entry of the procedure linkage table: a jump through the GOT slot. -/
def pltEntry : List Directive :=
  [ .label "__tls_get_addr@PLT",
    i64 (.jmp (.mem gotOperand)) ]

/-- The places of the pair at `k`, of the table's entry at `kp` and of the function at `ks`. -/
def Places (k kp ks j : Nat) : Prop := (∃ i < 2, j = k + i) ∨ (∃ i < 2, j = kp + i) ∨ ∃ i < 30, j = ks + i

/-- `Q` holds at none of these places. -/
def Outside [Host] (Q : MachineState → Prop) (k kp ks : Nat) : Prop :=
  ∀ j, Places k kp ks j → ∀ m, ¬ Q ⟨m, Host.addrOf j⟩

/-- **A host with one open pair**: the pair at `k` with the sizes 7 and 5, the table's entry, and the open function for
the thread's block `tb`, open at the directive after the pair. -/
structure OpenHost [Host] (tb : BitVec 64) (ld : Label) (k kp ks : Nat) : Prop where
  pair : (pairCode ld).IsInfixAt Host.prog k
  lea : Host.layout.size k = 7
  call : Host.layout.size (k + 1) = 5
  plt : NativeRustcX64.Placed pltEntry kp
  fn : NativeRustcX64.Placed (stub tb (Host.addrOf (k + 2))) ks

/-- **The end of a function's run entered at `m0`**: its return, or a stop entry (`SpecOrStop`). -/
def EndAt [Kraken.Labels] (m0 : MachineData) (R : MachineData → Prop) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ R st.data) ∨ AtStop st

end

section
variable [Host] {Q : MachineState → Prop} {k kp ks : Nat} {ld : Label} {tb : BitVec 64} {m : MachineData}

omit [Host] in
/-- A RIP-relative operand `b - .` at the next instruction's address `a` is `b`. -/
theorem rip_addr (a b : Int64) : BitVec.setWidth 64 (BitVec.ofInt 64 (a.toInt + 0 + (b - a).toInt)) = b.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt, ← Int64.toBitVec_add, back_eq]

public theorem into_leaRip {l : Label} : Into (i64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction })) k m
    ⟨rput m .rdi (Kraken.label! l).toBitVec, Host.addrOf (k + 1)⟩ := fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All]
  exact iff_of_eq (congrArg (fun v ↦ P ⟨rput m .rdi v, Host.addrOf (k + 1)⟩) (rip_addr _ _))

public theorem into_call {l : Label} (h : ∀ i < 8, (m.dmem.get? (rspOf m - 8#64 + BitVec.ofNat 64 i)).isSome) :
    Into (i64 (.call (.rel (.sub (.label l) .after_current_instruction)))) k m
      ⟨{ m with regs := m.regs.set64 .rsp (rspOf m - 8#64),
                dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 (Host.addrOf (k + 1)).toBitVec.toInt }, Kraken.label! l⟩ :=
  fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All, ConstExpr.interp!,
    back_eq, Int64.ofBitVec_toBitVec]
  exact all_store (m := { m with regs := m.regs.set64 .rsp (rspOf m - 8#64) }) (load_word h)

theorem into_plt (h : WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat) :
    Into (i64 (.jmp (.mem gotOperand))) k m ⟨m, Kraken.label! "__tls_get_addr"⟩ := fun P ↦ by
  have hl := load_word h.1
  rw [h.2, gotAddr, ← rip_addr (Host.addrOf (k + 1))] at hl
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
    Kraken.Effects.All]
  refine (all_load hl).trans ?_
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  exact Iff.rfl

omit [Host] in
/-- The callee's entry, seen from the pair. -/
theorem called_cur (m : MachineData) (A : BitVec 64) (ret : Int64) :
    Cur m (m.regs.get64 .rax) A (m.regs.get64 .rcx) (rspOf m - 8#64)
      (Mem.storeInt m.dmem (rspOf m - 8#64) 8 ret.toBitVec.toInt) (called m A ret) :=
  (((Cur.start m).rdi A).rsp _).dmem _

omit [Host] in
theorem sub_add8 (x : BitVec 64) : x - 8#64 + 8#64 = x := BitVec.sub_add_cancel _ _

/-- **The state after the move is one that the model can reach from the pair**, with no state of `Q` before it. -/
public theorem pair_can (H : OpenHost tb ld k kp ks) (hQ : Outside Q k kp ks) (ho : SiteOk tb ld m) (hg : GotOk m) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ ⟨movRax m tb, Host.addrOf (k + 2)⟩ := by
  have hk := H.pair
  unfold pairCode at hk
  have hp := H.plt.1
  unfold pltEntry at hp
  refine back_can hk.cons.1 (hQ k (.inl ⟨0, by decide, rfl⟩)) into_leaRip ?_
  generalize hA : (Kraken.label! ld).toBitVec = A
  have c1 := (Cur.start m).rdi A
  have r1 : rspOf (rput m .rdi A) = rspOf m := c1.at_rsp
  refine back_can hk.cons.2.cons.1 (hQ (k + 1) (.inl ⟨1, by decide, rfl⟩)) (into_call (by rw [r1, c1.mem]; exact ho.stack)) ?_
  rw [r1, show (rput m .rdi A).dmem = m.dmem from rfl]
  change Can _ Q ⟨called m A (Host.addrOf (k + 2)), _⟩ _
  have cc := called_cur m A (Host.addrOf (k + 2))
  have hret : retOf (called m A (Host.addrOf (k + 2))) = Host.addrOf (k + 2) := retOf_called _ _ _
  have rc : rspOf (called m A (Host.addrOf (k + 2))) = rspOf m - 8#64 := rspOf_called _ _ _
  have dc : reg (called m A (Host.addrOf (k + 2))) .rdi = A := rdi_called _ _ _
  have hs : SameOutside m.dmem (called m A (Host.addrOf (k + 2))).dmem (InRange (rspOf m - 8#64) 8) := sameOutside_storeInt _ _ _
  have hkp : Kept m.dmem (called m A (Host.addrOf (k + 2))).dmem := kept_storeInt _ _ _
  obtain ⟨y, hy⟩ := store_back ho.stack (Host.addrOf (k + 2)).toBitVec.toInt
  have ea : result tb (called m A (Host.addrOf (k + 2))) = tb := by
    rw [result, dc, (WordAt.of_agree (d' := (called m A (Host.addrOf (k + 2))).dmem) (hA ▸ ho.offset)
      fun i hi ↦ hs _ (hA ▸ ho.apart i hi)).2]
    exact BitVec.add_zero _
  have cm := cc.mem
  generalize called m A (Host.addrOf (k + 2)) = m1 at *
  rw [show Kraken.label! "__tls_get_addr@PLT" = Host.addrOf kp from H.plt.label (j := 0) rfl]
  refine back_can hp.cons.1 (hQ kp (.inr (.inl ⟨0, by decide, rfl⟩))) into_label ?_
  refine back_can hp.cons.2.cons.1 (hQ (kp + 1) (.inr (.inl ⟨1, by decide, rfl⟩)))
    (into_plt (WordAt.of_agree hg.word fun i hi ↦ hs _ (hg.apart i hi))) ?_
  have h := stub_can H.fn (Q := Q) (m := m1) (fun j hj ↦ hQ _ (.inr (.inr ⟨j, hj, rfl⟩)))
    (fun i hi ↦ by rw [dc, ← hA]; exact hkp _ (ho.offset.1 i hi)) (fun i hi ↦ by rw [rc]; exact hkp _ (ho.stack i hi)) hret
    (m.regs.get64 .rdi) y
  rw [ea, rc, cm, hy] at h
  have e : out m1 tb (m.regs.get64 .rdi) m.dmem = movRax m tb := by
    have h1 : Cur m tb (m.regs.get64 .rdi) (m.regs.get64 .rcx) (rspOf m) m.dmem (out m1 tb (m.regs.get64 .rdi) m.dmem) := by
      have := (((cc.rax tb).rdi (m.regs.get64 .rdi)).rsp (rspOf m1 + 8#64)).dmem m.dmem
      rw [rc, sub_add8] at this
      rw [out, rc, sub_add8]
      exact this
    exact h1.eq ((Cur.start m).rax tb)
  rwa [e] at h

/-- What one step of the lea can do, on each step relation that is the model's there. -/
public theorem pair_first (hk : (pairCode ld).IsInfixAt Host.prog k) (h7 : Host.layout.size k = 7) (P : MachineState → Prop)
    (h : step1 Host.exe ⟨m, Host.addrOf k⟩ P) : P ⟨rput m .rdi (Kraken.label! ld).toBitVec, Host.addrOf (k + 1)⟩ := by
  unfold pairCode at hk
  exact takes_interp hk.cons.1 (by omega) (fun P ↦ (into_leaRip P).mp) P h

/-- The addresses before and after 12 bytes differ. -/
public theorem after_ne (hk : (pairCode ld).IsInfixAt Host.prog k) (h7 : Host.layout.size k = 7) (h5 : Host.layout.size (k + 1) = 5) :
    Host.addrOf (k + 2) ≠ Host.addrOf k := fun h ↦ by
  rw [pair_next hk h7 h5] at h
  have := congrArg Int64.toBitVec h
  rw [Int64.toBitVec_add, show (12 : Int64).toBitVec = 12#64 from rfl] at this
  bv_omega

/-- **A run with the linker's move at one pair**, on a host with the open function. `Q` is any goal that is at no place of
the pair or of the function. The code before and after the pair is any code.

This does not cover the deployed process: the run may end at a state of `Off`, where the thread's state at the pair is
not `SiteOk`, or where the processor is inside the move. `SiteOk` and `Inside` name who could exclude each case. -/
public theorem pair_run (H : OpenHost tb ld k kp ks) (hQ : Outside Q k kp ks) {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s) :
    Eventually (siteStep (step1 Host.exe) (·.pc = Host.addrOf k) (Inside k) (MovFs0 tb))
      (fun s ↦ Q s ∨ Off (·.pc = Host.addrOf k) (fun s ↦ SiteOk tb ld s.data ∧ GotOk s.data) (Inside k) s) s := by
  refine run_sites (fun s hpc ⟨ho, hg⟩ ↦ ⟨⟨_, _, ho.self, rfl⟩, ?_⟩) h
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Host.addrOf k := hpc
  obtain rfl : w = tb.toNat := hw.2.symm.trans ho.self.2
  have hc := pair_can H hQ ho hg
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only
  rw [← pair_next H.pair H.lea H.call]
  generalize ht : (⟨movRax m tb, Host.addrOf (k + 2)⟩ : MachineState) = t at hc
  cases hc with
  | refl => exact absurd (congrArg (·.pc) ht) (after_ne H.pair H.lea H.call)
  | step _ hr hc => exact ⟨_, hr, hc⟩

/-! ## The end is outside -/

/-- Two places with an instruction between them have different addresses. -/
theorem addrOf_ne {i n j : Nat} {ins : Instr} (hn : Host.prog[n]? = some (.instr ins)) (h1 : i ≤ n) (h2 : n < j) :
    Host.addrOf i ≠ Host.addrOf j := fun h ↦ by
  have e := Host.sizeBefore_eq_of_addrOf_eq h
  have hs : 0 < Host.layout.size n := by
    unfold Kraken.Layout.size
    rw [hn]
    exact Host.layout.instrSize_pos n
  have hc : Host.exe.program[n]? = some { directive := .instr ins, size := Host.layout.size n } := by
    rw [Host.exe_getElem?, hn]; rfl
  have a := Host.exe.sizeBefore_mono h1
  have b := Host.exe.sizeBefore_mono (show n + 1 ≤ j from h2)
  have c := Kraken.Executable.sizeBefore_succ Host.exe hc
  simp only at c
  omega

/-- **An entry label is no place of a block** that starts before it or after its first instruction: `l`'s directive is at
`i`, its first instruction at `i + 1`, and `j`'s block has an instruction from `j` on. -/
public theorem entry_ne {l : Label} {i j e : Nat} {ins ins' : Instr} (hl : Kraken.label! l = Host.addrOf i)
    (hi : Host.prog[i + 1]? = some (.instr ins)) (he : Host.prog[e]? = some (.instr ins')) (hje : j ≤ e)
    (h : e < i ∨ i + 1 < j) : Kraken.label! l ≠ Host.addrOf j := by
  rw [hl]
  rcases h with h | h
  · exact fun h' ↦ addrOf_ne he hje h h'.symm
  · exact addrOf_ne hi (Nat.le_succ i) h

/-- **The end of a run is at no place of the pair or of the function**: the return address is not one, and no stop entry
is one (`entry_ne`). So `pair_run` applies to a contract with a return and stop entries. -/
public theorem outside_end {m0 : MachineData} {R : MachineData → Prop}
    (hret : ∀ j, Places k kp ks j → retOf m0 ≠ Host.addrOf j)
    (hstop : ∀ l ∈ stopEntries, ∀ j, Places k kp ks j → Kraken.label! l ≠ Host.addrOf j) :
    Outside (EndAt m0 R) k kp ks := by
  rintro j hj m (⟨h, -⟩ | ⟨l, hl, h⟩)
  · exact hret j hj h.symm
  · exact hstop l hl j hj h.symm

end

end ProverAsm.Runtime.TlsRun
