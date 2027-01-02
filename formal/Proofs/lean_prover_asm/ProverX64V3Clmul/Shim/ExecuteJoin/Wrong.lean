import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverAsm.Heavy

/-!
# Entries that the text refuses, on one host (x86-64)

Four wrong entries, each at an instruction of the pinned code, and a proper first call of each (`written_call`). `CallsCorrect` is false of each.

- **`wrong_status_refused`**: a `ret`. The call returns with status 1, which the text allows for no call, and the output not written.
- **`wrong_write_refused`**: a store of 8 bytes and the `ret` after it. The call returns with status 3, "the buffer is too small", and the right length in the output, so `ExecuteOutcome` holds; but it has changed a byte of the caller's input.
- **`wrong_wait_refused`**: the end of a function that takes RSP from RBP. The execution enters the C library's `syscall` and never comes back from it, nor to the return address of Execute. So it waits for ever at a request to the system that is not one for random bytes.
- **`wrong_rsp_refused`**: a `pop` and the `ret` after it. The call comes back to its return address with status 3 and the right output, but with RSP 8 too high.

**`waits_refused`** is the general text behind the third, on each host: an entry for which one proper call never comes to its return address is refused, if the execution enters none of the five functions inside which an end can stand (`__cxa_thread_atexit_impl`, `drain`, the two setups of the pool, `hashmap_random_keys`) and gets no null
pointer for a request for memory. It does not matter what the execution waits for: a futex wait of our own pool is such a case.

**`aborts_refused`**, on each host: an execution that aborts, also inside a dispatch (`drain`), is refused where the C library has the memory for each record of a destructor (`RecordsFit`), if it is at no handler for a failed allocation and in no
setup of the pool. So the end `record` asks for more than to be at `abort`.

In the first two and the fourth the execution stands at the return address after one to three steps, and no end of `End` is at that place or before it. An end after it does not help.

**What they do not show**: that each wrong entry is refused. In the third the wait is the model's: `syscall` is two instructions there, and its `ret` can not read the stack, as RSP is outside the mapped memory.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.Hrk (hashmapRandomKeysLabel)
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.ColdLib ProverAsm.Witness.LibHost ProverAsm.Witness.CallInput
open ProverAsm.Runtime (WordAt)
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (BackFrom Trace exists_trace)

/-! ## No end, on each host -/

/-- **The functions inside which an end can stand**, but for one at a refused request for memory. -/
def endCalls : List Label := ["__cxa_thread_atexit_impl", drainLabel, topologyInitLabel, poolInitLabel, hashmapRandomKeysLabel]

/-- These, and the one function that can refuse memory without a null pointer. -/
private def offCalls : List Label := "posix_memalign" :: endCalls

private theorem off_end {P : Label → Prop} (h : ∀ f ∈ offCalls, P f) : ∀ f ∈ endCalls, P f := fun f hf ↦ h f (List.mem_cons_of_mem _ hf)

section
variable [Host] {p : Thread} {σ : RtState} {m0 m : MachineData} {a : Args} {entry : Int64} {r : Nat → MachineState} {e : BitVec 64} {j : Nat}

/-- **No end is at the place `j`** of an execution that has entered none of `endCalls` and has been refused no request for memory. -/
theorem no_end (off : ∀ i ≤ j, ∀ f ∈ endCalls, (r i).pc ≠ Kraken.label! f) (mem : ¬ NoMemory r 0 j) : ¬ End e r j := fun h ↦ by
  have D : ∀ i ≤ j, (r i).pc ≠ Kraken.label! hashmapRandomKeysLabel := fun i hi ↦ off i hi _ (by simp [endCalls])
  cases h with
  | memory none _ => exact mem none
  | taskMemory h _ => exact off _ h.1 _ (by simp [endCalls]) h.2.1
  | record _ h =>
    rcases h with ⟨i, hi, e⟩ | ⟨i, h⟩
    · exact off i hi "__cxa_thread_atexit_impl" (by simp [endCalls]) (by rw [e])
    · exact off _ h.1 _ (by simp [endCalls]) h.2.1
  | processors _ h _ _ => exact off _ h.1 _ (by simp [endCalls]) h.2.1
  | threads _ h _ _ _ => exact off _ h.1 _ (by simp [endCalls]) h.2.1
  | refused h at_ => exact D _ h (by cases at_ with | fatal _ _ e | device _ _ e => rw [e])
  | silent h _ => obtain ⟨_, _, -, -, h1, h2, -⟩ := h; exact D _ h1 h2
  | again h _ _ => obtain ⟨_, _, -, -, h1, h2, -⟩ := h; exact D _ h1 h2

/-- What the text asks for: a place that the execution has not left before, with an end or a proper return. -/
private theorem must_come (h : CallsCorrect p entry) (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : Proper p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e) :
    ∃ j, (∀ l < j, (r l).pc ≠ retOf m) ∧ (End e r j ∨ ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r j) := by
  obtain ⟨_, h1, h2, h3⟩ := h
  obtain ⟨j, hn, hj⟩ := h3 σ _ m a (h2 _ _ _ _ _ (h1 σ m0 hS) hB) hP r e hr h0 hH
  exact ⟨j, fun l hl ↦ by have h := hn l hl; rwa [h0] at h, hj.imp_right fun ⟨K', σ', h, _⟩ ↦ ⟨K', σ', h⟩⟩

/-- **An execution that never comes to the return address is refused**, on each host, unless it enters one of `endCalls` or is refused a request for memory. -/
theorem waits_refused (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : Proper p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e)
    (never : ∀ b, (r b).pc ≠ retOf m) (off : ∀ i, ∀ f ∈ endCalls, (r i).pc ≠ Kraken.label! f) (mem : ∀ j, ¬ NoMemory r 0 j) : ¬ CallsCorrect p entry := fun h ↦ by
  obtain ⟨j, -, hE | ⟨_, _, hR⟩⟩ := must_come h hS hB hP hr h0 hH
  · exact no_end (fun i _ ↦ off i) (mem j) hE
  · exact never j hR.back.1

/-- **The C library has the memory for each record of a destructor**: a call of `calloc` for one record of 32 bytes never answers the null pointer. -/
def RecordsFit : Prop := ∀ c r : MachineState, c.pc = Kraken.label! "calloc" → reg c.data .rdi = 1 → reg c.data .rsi = 32 → Reaches c r → r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 → reg r.data .rax ≠ 0

/-- **An execution that aborts is refused where the C library refused no record**, on each host, inside a dispatch too, and whoever called `abort`. It is never at a handler for a failed allocation, and it enters no setup of the pool and
not `hashmap_random_keys`. -/
theorem aborts_refused (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : Proper p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e) (never : ∀ b, (r b).pc ≠ retOf m)
    (off : ∀ i, ∀ f ∈ [topologyInitLabel, poolInitLabel, hashmapRandomKeysLabel], (r i).pc ≠ Kraken.label! f) (handler : ∀ j, ¬ AtHandler (r j))
    (fit : RecordsFit) : ¬ CallsCorrect p entry := fun h ↦ by
  obtain ⟨j, -, hE | ⟨_, _, hR⟩⟩ := must_come h hS hB hP hr h0 hH
  · have D : ∀ i, (r i).pc ≠ Kraken.label! hashmapRandomKeysLabel := fun i ↦ off i _ (by simp)
    cases hE with
    | memory _ h => exact handler j h
    | taskMemory _ h => exact handler j h
    | record h _ =>
      obtain ⟨-, -, c, r, -, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.2
      exact fit c r h1 h2 h3 h4 h5 h6 h7
    | processors _ h _ _ => exact off _ _ (by simp) h.2.1
    | threads _ h _ _ _ => exact off _ _ (by simp) h.2.1
    | refused _ at_ => exact D _ (by cases at_ with | fatal _ _ e | device _ _ e => rw [e])
    | silent h _ => obtain ⟨_, _, -, -, -, h2, -⟩ := h; exact D _ h2
    | again h _ _ => obtain ⟨_, _, -, -, -, h2, -⟩ := h; exact D _ h2
  · exact never j hR.back.1

/-- **If the execution comes to the return address at `J`, first there, it has to return properly there.** -/
private theorem must_return {J : Nat} (h : CallsCorrect p entry) (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : Proper p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e)
    (at_ : (r J).pc = retOf m) (first : ∀ i < J, (r i).pc ≠ retOf m) (off : ∀ i ≤ J, ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (rax : ∀ i ≤ J, reg (r i).data .rax ≠ 0#64) : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r J := by
  obtain ⟨j, hn, hj⟩ := must_come h hS hB hP hr h0 hH
  have hle : j ≤ J := Nat.le_of_not_lt fun hlt ↦ hn J hlt at_
  rcases hj with hE | ⟨K', σ', hR⟩
  · exact absurd hE (no_end (fun i hi ↦ off_end (off i (Nat.le_trans hi hle))) fun ⟨a, b, _, hab, hb, _, _, h⟩ ↦
      h.elim (fun h ↦ rax b (Nat.le_trans hb hle) h.2) fun h ↦ off a (by omega) _ List.mem_cons_self h.1)
  · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact absurd hR.back.1 (first j hlt)
    · exact ⟨K', σ', hR⟩

/-- An execution takes the step that the code has. -/
private theorem trace_step {i : Nat} {s t : MachineState} (hr : Trace r) (hi : r i = s) (h : step1 Host.exe s (· = t)) : r (i + 1) = t := by
  subst hi
  rcases hr i with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1 _ h
  · exact absurd ⟨_, h⟩ h1

/-- `pop r`. -/
private theorem pop_step {m : MachineData} {k : Nat} {g : Reg64} {v : BitVec 64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low g .W64)))))) (hw : WordAt m.dmem (rspOf m) 8 v.toNat) (hn : NoWrap (rspOf m) 8) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (· = ⟨{ m with regs := (m.regs.set64 .rsp (rspOf m + 8)).set64 g v }, Host.addrOf (k + 1)⟩) := by
  refine step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = _)) (step1In_at hd ?_)) fun _ h ↦ h.1
  obtain ⟨i, hi, hv⟩ := loadInt_word hw
  simp only [Instr.interp, Kraken.X64.Operation.interp, MachineData.load, MachineData.set, AllIn]
  refine allIn_read hn (fun _ _ ↦ trivial) ?_
  have hi' : Mem.loadInt m.dmem (m.regs.get64 .rsp) Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  have hv' : BitVec.ofInt Width.W64.bits i = v := hv
  rw [hv']
  rfl

/-- A `ret` that can not read the stack takes no step. -/
private theorem ret_stuck {m : MachineData} {k : Nat} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : (m.dmem.get? (rspOf m)).isNone) : ∀ Q, ¬ step1 Host.exe ⟨m, Host.addrOf k⟩ Q := fun Q h ↦ by
  have hz : 0 < Host.layout.size k := by
    unfold Kraken.Layout.size
    rw [hd]
    exact Host.layout.instrSize_pos k
  rw [step_at hd hz] at h
  have hl : Mem.loadInt m.dmem (m.regs.get64 .rsp) Width.W64.bytes = none := by
    unfold Mem.loadInt Mem.loadBytes
    have h0 : m.dmem.get? (rspOf m) = none := Option.isNone_iff_eq_none.1 hm
    have h0 : m.dmem.get? (m.regs.get64 .rsp + BitVec.ofNat 64 0) = none := by rw [BitVec.add_zero]; exact h0
    have h0 : m.dmem[m.regs.get64 .rsp]? = none := by rw [BitVec.add_zero] at h0; exact h0
    simp [List.range_succ_eq_map, h0]
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, MachineData.load, hl] at h
  simp only [Kraken.Effects.All] at h
  unfold Kraken.require_access at h
  dsimp only at h
  split at h <;> simp only [Kraken.Effects.All] at h

end

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-! ## Addresses -/

private abbrev prog2 : Program := PlaceHost.placeProg Place.All.codes CallLabels.callLabels ++ lib2

private theorem bytes_mono (p : Program) (a b : Nat) : SeqHost.bytes (p.take a) ≤ SeqHost.bytes (p.take (a + b)) := by
  rw [List.take_add, SeqHost.bytes_append]
  omega

private theorem bytes_instr {p : Program} {k : Nat} {i : Instr} (h : p[k]? = some (.instr i)) : SeqHost.bytes (p.take (k + 1)) = SeqHost.bytes (p.take k) + 4 := by
  rw [List.take_add_one, h, SeqHost.bytes_append]
  rfl

private theorem bytes_label {p : Program} {k : Nat} {l : Label} (h : p[k]? = some (.label l)) : SeqHost.bytes (p.take (k + 1)) = SeqHost.bytes (p.take k) := by
  rw [List.take_add_one, h, SeqHost.bytes_append]
  rfl

/-- A label is at the address of the directive after it. -/
private theorem addr_label {k : Nat} {l : Label} (h : Host.prog[k]? = some (.label l)) : Host.addrOf k = Host.addrOf (k + 1) := by
  refine Int64.toBitVec_inj.1 (BitVec.eq_of_toNat_eq ?_)
  rw [(addr_low k).1, (addr_low (k + 1)).1]
  exact (bytes_label (p := prog2) h).symm

/-- Two instructions at one address are one. -/
private theorem addr_inj {a b : Nat} {i i' : Instr} (ha : Host.prog[a]? = some (.instr i)) (hb : Host.prog[b]? = some (.instr i')) (h : Host.addrOf a = Host.addrOf b) : a = b := by
  have e : SeqHost.bytes (prog2.take a) = SeqHost.bytes (prog2.take b) := (addr_low a).1.symm.trans ((congrArg (fun a : Int64 ↦ a.toBitVec.toNat) h).trans (addr_low b).1)
  have s1 := bytes_instr (p := prog2) ha
  have s2 := bytes_instr (p := prog2) hb
  rcases Nat.lt_trichotomy a b with hlt | rfl | hlt
  · have := bytes_mono prog2 (a + 1) (b - (a + 1))
    rw [show a + 1 + (b - (a + 1)) = b by omega] at this
    omega
  · rfl
  · have := bytes_mono prog2 (b + 1) (a - (b + 1))
    rw [show b + 1 + (a - (b + 1)) = a by omega] at this
    omega

/-- A directive of a placed function. -/
private theorem placed_get {F : List Directive} {k j : Nat} {d : Directive} (h : Placed F k) (hj : F[j]? = some d) : Host.prog[k + j]? = some d := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.isInfixAt_iff_getElem?.1 h.1 j hl).trans (congrArg some e)

/-- Each of these functions is in the program, and begins with its label and an instruction. -/
private theorem calls_in : ∀ f ∈ offCalls, ∃ k i, Host.prog[k]? = some (.label f) ∧ Host.prog[k + 1]? = some (.instr i) ∧ Kraken.label! f = Host.addrOf k := fun f hf ↦ by
  have key : ∀ {F : List Directive} {i : Instr}, F[0]? = some (.label f) → F[1]? = some (.instr i) → (∃ k, Placed F k) → ∃ k i, Host.prog[k]? = some (.label f) ∧ Host.prog[k + 1]? = some (.instr i) ∧ Kraken.label! f = Host.addrOf k :=
    fun h0 h1 ⟨k, hk⟩ ↦ ⟨k, _, placed_get hk h0, placed_get hk h1, hk.label h0⟩
  simp only [offCalls, endCalls, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, hc⟩ := libc_in
    exact key rfl rfl ⟨_, ProverX64V3Clmul.Trace.Append.Placed.infix hc (in_libc (i := 41) (b := pm0) rfl) (by simp [pm0])⟩
  · obtain ⟨_, hc⟩ := libc_in
    exact key rfl rfl ⟨_, ProverX64V3Clmul.Trace.Append.Placed.infix hc (in_libc (i := 56) (b := cxa) rfl) (by simp [cxa])⟩
  · exact key rfl rfl drain_in
  · exact key rfl rfl topoEntry_in
  · exact key rfl rfl poolEntry_in
  · exact key rfl rfl (placed2 (f := Place.Isa1.fLinuxHashmapRandomKeys) (in_Isa1 (List.mem_of_getElem? (i := 25) rfl)))

private theorem noCode_off : ∀ f ∈ offCalls, noCode ≠ Kraken.label! f := fun f hf ↦ by
  obtain ⟨k, _, -, -, e⟩ := calls_in f hf
  exact e ▸ noCode_ne k

/-- An instruction that does not follow the label of one of these functions is not at the entry of one. -/
private theorem instr_off {q : Nat} {i : Instr} {d : Directive} (h : Host.prog[q + 1]? = some (.instr i)) (hp : Host.prog[q]? = some d) (hd : ∀ f ∈ offCalls, d ≠ .label f) : ∀ f ∈ offCalls, Host.addrOf (q + 1) ≠ Kraken.label! f := fun f hf he ↦ by
  obtain ⟨k, _, h0, h1, e⟩ := calls_in f hf
  rw [e, addr_label h0] at he
  obtain rfl := Nat.add_right_cancel (addr_inj h h1 he)
  exact hd f hf (Option.some.inj (hp.symm.trans h0))

private theorem instr_ne {i : Instr} : ∀ f ∈ offCalls, (Kraken.Directive.instr i : Directive) ≠ .label f := fun _ _ h ↦ by cases h

/-! ## The steps -/

/-- **The code of a small function**: a store through RDI, then a return. -/
private theorem mount_in : ∃ k, Placed ProverX64V3Clmul.Runtime.CgroupMount0.code k :=
  placed2 (f := Place.Runtime1.fCgroupMount0) (in_Runtime1 (List.mem_of_getElem? (i := 5) rfl))

/-- The state after the return from `m`. -/
private def after (m : MachineData) : MachineState := ⟨{ m with regs := m.regs.set64 .rsp (rspOf m + 8) }, noCode⟩

private theorem ret_step {m : MachineData} {k : Nat} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : Mapped m.dmem (rspOf m) 8) (hw : NoWrap (rspOf m) 8) (hret : retOf m = noCode) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (· = after m) :=
  step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = after m)) (retq_step hd hm hw (fun _ _ ↦ trivial) (by rw [hret]; rfl))) fun _ h ↦ h.1

/-! ## The state -/

section
variable {s v b w : BitVec 64} {n : Nat}

/-- The state at the call. -/
private abbrev mC (s v b w : BitVec 64) (n : Nat) : MachineData := mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v b w n

private theorem ret_word {d d' : DataMem} (h : d = wrote d' n w) {k : Nat} (hk : k + 8 ≤ 16) {m : MachineData} (hm : m.dmem = d) (hs : rspOf m = 0x40000008#64 + BitVec.ofNat 64 k) : retOf m = noCode := by
  refine retOf_word ?_
  rw [hm, h, hs]
  exact wrote_ret _ _ _ hk

private theorem ret_mapped (k : Nat) (hk : k + 8 ≤ 16) : Mapped (mC s v b w n).dmem (0x40000008#64 + BitVec.ofNat 64 k) 8 := (wrote_ret _ n w hk).1

end

/-! ## A wrong status -/

/-- **An entry that returns a wrong status at once does not meet the text**: a proper first call of it returns, with status 1. -/
theorem wrong_status_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 1) ∧ status (r 1).data = 1 ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, hret, c7, -, -, -, -, -, hm, -⟩ := written_call 1 0 0 0 0
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 8)⟩
  obtain ⟨e, he⟩ := c7 r hr
  rw [← hret] at he
  have h1 : r 1 = after m := trace_step hr h0 (ret_step d8 (by rw [hm]; exact ret_mapped 0 (by decide)) (by rw [hm]; show (0x40000008#64).toNat + 8 ≤ 2 ^ 64; decide) hret)
  have back : BackFrom m (r 1) := by rw [h1]; exact ⟨hret.symm, by rw [hm]; rfl⟩
  have st : status (r 1).data = 1 := by rw [h1, hm]; rfl
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, fun h ↦ ?_⟩
  have cases1 : ∀ {P : Nat → Prop}, P 0 → P 1 → ∀ i ≤ 1, P i := fun h0 h1 i hi ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, h1]
  have R : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r 1 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 1) back.1 (fun i hi ↦ ?_) (cases1 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d8 d7 instr_ne) (by rw [h1]; exact noCode_off))
      (cases1 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)) (by rw [h1, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)))
    obtain rfl : i = 0 := by omega
    rw [h0, hret]
    exact (noCode_ne _).symm
  obtain ⟨_, _, R⟩ := R
  have O := R.outcome
  rw [st] at O
  rcases O with ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨_, ⟨h, -⟩, -⟩ <;> exact absurd h (by decide)

/-! ## A byte outside -/

section

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

private theorem mem_used (a b : E) : ∃ m, ((Exec.Mem.mk #[] #[] #[] #[] 2).put 0 a).bind (·.put 1 b) = .ok m ∧ m.used = 2 := ⟨_, rfl, rfl⟩

/-- The result of the input's execution is short. -/
private theorem short_result : ∃ ex, wInput.execution = .ok ex ∧ 0 < (executionWords ex).length ∧ (executionWords ex).length < 2 ^ 64 := by
  obtain ⟨ex, h, hl⟩ : ∃ ex : Execution wInput.prog, Exec.execute wInput.prog wInput.input wInput.adv = .ok ex ∧ ex.logMemorySize = 1 := by
    obtain ⟨C, hC, hs⟩ := ctx_w
    obtain ⟨m, hm, hu⟩ := mem_used wInput.input.word0 wInput.input.word1
    unfold Exec.execute
    rw [hC]
    simp only [bind, Except.bind] at hm ⊢
    rw [ite_eq_right (show ¬ Exec.maxCells ≤ wInput.adv.mainFrame by decide)]
    simp only [pure, Except.pure]
    rw [show max wInput.adv.mainFrame 2 = 2 from rfl]
    simp only [hm, Except.mapError]
    rw [loop_end C _ _ ⟨by rw [hs], rfl⟩]
    refine ⟨_, rfl, ?_⟩
    show Nat.log2 m.used.nextPowerOfTwo = 1
    rw [hu]
    decide +kernel
  refine ⟨ex, h, ?_⟩
  obtain ⟨κ, mem, c⟩ := ex
  obtain rfl : κ = 1 := hl
  simp [executionWords, limbWords]

end

/-- **The right outcome with status 3**, in a memory that has the caller's words in the output. -/
private theorem short_outcome {buf w : BitVec 64} {ex : LeanVM.Semantics.Execution wInput.prog} {d : DataMem} (hex : wInput.execution = .ok ex) (n0 : 0 < (executionWords ex).length) (hn : (executionWords ex).length < 2 ^ 64)
    (keep : ∀ q : BitVec 64, 0x28000300 ≤ q.toNat → d.get? q = (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length w).get? q) : ExecuteOutcome wInput 0x28000300#64 buf 0 d 3 := by
  refine .inr (.inl ⟨rfl, _, n0, ?_, .inl ⟨ex, hex, rfl⟩⟩)
  have W := wrote_out (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) w hn
  have h8 : ∀ {v i : Nat}, i < (leBytes 8 v).length → i < 8 := fun h ↦ by simpa [leBytes] using h
  refine ⟨⟨W.1.1, fun i hi ↦ (keep _ ?_).trans (W.1.2.1 i hi), W.1.2.2⟩, ⟨W.2.1, fun i hi ↦ (keep _ ?_).trans (W.2.2.1 i hi), W.2.2.2⟩⟩
  · have hi := h8 hi
    show 0x28000300 ≤ (0x28000300#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat
    bv_omega
  · have hi := h8 hi
    show 0x28000300 ≤ (0x28000300#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i).toNat
    bv_omega

/-- **An entry that returns properly but for one write does not meet the text**: a proper first call of it returns with status 3 and the right length, so the outcome is right, and it has changed a byte of the caller's input. -/
theorem wrong_write_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 2) ∧ status (r 2).data = 3 ∧ ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 ∧ (∃ q, a.R q ∧ (r 2).data.dmem.get? q ≠ m.dmem.get? q) ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d6 := placed_get hk (j := 6) rfl
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨ex, hex, n0, hn⟩ := short_result
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length 0).get? 0x28000020#64 := by
    by_cases h : some (0 : UInt8) = (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length 0).get? 0x28000020#64
    · exact ⟨1, fun h' ↦ absurd (h'.trans h.symm) (by decide)⟩
    · exact ⟨0, h⟩
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, hret, c7, -, ax, aR, ab, ac, hm, -⟩ := written_call 3 v 0 0 (executionWords ex).length
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 7)⟩
  obtain ⟨e, he⟩ := c7 r hr
  rw [← hret] at he
  have hs : rspOf m = 0x40000008#64 := by rw [hm]; rfl
  have hq : a.R 0x28000020#64 := by
    rw [aR]
    unfold argR
    decide
  have hsome : (m.dmem.get? 0x28000020#64).isSome := by
    rw [hm]
    refine (wrote_some _).trans ?_
    rw [FirstCall.dX_get, ite_eq_left (by decide)]
    rfl
  have hmap : Mapped m.dmem 0x28000020#64 8 := by
    rw [hm]
    refine fun i hi ↦ (wrote_some _).trans ?_
    rw [FirstCall.dX_get, ite_eq_left (by bv_omega)]
    rfl
  -- the store, and the return after it
  let m1 : MachineData := { m with dmem := put m.dmem 0x28000020#64 v }
  have far : ∀ q, ¬ InRange 0x28000020#64 8 q → m1.dmem.get? q = m.dmem.get? q := fun q h ↦ put_out h
  have words : ∀ {k' : Nat}, k' + 8 ≤ 16 → ProverAsm.Runtime.WordAt m1.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := fun {k'} hk' ↦ by
    have h : ProverAsm.Runtime.WordAt m.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := by rw [hm]; exact wrote_ret _ _ _ hk'
    refine h.of_agree fun i hi ↦ far _ fun hx ↦ ?_
    unfold InRange at hx
    bv_omega
  have hret1 : retOf m1 = noCode := retOf_word (by show ProverAsm.Runtime.WordAt m1.dmem (rspOf m) 8 _; rw [hs]; exact words (k' := 0) (by decide))
  have h1 : r 1 = ⟨m1, Host.addrOf (k + 7 + 1)⟩ := trace_step hr h0 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m1, Host.addrOf (k + 7 + 1)⟩))
    (store_step d7 (a := 0x28000020#64) (fun _ ↦ by rw [base_addr, hm]; rfl) hmap (by unfold NoWrap; decide) (fun _ _ ↦ trivial) (by
      have e : m.regs.get64 .rdx = v := by rw [hm]; rfl
      rw [e]))) fun _ h ↦ h.1)
  have h2 : r 2 = after m1 := trace_step hr h1 (ret_step d8 (by show Mapped m1.dmem (rspOf m) 8; rw [hs]; exact (words (k' := 0) (by decide)).1) (by show (rspOf m).toNat + 8 ≤ 2 ^ 64; rw [hs]; decide) hret1)
  have back : BackFrom m (r 2) := by rw [h2]; exact ⟨hret.symm, rfl⟩
  have st : status (r 2).data = 3 := by rw [h2]; show status m = 3; rw [hm]; rfl
  have hd : (r 2).data.dmem = m1.dmem := by rw [h2]; rfl
  have changed : (r 2).data.dmem.get? 0x28000020#64 ≠ m.dmem.get? 0x28000020#64 := by
    have h := (put_word m.dmem 0x28000020#64 v).byte (i := 0) (by decide)
    rw [show 0x28000020#64 + BitVec.ofNat 64 0 = 0x28000020#64 by decide] at h
    rw [hd]
    refine fun h' ↦ hv ?_
    rw [← h, h', hm]
    rfl
  have out : ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 := by
    rw [ax, ac, show reg m .rsi = 0x28000300#64 by rw [hm]; rfl]
    refine short_outcome (w := 0) hex n0 hn fun q h ↦ ?_
    rw [hd, far q (fun hx ↦ by unfold InRange at hx; bv_omega), hm]
    rfl
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, out, ⟨_, hq, changed⟩, fun h ↦ ?_⟩
  have cases2 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ i ≤ 2, P i := fun h0 h1 h2 i hi ↦ by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  have hax : reg m .rax ≠ 0#64 := by rw [hm]; exact (by decide : (3#64 : BitVec 64) ≠ 0#64)
  have R : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r 2 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 2) back.1 (fun i hi ↦ ?_)
      (cases2 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d7 d6 instr_ne) (by rw [h1]; exact instr_off d8 d7 instr_ne) (by rw [h2]; exact noCode_off))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [h1]; exact hax) (by rw [h2]; exact hax))
    rw [hret]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; exact (noCode_ne _).symm
    · rw [h1]; exact (noCode_ne _).symm
  obtain ⟨_, _, R⟩ := R
  refine changed (R.memory _ fun hx ↦ ?_)
  have hc := c6.own _ (.inl hq)
  rcases hx with hx | hx | hx | hx | hx
  · refine hx.elim (fun hx ↦ ?_) (c6.apart.1 _ hq).2.1
    rw [show reg m .rsi = 0x28000300#64 by rw [hm]; rfl] at hx
    exact absurd (show (0x28000020#64 - (0x28000300#64 + BitVec.ofNat 64 16)).toNat < 16 from hx) (by decide)
  · exact (c6.apart.1 _ hq).2.2 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact hc.1 hx
  · exact hc.2 hx
  · exact ProverAsm.Runtime.not_none_of_some hsome hx

/-! ## A wait for ever -/

/-- The function at the place `b` of the directory at the place `a`. -/
private theorem listed_in {a b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  list2 (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The end of a function with a frame pointer**: RSP from RBP, two `pop`, `vzeroupper`, `ret`. -/
private theorem frame_in : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code k :=
  listed_in (a := 6) (b := 2) rfl rfl

private theorem syscall_in : ∃ k, Placed syscallCode k := by
  obtain ⟨_, hc⟩ := libc_in
  exact ⟨_, ProverX64V3Clmul.Trace.Append.Placed.infix hc (in_libc (i := 16) (b := sysc) rfl) (by simp [syscallCode])⟩

/-- Mapped bytes hold some word. -/
private theorem some_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : ∃ v : BitVec 64, WordAt d a 8 v.toNat := by
  refine ⟨BitVec.ofNat 64 (wordOf d a 8), h, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow d a 8)]

/-- **An entry that waits for ever does not meet the text**: a proper first call of it enters the C library's `syscall` at the place 5 and never comes back from there, nor to the return address of Execute. -/
theorem wrong_wait_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    (r 5).pc = Kraken.label! "syscall" ∧ (∀ b, 5 < b → ¬ BackFrom (r 5).data (r b)) ∧ (∀ b, (r b).pc ≠ retOf m) ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := frame_in
  obtain ⟨s, hs⟩ := syscall_in
  have d0 := placed_get hk (j := 318) rfl
  have d1 := placed_get hk (j := 319) rfl
  have d2 := placed_get hk (j := 320) rfl
  have d3 := placed_get hk (j := 321) rfl
  have d4 := placed_get hk (j := 322) rfl
  have d5 := placed_get hk (j := 323) rfl
  have t0 := placed_get hs (j := 0) rfl
  have t1 := placed_get hs (j := 1) rfl
  have t2 := placed_get hs (j := 2) rfl
  have hl : Kraken.label! "syscall" = Host.addrOf s := hs.label (j := 0) rfl
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, hret, c7, -, -, -, -, -, hm, -⟩ := written_call 1 1 0x40000FF0 (Kraken.label! "syscall").toBitVec 0
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 319)⟩
  obtain ⟨e, he⟩ := c7 r hr
  rw [← hret] at he
  have map : ∀ {A : Nat}, A + 8 ≤ 0x40001000 → Mapped m.dmem (BitVec.ofNat 64 A) 8 := fun h i hi ↦ by
    rw [hm]
    exact (wrote_some _).trans (FirstCall.dX_mapped h i hi)
  obtain ⟨v1, w1⟩ := some_word (map (A := 0x40000FE8) (by decide))
  obtain ⟨v2, w2⟩ := some_word (map (A := 0x40000FF0) (by decide))
  have w3 : WordAt m.dmem 0x40000FF8#64 8 (Kraken.label! "syscall").toBitVec.toNat := by rw [hm]; exact wrote_word _ _ _
  have rax : reg m .rax = 1#64 := by rw [hm]; rfl
  have rdx : reg m .rdx = 1#64 := by rw [hm]; rfl
  -- the seven states
  let m1 : MachineData := { m with regs := m.regs.set64 .rsp 0x40000FE8#64 }
  let m2 : MachineData := { m1 with regs := (m1.regs.set64 .rsp (rspOf m1 + 8)).set64 .rbx v1 }
  let m3 : MachineData := { m2 with regs := (m2.regs.set64 .rsp (rspOf m2 + 8)).set64 .rbp v2 }
  let m4 : MachineData := { m3 with zmms := m3.zmms.zeroUpper }
  let m5 : MachineData := { m4 with regs := m4.regs.set64 .rsp (rspOf m4 + 8) }
  let m6 : MachineData := { m5 with regs := m5.regs.set64 .rax (m5.regs.get64 .rdx) }
  have h1 : r 1 = ⟨m1, Host.addrOf (k + 320)⟩ := trace_step hr h0 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m1, Host.addrOf (k + 320)⟩))
    (lea_step d1 (v := 0x40000FE8#64) (fun _ ↦ by rw [base_addr, hm]; rfl) rfl)) fun _ h ↦ h.1)
  have h2 : r 2 = ⟨m2, Host.addrOf (k + 321)⟩ := trace_step hr h1 (pop_step d2 w1 (by show (0x40000FE8#64).toNat + 8 ≤ 2 ^ 64; decide))
  have h3 : r 3 = ⟨m3, Host.addrOf (k + 322)⟩ := trace_step hr h2 (pop_step d3 w2 (by show (0x40000FF0#64).toNat + 8 ≤ 2 ^ 64; decide))
  have h4 : r 4 = ⟨m4, Host.addrOf (k + 323)⟩ := trace_step hr h3 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m4, Host.addrOf (k + 323)⟩))
    (step1In_at d4 (by simp only [Instr.interp, AvxOperation.interp, AllIn]; rfl))) fun _ h ↦ h.1)
  have r4 : retOf m4 = Kraken.label! "syscall" := (retOf_word (m := m4) (x := (Kraken.label! "syscall").toBitVec) w3).trans (Int64.ofBitVec_toBitVec _)
  have h5 : r 5 = ⟨m5, Host.addrOf s⟩ := trace_step hr h4 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m5, Host.addrOf s⟩))
    (retq_step d5 w3.1 (by show (0x40000FF8#64).toNat + 8 ≤ 2 ^ 64; decide) (fun _ _ ↦ trivial) (by rw [r4, hl]))) fun _ h ↦ h.1)
  have h5' : r 5 = ⟨m5, Host.addrOf (s + 1)⟩ := by rw [h5]; exact congrArg (fun a ↦ (⟨m5, a⟩ : MachineState)) (addr_label t0)
  have h6 : r 6 = ⟨m6, Host.addrOf (s + 2)⟩ := trace_step hr h5' (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m6, Host.addrOf (s + 2)⟩)) (movr_step t1 rfl)) fun _ h ↦ h.1)
  have stuck : ∀ Q, ¬ step1 Host.exe (r 6) Q := by
    rw [h6]
    refine ret_stuck t2 ?_
    show (m.dmem.get? 0x40001000#64).isNone = true
    have h := wrote_some (G := Place.All.slotOf) (C := PlaceCells.startOf Place.All.cellsAt) (n := 0) (w := (Kraken.label! "syscall").toBitVec) 0x40001000#64
    rw [FirstCall.dX_get, ite_eq_right (by decide)] at h
    rw [hm]
    exact Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun hx ↦ absurd (hx.symm.trans h) (by decide))
  have tail : ∀ b, 6 ≤ b → r b = ⟨m6, Host.addrOf (s + 2)⟩ := fun b hb ↦ (hr.stays stuck b hb).trans h6
  have all : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → (∀ b, 6 ≤ b → P b) → ∀ b, P b := fun h0 h1 h2 h3 h4 h5 h6 b ↦ by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | h : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ 6 ≤ b := by omega
    exacts [h0, h1, h2, h3, h4, h5, h6 b h]
  have never : ∀ b, (r b).pc ≠ retOf m := by
    rw [hret]
    exact all (by rw [h0]; exact (noCode_ne _).symm) (by rw [h1]; exact (noCode_ne _).symm) (by rw [h2]; exact (noCode_ne _).symm) (by rw [h3]; exact (noCode_ne _).symm) (by rw [h4]; exact (noCode_ne _).symm)
      (by rw [h5]; exact (noCode_ne _).symm) fun b hb ↦ by rw [tail b hb]; exact (noCode_ne _).symm
  have lab : ∀ {l : Label}, l ∉ offCalls → ∀ f ∈ offCalls, (Kraken.Directive.label l : Directive) ≠ .label f := fun h f hf e ↦ h ((Kraken.Directive.label.inj e) ▸ hf)
  have offs : ∀ b, ∀ f ∈ offCalls, (r b).pc ≠ Kraken.label! f := all (by rw [h0]; exact instr_off d1 d0 (lab (by decide +kernel))) (by rw [h1]; exact instr_off d2 d1 instr_ne) (by rw [h2]; exact instr_off d3 d2 instr_ne) (by rw [h3]; exact instr_off d4 d3 instr_ne)
      (by rw [h4]; exact instr_off d5 d4 instr_ne) (by rw [h5']; exact instr_off t1 t0 (lab (by decide +kernel))) fun b hb ↦ by rw [tail b hb]; exact instr_off t2 t1 instr_ne
  have raxs : ∀ b, reg (r b).data .rax ≠ 0#64 := all (P := fun b ↦ reg (r b).data .rax ≠ 0#64) (by rw [h0]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h1]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h2]; show reg m .rax ≠ _; rw [rax]; decide)
      (by rw [h3]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h4]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h5]; show reg m .rax ≠ _; rw [rax]; decide) (fun b hb ↦ by rw [tail b hb]; show reg m .rdx ≠ _; rw [rdx]; decide)
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, by rw [h5, hl], fun b hb hx ↦ ?_, never, waits_refused c4 c5 c6 hr h0 he never (fun b ↦ off_end (offs b)) fun j ⟨a, b, _, _, _, _, _, h⟩ ↦ h.elim (fun h ↦ raxs b h.2) fun h ↦ offs a _ List.mem_cons_self h.1⟩
  have h := hx.2
  rw [tail b hb, h5] at h
  exact absurd (show (0x40001000#64 : BitVec 64) = 0x40001000#64 + 8#64 from h) (by decide)

/-! ## A wrong RSP -/

/-- **The end of `cpu::execute::execute`**: an `add` to RSP, `pop`, `ret`. -/
private theorem core_in : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecute.code k :=
  listed_in (a := 2) (b := 7) rfl rfl

/-- **An entry that comes back with a wrong RSP does not meet the text**: a proper first call of it is at its return address after two steps, with status 3 and the right output, and RSP is 8 too high. -/
theorem wrong_rsp_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    (r 2).pc = retOf m ∧ rspOf (r 2).data = rspOf m + 16#64 ∧ status (r 2).data = 3 ∧ ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := core_in
  have d3 := placed_get hk (j := 13) rfl
  have d4 := placed_get hk (j := 14) rfl
  have d5 := placed_get hk (j := 15) rfl
  obtain ⟨ex, hex, n0, hn⟩ := short_result
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, hret, c7, -, ax, aR, ab, ac, hm, -⟩ := written_call 3 0 0 0 (executionWords ex).length
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 14)⟩
  obtain ⟨e, he⟩ := c7 r hr
  rw [← hret] at he
  have hs : rspOf m = 0x40000008#64 := by rw [hm]; rfl
  have words : ∀ {k' : Nat}, k' + 8 ≤ 16 → WordAt m.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := fun hk' ↦ by rw [hm]; exact wrote_ret _ _ _ hk'
  let m1 : MachineData := { m with regs := (m.regs.set64 .rsp (rspOf m + 8)).set64 .rbx (BitVec.allOnes 64) }
  have hs1 : rspOf m1 = 0x40000010#64 := by show rspOf m + 8#64 = _; rw [hs]; decide
  have hret1 : retOf m1 = noCode := retOf_word (by rw [hs1]; exact words (k' := 8) (by decide))
  have h1 : r 1 = ⟨m1, Host.addrOf (k + 15)⟩ := trace_step hr h0 (pop_step d4 (by rw [hs]; exact words (k' := 0) (by decide)) (by unfold NoWrap; rw [hs]; decide))
  have h2 : r 2 = after m1 := trace_step hr h1 (ret_step d5 (by rw [hs1]; exact (words (k' := 8) (by decide)).1) (by unfold NoWrap; rw [hs1]; decide) hret1)
  have rsp2 : rspOf (r 2).data = rspOf m + 16#64 := by rw [h2]; show rspOf m1 + 8#64 = _; rw [hs1, hs]; decide
  have at_ : (r 2).pc = retOf m := by rw [h2, hret]; rfl
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, at_, rsp2, by rw [h2]; show status m = 3; rw [hm]; rfl, ?_, fun h ↦ ?_⟩
  · rw [ax, ac, show reg m .rsi = 0x28000300#64 by rw [hm]; rfl]
    refine short_outcome (w := 0) hex n0 hn fun q _ ↦ ?_
    rw [h2]
    show m.dmem.get? q = _
    rw [hm]
    rfl
  have hax : reg m .rax ≠ 0#64 := by rw [hm]; exact (by decide : (3#64 : BitVec 64) ≠ 0#64)
  have cases2 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ i ≤ 2, P i := fun h0 h1 h2 i hi ↦ by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  have R : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r 2 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 2) at_ (fun i hi ↦ ?_)
      (cases2 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d4 d3 instr_ne) (by rw [h1]; exact instr_off d5 d4 instr_ne) (by rw [h2]; exact noCode_off))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [h1]; exact hax) (by rw [h2]; exact hax))
    rw [hret]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; exact (noCode_ne _).symm
    · rw [h1]; exact (noCode_ne _).symm
  obtain ⟨_, _, R⟩ := R
  have h := R.back.2
  rw [rsp2, hs] at h
  exact absurd h (by decide)

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.waits_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.aborts_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_status_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_write_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_wait_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_rsp_refused
