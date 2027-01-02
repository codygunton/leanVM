import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Witness.ModelLibrary
import ProverAsm.Heavy

/-!
# Entries that the text refuses, on one host (x86-64)

Four wrong entries, each at an instruction of the pinned code, and a proper first call of each (`written_call`). `CallsCorrect` is false of each.

- **`wrong_status_refused`**: a `ret`. The call returns with status 1, which the text allows for no call, and the output not written.
- **`wrong_write_refused`**: a store of 8 bytes and the `ret` after it. The call returns with status 3, "the buffer is too small", and the right length in the output, so `ExecuteOutcome` holds; but it has changed a byte of the caller's input.
- **`wrong_wait_refused`**: the end of a function that takes RSP from RBP. The execution enters the C library's `syscall` and never comes back from it, nor to the return address of Execute. So it waits for ever at a request to the system that is not one for random bytes.
- **`wrong_rsp_refused`**: a `pop` and the `ret` after it. The call comes back to its return address with status 3 and the right output, but with RSP 8 too high.

**`waits_refused`** is the general text behind the third, on each host: an entry for which one proper call never comes to its return address is refused, if the execution enters none of the four functions inside which an end can stand (`drain`, the two setups of the pool, `hashmap_random_keys`) and gets no null
pointer for a request for memory. It does not matter what the execution waits for: a futex wait of our own pool is such a case.

In the first two and the fourth the execution stands at the return address after one to three steps, and no end of `End` is at that place or before it. An end after it does not help.

**What they do not show**: that each wrong entry is refused. In the third the wait is the model's: RSP is outside the mapped memory at the request, so no contract speaks of it, and among the answers of the model's library is the state itself.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.Hrk (hashmapRandomKeysLabel)
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.ColdLib ProverAsm.Witness.LibHost ProverAsm.Witness.CallInput
open ProverAsm.Runtime (WordAt)
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverAsm.Witness.EntryProve (tbP)
open ProverX64V3Clmul.DispKit (BackFrom Trace trace_exists)

/-! ## No end, on each host -/

/-- **The functions inside which an end can stand**, but for one at a refused request for memory. -/
def endCalls : List Label := [drainLabel, topologyInitLabel, poolInitLabel, hashmapRandomKeysLabel]

/-- These, and the one function that can refuse memory without a null pointer. -/
def offCalls : List Label := "posix_memalign" :: endCalls

theorem off_end {P : Label → Prop} (h : ∀ f ∈ offCalls, P f) : ∀ f ∈ endCalls, P f := fun f hf ↦ h f (List.mem_cons_of_mem _ hf)

section
variable [Host] {p : Thread} {σ : RtState} {m0 m : MachineData} {a : Args} {entry : Int64} {r : Nat → MachineState} {e : BitVec 64} {j : Nat}

/-- **No end is at the place `j`** of an execution that has entered none of `endCalls` and has been refused no request for memory. -/
theorem no_end (off : ∀ i ≤ j, ∀ f ∈ endCalls, (r i).pc ≠ Kraken.label! f) (mem : ¬ NoMemory r 0 j) : ¬ End e r j := fun h ↦ by
  have D : ∀ i ≤ j, (r i).pc ≠ Kraken.label! hashmapRandomKeysLabel := fun i hi ↦ off i hi _ (by simp [endCalls])
  cases h with
  | memory none _ => exact mem none
  | taskMemory h _ => exact off _ h.1 _ (by simp [endCalls]) h.2.1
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
theorem trace_step {i : Nat} {s t : MachineState} (hr : Trace r) (hL : ¬ Host.library.entry s.pc) (hi : r i = s) (h : _root_.step1 Host.exe s (· = t)) : r (i + 1) = t := by
  subst hi
  rcases hr i with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1 _ (.inr ⟨hL, h⟩)
  · exact absurd ⟨_, .inr ⟨hL, h⟩⟩ h1

/-- `pop r`. -/
private theorem pop_step {m : MachineData} {k : Nat} {g : Reg64} {v : BitVec 64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low g .W64)))))) (hw : WordAt m.dmem (rspOf m) 8 v.toNat) (hn : NoWrap (rspOf m) 8) :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (· = ⟨{ m with regs := (m.regs.set64 .rsp (rspOf m + 8)).set64 g v }, Host.addrOf (k + 1)⟩) := by
  refine step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = _)) (step1In_at hd ?_)) fun _ h ↦ h.1
  obtain ⟨i, hi, hv⟩ := loadInt_word hw
  simp only [Instr.interp, Kraken.X64.Operation.interp, MachineData.load, MachineData.set, AllIn]
  refine allIn_read hn (fun _ _ ↦ trivial) ?_
  have hi' : Mem.loadInt m.dmem (m.regs.get64 .rsp) Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  have hv' : BitVec.ofInt Width.W64.bits i = v := hv
  rw [hv']
  rfl

/-- **An execution that stays from its place `n` on**, where the library may answer with the state itself. -/
theorem stay_trace {n : Nat} (hr : Trace r) (he : Host.library.entry (r n).pc) (ha : Host.library.ans (r n) (r n)) : Trace fun i ↦ r (min i n) := fun i ↦ by
  rcases Nat.lt_or_ge i n with h | h
  · have h1 : min i n = i := Nat.min_eq_left (Nat.le_of_lt h)
    have h2 : min (i + 1) n = i + 1 := Nat.min_eq_left h
    dsimp only
    rw [h1, h2]
    exact hr i
  · have h1 : min i n = n := Nat.min_eq_right h
    have h2 : min (i + 1) n = n := Nat.min_eq_right (by omega)
    dsimp only
    rw [h1, h2]
    exact .inl ⟨⟨_, .inl ⟨he, fun _ h ↦ h⟩⟩, fun _ h ↦ h.elim (fun h ↦ h.2 _ ha) fun h ↦ absurd he h.1⟩

end

/-! ## The state

The memory at the call holds `host2`'s addresses, which are those of the host with the library. -/

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- The memory at the call. -/
private abbrev mem2 (n : Nat) (w : BitVec 64) : DataMem := wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) n w

/-- The state at the call. -/
private abbrev mC (s v b w : BitVec 64) (n : Nat) : MachineData := mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v b w n

/-- The memory reaches to `0x40001000`, and ends there. -/
private theorem low_some {n : Nat} {w q : BitVec 64} (h : q.toNat < 0x40001000) : ((mem2 n w).get? q).isSome := (wrote_some _).trans (by rw [FirstCall.dX_get, ite_eq_left h]; rfl)

private theorem top_none {n : Nat} {w : BitVec 64} : ((mem2 n w).get? 0x40001000#64).isNone := by
  have h := wrote_some (G := Place.All.slotOf) (C := PlaceCells.startOf Place.All.cellsAt) (n := n) (w := w) 0x40001000#64
  rw [FirstCall.dX_get, ite_eq_right (by decide)] at h
  exact Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun hx ↦ absurd (hx.symm.trans h) (by decide))

private theorem ret_mapped {n : Nat} {w : BitVec 64} (k : Nat) (hk : k + 8 ≤ 16) : Mapped (mem2 n w) (0x40000008#64 + BitVec.ofNat 64 k) 8 := (wrote_ret _ n w hk).1

/-- **The right outcome with status 3**, in a memory that has the caller's words in the output. -/
private theorem short_outcome {buf w : BitVec 64} {ex : LeanVM.Semantics.Execution wInput.prog} {d : DataMem} (hex : wInput.execution = .ok ex) (n0 : 0 < (executionWords ex).length) (hn : (executionWords ex).length < 2 ^ 64)
    (keep : ∀ q : BitVec 64, 0x28000300 ≤ q.toNat → d.get? q = (mem2 (executionWords ex).length w).get? q) : ExecuteOutcome wInput 0x28000300#64 buf 0 d 3 := by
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

end

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostE

/-! ## Addresses -/

/-- A directive of a placed function. -/
theorem placed_get [Host] {F : List Directive} {k j : Nat} {d : Directive} (h : Placed F k) (hj : F[j]? = some d) : Host.prog[k + j]? = some d := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.isInfixAt_iff_getElem?.1 h.1 j hl).trans (congrArg some e)

section
variable {rt : Runtime} {tb : BitVec 64} {gives : MachineState → MachineState → Prop}

/-- An instruction is at no entry of the library. -/
theorem no_entry [Host] {q : Nat} {i : Instr} (h : Host.prog[q]? = some (.instr i)) : ¬ Host.library.entry (Host.addrOf q) := fun he ↦ Host.library.off q _ h (instr_size_pos h) he

/-- At an instruction of the program an execution goes on by its step. -/
theorem trace_instr [Host] {r : Nat → MachineState} {n q : Nat} {i : Instr} {m : MachineData} {t : MachineState} (hr : Trace r) (d : Host.prog[q]? = some (.instr i)) (hi : r n = ⟨m, Host.addrOf q⟩) (h : _root_.step1 Host.exe ⟨m, Host.addrOf q⟩ (· = t)) :
    r (n + 1) = t := trace_step hr (no_entry d) hi h

/-- A placed function that begins with its label and an instruction. -/
private theorem call_of [Host] {F : List Directive} {f : Label} {i : Instr} (h0 : F[0]? = some (.label f)) (h1 : F[1]? = some (.instr i)) (h : ∃ k, Placed F k) :
    ∃ k i, Host.prog[k]? = some (.label f) ∧ Host.prog[k + 1]? = some (.instr i) ∧ Kraken.label! f = Host.addrOf k := by
  obtain ⟨k, hk⟩ := h
  have a := placed_get hk h0
  have c := hk.label h0
  rw [Nat.add_zero] at a c
  exact ⟨k, _, a, placed_get hk h1, c⟩

/-- Each of the functions of `endCalls` is in the program, and begins with its label and an instruction. -/
theorem calls_in : ∀ f ∈ endCalls, letI : Host := hostM rt tb gives; ∃ k i, Host.prog[k]? = some (.label f) ∧ Host.prog[k + 1]? = some (.instr i) ∧ Kraken.label! f = Host.addrOf k := fun f hf ↦ by
  simp only [endCalls, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact @call_of (hostM rt tb gives) _ _ _ rfl rfl (placedM (f := Place.Pool1.fParallelDrain) (in_Pool1 (by simp [Place.Pool1.fns])))
  · exact @call_of (hostM rt tb gives) _ _ _ rfl rfl (placedM (f := Place.Pool1.fTopologyTopologyClosure0) (in_Pool1 (by simp [Place.Pool1.fns])))
  · exact @call_of (hostM rt tb gives) _ _ _ rfl rfl (placedM (f := Place.Pool1.fParallelPoolClosure0) (in_Pool1 (by simp [Place.Pool1.fns])))
  · exact @call_of (hostM rt tb gives) _ _ _ rfl rfl (placedM (f := Place.Isa1.fLinuxHashmapRandomKeys) (in_Isa1 (List.mem_of_getElem? (i := 25) rfl)))

/-- **An address above `2 ^ 31` is the entry of none of `offCalls`.** -/
theorem high_off {a : Int64} (ha : 2 ^ 31 ≤ a.toBitVec.toNat) : ∀ f ∈ offCalls, a ≠ @Kraken.Labels.label! (@instLabelsOfHost (hostM rt tb gives)) f := fun f hf e ↦ by
  rcases List.mem_cons.1 hf with rfl | hf
  · exact back_M (rt := rt) (tb := tb) (more := gives) ha (e ▸ @Meets.entry (hostM rt tb gives) _ _ _ meetsM .memalign)
  · obtain ⟨k, _, -, -, h⟩ := calls_in (rt := rt) (tb := tb) (gives := gives) f hf
    have h1 := (addr_low k).2
    rw [← addrM (rt := rt) (tb := tb) (gives := gives), ← h, ← e] at h1
    omega

/-- An instruction that does not follow the label of one of these functions is not at the entry of one. -/
theorem instr_off {q : Nat} {i : Instr} {d : Directive} : letI : Host := hostM rt tb gives; Host.prog[q + 1]? = some (.instr i) → Host.prog[q]? = some d → (∀ f ∈ offCalls, d ≠ .label f) → ∀ f ∈ offCalls, Host.addrOf (q + 1) ≠ Kraken.label! f := by
  let _ : Host := hostM rt tb gives
  intro h hp hd f hf he
  rcases List.mem_cons.1 hf with rfl | hf'
  · exact no_entry h (he ▸ @Meets.entry (hostM rt tb gives) _ _ _ meetsM .memalign)
  · obtain ⟨k, _, h0, h1, e⟩ := calls_in (rt := rt) (tb := tb) (gives := gives) f hf'
    rw [e, ← addrOf_label h0] at he
    obtain rfl := Nat.add_right_cancel (addr_unique (instr_size_pos h) (instr_size_pos h1) he)
    exact hd f hf (Option.some.inj (hp.symm.trans h0))

theorem instr_ne {i : Instr} : ∀ f ∈ offCalls, (Kraken.Directive.instr i : Directive) ≠ .label f := fun _ _ h ↦ by cases h

/-- **The code of a small function**: a store through RDI, then a return. -/
theorem mount_in : ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) ProverX64V3Clmul.Runtime.CgroupMount0.code k :=
  placedM (f := Place.Runtime1.fCgroupMount0) (in_Runtime1 (List.mem_of_getElem? (i := 6) rfl))

end

/-! ## The steps -/

/-- No directive is at the return address of the calls here. -/
private theorem noCode_neE (j : Nat) : noCode ≠ Host.addrOf j := fun h ↦ noCode_ne j (h.trans (addrM j))

private theorem noCode_off : ∀ f ∈ offCalls, noCode ≠ Kraken.label! f := high_off noCode_high

/-- The state after the return from `m`. -/
private noncomputable def after (m : MachineData) : MachineState := ⟨{ m with regs := m.regs.set64 .rsp (rspOf m + 8) }, noCode⟩

private theorem ret_step {m : MachineData} {k : Nat} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : Mapped m.dmem (rspOf m) 8) (hw : NoWrap (rspOf m) 8) (hret : retOf m = noCode) :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (· = after m) :=
  step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = after m)) (retq_step hd hm hw (fun _ _ ↦ trivial) (by rw [hret]; rfl))) fun _ h ↦ h.1

/-! ## A wrong status -/

/-- **An entry that returns a wrong status at once does not meet the text**: a proper first call of it returns, with status 1. -/
theorem wrong_status_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 1) ∧ status (r 1).data = 1 ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨σ, m0, m, a, ⟨c1, c2, c3, c4, c5, c6, c7, -⟩, hret, -, -, -, -, hm, -⟩ := written_call 1 0 0 0 0
  obtain ⟨r, hr, h0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨m, Host.addrOf (k + 8)⟩
  have he := c7 r hr
  rw [← hret] at he
  have h1 : r 1 = after m := trace_instr hr d8 h0 (ret_step d8 (by rw [hm]; exact ret_mapped 0 (by decide)) (by rw [hm]; show (0x40000008#64).toNat + 8 ≤ 2 ^ 64; decide) hret)
  have back : BackFrom m (r 1) := by rw [h1]; exact ⟨hret.symm, by rw [hm]; rfl⟩
  have st : status (r 1).data = 1 := by rw [h1, hm]; rfl
  refine ⟨_, thrE, _, σ, m0, m, a, r, _, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, fun h ↦ ?_⟩
  have cases1 : ∀ {P : Nat → Prop}, P 0 → P 1 → ∀ i ≤ 1, P i := fun h0 h1 i hi ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, h1]
  have R : ∃ K' σ', Closed.Returned thrE thrE.file σ a m K' σ' r 1 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 1) back.1 (fun i hi ↦ ?_) (cases1 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d8 d7 instr_ne) (by rw [h1]; exact noCode_off))
      (cases1 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)) (by rw [h1, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)))
    obtain rfl : i = 0 := by omega
    rw [h0, hret]
    exact (noCode_neE _).symm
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

/-- **An entry that returns properly but for one write does not meet the text**: a proper first call of it returns with status 3 and the right length, so the outcome is right, and it has changed a byte of the caller's input. -/
theorem wrong_write_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 2) ∧ status (r 2).data = 3 ∧ ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 ∧ (∃ q, a.R q ∧ (r 2).data.dmem.get? q ≠ m.dmem.get? q) ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d6 := placed_get hk (j := 6) rfl
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨ex, hex, n0, hn⟩ := short_result
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ (mem2 (executionWords ex).length 0).get? 0x28000020#64 := by
    by_cases h : some (0 : UInt8) = (mem2 (executionWords ex).length 0).get? 0x28000020#64
    · exact ⟨1, fun h' ↦ absurd (h'.trans h.symm) (by decide)⟩
    · exact ⟨0, h⟩
  obtain ⟨σ, m0, m, a, ⟨c1, c2, c3, c4, c5, c6, c7, -⟩, hret, ax, aR, ab, ac, hm, -⟩ := written_call 3 v 0 0 (executionWords ex).length
  obtain ⟨r, hr, h0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨m, Host.addrOf (k + 7)⟩
  have he := c7 r hr
  rw [← hret] at he
  have hs : rspOf m = 0x40000008#64 := by rw [hm]; rfl
  have hq : a.R 0x28000020#64 := by
    rw [aR]
    unfold argR
    decide
  have hsome : (m.dmem.get? 0x28000020#64).isSome := by
    rw [hm]
    exact low_some (by decide)
  have hmap : Mapped m.dmem 0x28000020#64 8 := by
    rw [hm]
    exact fun i hi ↦ low_some (by bv_omega)
  -- the store, and the return after it
  let m1 : MachineData := { m with dmem := put m.dmem 0x28000020#64 v }
  have far : ∀ q, ¬ InRange 0x28000020#64 8 q → m1.dmem.get? q = m.dmem.get? q := fun q h ↦ put_out h
  have words : ∀ {k' : Nat}, k' + 8 ≤ 16 → ProverAsm.Runtime.WordAt m1.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := fun {k'} hk' ↦ by
    have h : ProverAsm.Runtime.WordAt m.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := by rw [hm]; exact wrote_ret _ _ _ hk'
    refine h.of_agree fun i hi ↦ far _ fun hx ↦ ?_
    unfold InRange at hx
    bv_omega
  have hret1 : retOf m1 = noCode := retOf_word (by show ProverAsm.Runtime.WordAt m1.dmem (rspOf m) 8 _; rw [hs]; exact words (k' := 0) (by decide))
  have h1 : r 1 = ⟨m1, Host.addrOf (k + 7 + 1)⟩ := trace_instr hr d7 h0 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m1, Host.addrOf (k + 7 + 1)⟩))
    (store_step d7 (a := 0x28000020#64) (fun _ ↦ by rw [base_addr, hm]; rfl) hmap (by unfold NoWrap; decide) (fun _ _ ↦ trivial) (by
      have e : m.regs.get64 .rdx = v := by rw [hm]; rfl
      rw [e]))) fun _ h ↦ h.1)
  have h2 : r 2 = after m1 := trace_instr hr d8 h1 (ret_step d8 (by show Mapped m1.dmem (rspOf m) 8; rw [hs]; exact (words (k' := 0) (by decide)).1) (by show (rspOf m).toNat + 8 ≤ 2 ^ 64; rw [hs]; decide) hret1)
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
  refine ⟨_, thrE, _, σ, m0, m, a, r, _, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, out, ⟨_, hq, changed⟩, fun h ↦ ?_⟩
  have cases2 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ i ≤ 2, P i := fun h0 h1 h2 i hi ↦ by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  have hax : reg m .rax ≠ 0#64 := by rw [hm]; exact (by decide : (3#64 : BitVec 64) ≠ 0#64)
  have R : ∃ K' σ', Closed.Returned thrE thrE.file σ a m K' σ' r 2 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 2) back.1 (fun i hi ↦ ?_)
      (cases2 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d7 d6 instr_ne) (by rw [h1]; exact instr_off d8 d7 instr_ne) (by rw [h2]; exact noCode_off))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [h1]; exact hax) (by rw [h2]; exact hax))
    rw [hret]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; exact (noCode_neE _).symm
    · rw [h1]; exact (noCode_neE _).symm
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
  listM (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The end of a function with a frame pointer**: RSP from RBP, two `pop`, `vzeroupper`, `ret`. -/
private theorem frame_in : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code k :=
  listed_in (a := 6) (b := 2) rfl rfl

/-- Mapped bytes hold some word. -/
private theorem some_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : ∃ v : BitVec 64, WordAt d a 8 v.toNat := by
  refine ⟨BitVec.ofNat 64 (wordOf d a 8), h, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow d a 8)]

/-- **An entry that waits for ever does not meet the text**: a proper first call of it enters the C library's `syscall` at the place 5 and never comes back from there, nor to the return address of Execute. -/
theorem wrong_wait_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    (r 5).pc = Kraken.label! "syscall" ∧ (∀ b, 5 < b → ¬ BackFrom (r 5).data (r b)) ∧ (∀ b, (r b).pc ≠ retOf m) ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := frame_in
  have d0 := placed_get hk (j := 318) rfl
  have d1 := placed_get hk (j := 319) rfl
  have d2 := placed_get hk (j := 320) rfl
  have d3 := placed_get hk (j := 321) rfl
  have d4 := placed_get hk (j := 322) rfl
  have d5 := placed_get hk (j := 323) rfl
  have hl : Host.library.entry (Kraken.label! "syscall") := @Meets.entry hostE _ _ _ meetsM .syscall
  obtain ⟨σ, m0, m, a, ⟨c1, c2, c3, c4, c5, c6, c7, -⟩, hret, -, -, -, -, hm, -⟩ := written_call 1 1 0x40000FF0 (Kraken.label! "syscall").toBitVec 0
  obtain ⟨t, ht, h0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨m, Host.addrOf (k + 319)⟩
  have map : ∀ {A : Nat}, A + 8 ≤ 0x40001000 → Mapped m.dmem (BitVec.ofNat 64 A) 8 := fun h i hi ↦ by
    rw [hm]
    exact low_some (by bv_omega)
  obtain ⟨v1, w1⟩ := some_word (map (A := 0x40000FE8) (by decide))
  obtain ⟨v2, w2⟩ := some_word (map (A := 0x40000FF0) (by decide))
  have w3 : WordAt m.dmem 0x40000FF8#64 8 (Kraken.label! "syscall").toBitVec.toNat := by rw [hm]; exact wrote_word _ _ _
  have rax : reg m .rax = 1#64 := by rw [hm]; rfl
  -- the six states
  let m1 : MachineData := { m with regs := m.regs.set64 .rsp 0x40000FE8#64 }
  let m2 : MachineData := { m1 with regs := (m1.regs.set64 .rsp (rspOf m1 + 8)).set64 .rbx v1 }
  let m3 : MachineData := { m2 with regs := (m2.regs.set64 .rsp (rspOf m2 + 8)).set64 .rbp v2 }
  let m4 : MachineData := { m3 with zmms := m3.zmms.zeroUpper }
  let m5 : MachineData := { m4 with regs := m4.regs.set64 .rsp (rspOf m4 + 8) }
  have h1 : t 1 = ⟨m1, Host.addrOf (k + 320)⟩ := trace_instr ht d1 h0 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m1, Host.addrOf (k + 320)⟩))
    (lea_step d1 (v := 0x40000FE8#64) (fun _ ↦ by rw [base_addr, hm]; rfl) rfl)) fun _ h ↦ h.1)
  have h2 : t 2 = ⟨m2, Host.addrOf (k + 321)⟩ := trace_instr ht d2 h1 (pop_step d2 w1 (by show (0x40000FE8#64).toNat + 8 ≤ 2 ^ 64; decide))
  have h3 : t 3 = ⟨m3, Host.addrOf (k + 322)⟩ := trace_instr ht d3 h2 (pop_step d3 w2 (by show (0x40000FF0#64).toNat + 8 ≤ 2 ^ 64; decide))
  have h4 : t 4 = ⟨m4, Host.addrOf (k + 323)⟩ := trace_instr ht d4 h3 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m4, Host.addrOf (k + 323)⟩))
    (step1In_at d4 (by simp only [Instr.interp, AvxOperation.interp, AllIn]; rfl))) fun _ h ↦ h.1)
  have r4 : retOf m4 = Kraken.label! "syscall" := (retOf_word (m := m4) (x := (Kraken.label! "syscall").toBitVec) w3).trans (Int64.ofBitVec_toBitVec _)
  have h5 : t 5 = ⟨m5, Kraken.label! "syscall"⟩ := trace_instr ht d5 h4 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m5, Kraken.label! "syscall"⟩))
    (retq_step d5 w3.1 (by show (0x40000FF8#64).toNat + 8 ≤ 2 ^ 64; decide) (fun _ _ ↦ trivial) (congrArg (fun q ↦ (⟨m5, q⟩ : MachineState)) r4))) fun _ h ↦ h.1)
  -- the request has a stack that is not there, so its contract says nothing, and the library may answer with the state itself
  have gone : (m5.dmem.get? (rspOf m5)).isNone = true := by
    show (m.dmem.get? 0x40001000#64).isNone = true
    rw [hm]
    exact top_none
  have noStack : ∀ S, ¬ StackOk m5 S := fun S h ↦ by
    have h1 := h.2.2 S (by omega)
    rw [BitVec.sub_add_cancel] at h1
    exact ProverAsm.Runtime.not_none_of_some h1 gone
  have ans : Host.library.ans (t 5) (t 5) := by
    rw [h5]
    have only : ∀ f : LibcWitness.Fn, @Kraken.Labels.label! (@instLabelsOfHost hostE) "syscall" = @Kraken.Labels.label! (@instLabelsOfHost host2) f.label → f = .syscall := fun f hf ↦ (differ2 .syscall f (by rw [← hf, labelsM]; rfl)).symm
    refine ansM.2 ⟨⟨rfl, fun f hf ↦ ?_⟩, fun h ↦ (nomatch only .malloc h), fun h ↦ (nomatch only .open64 h)⟩
    obtain rfl := only f hf
    exact ⟨fun S _ h ↦ absurd h.1.1.1 (noStack S), fun S h ↦ absurd h.1.1 (noStack S)⟩
  let r : Nat → MachineState := fun i ↦ t (min i 5)
  have hr : Trace r := stay_trace (n := 5) ht (by rw [h5]; exact hl) ans
  have he := c7 r hr
  rw [← hret] at he
  have tail : ∀ b, 5 ≤ b → r b = ⟨m5, Kraken.label! "syscall"⟩ := fun b hb ↦ (congrArg t (Nat.min_eq_right hb)).trans h5
  have all : ∀ {P : MachineState → Prop}, P (t 0) → P (t 1) → P (t 2) → P (t 3) → P (t 4) → P ⟨m5, Kraken.label! "syscall"⟩ → ∀ b, P (r b) := fun h0 h1 h2 h3 h4 h5 b ↦ by
    obtain rfl | rfl | rfl | rfl | rfl | h : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
    exacts [h0, h1, h2, h3, h4, by rw [tail b h]; exact h5]
  have never : ∀ b, (r b).pc ≠ retOf m := by
    rw [hret]
    exact all (P := fun s ↦ s.pc ≠ noCode) (by rw [h0]; exact (noCode_neE _).symm) (by rw [h1]; exact (noCode_neE _).symm) (by rw [h2]; exact (noCode_neE _).symm) (by rw [h3]; exact (noCode_neE _).symm) (by rw [h4]; exact (noCode_neE _).symm)
      fun e ↦ back_M noCode_high ((show Kraken.label! "syscall" = noCode from e) ▸ hl)
  have lab : ∀ {l : Label}, l ∉ offCalls → ∀ f ∈ offCalls, (Kraken.Directive.label l : Directive) ≠ .label f := fun h f hf e ↦ h ((Kraken.Directive.label.inj e) ▸ hf)
  have offs : ∀ b, ∀ f ∈ offCalls, (r b).pc ≠ Kraken.label! f := all (P := fun s ↦ ∀ f ∈ offCalls, s.pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d1 d0 (lab (by decide +kernel))) (by rw [h1]; exact instr_off d2 d1 instr_ne) (by rw [h2]; exact instr_off d3 d2 instr_ne)
    (by rw [h3]; exact instr_off d4 d3 instr_ne) (by rw [h4]; exact instr_off d5 d4 instr_ne) fun f hf e ↦ by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact nomatch differ2 .syscall .memalign (by rw [← labelsM]; exact e)
      · obtain ⟨_, _, k0, k1, k2⟩ := calls_in f hf
        exact no_entry k1 (by rw [addrOf_label k0, ← k2]; exact e ▸ hl)
  have raxs : ∀ b, reg (r b).data .rax ≠ 0#64 := all (P := fun s ↦ reg s.data .rax ≠ 0#64) (by rw [h0]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h1]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h2]; show reg m .rax ≠ _; rw [rax]; decide)
      (by rw [h3]; show reg m .rax ≠ _; rw [rax]; decide) (by rw [h4]; show reg m .rax ≠ _; rw [rax]; decide) (by show reg m .rax ≠ _; rw [rax]; decide)
  have h05 := tail 5 (Nat.le_refl _)
  refine ⟨_, thrE, _, σ, m0, m, a, r, _, c1, c2, c3, c4, c5, c6, hr, h0, he, by rw [h05], fun b hb hx ↦ ?_, never, waits_refused c4 c5 c6 hr h0 he never (fun b ↦ off_end (offs b)) fun j ⟨a, b, _, _, _, _, _, h⟩ ↦ h.elim (fun h ↦ raxs b h.2) fun h ↦ offs a _ List.mem_cons_self h.1⟩
  have h := hx.2
  rw [tail b (by omega), h05] at h
  exact absurd (show (0x40001000#64 : BitVec 64) = 0x40001000#64 + 8#64 from h) (by decide)

/-! ## A wrong RSP -/

/-- **The end of `cpu::execute::execute`**: an `add` to RSP, `pop`, `ret`. -/
private theorem core_in : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecute.code k :=
  listed_in (a := 2) (b := 7) rfl rfl

/-- **An entry that comes back with a wrong RSP does not meet the text**: a proper first call of it is at its return address after two steps, with status 3 and the right output, and RSP is 8 too high. -/
theorem wrong_rsp_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    (r 2).pc = retOf m ∧ rspOf (r 2).data = rspOf m + 16#64 ∧ status (r 2).data = 3 ∧ ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := core_in
  have d3 := placed_get hk (j := 13) rfl
  have d4 := placed_get hk (j := 14) rfl
  have d5 := placed_get hk (j := 15) rfl
  obtain ⟨ex, hex, n0, hn⟩ := short_result
  obtain ⟨σ, m0, m, a, ⟨c1, c2, c3, c4, c5, c6, c7, -⟩, hret, ax, aR, ab, ac, hm, -⟩ := written_call 3 0 0 0 (executionWords ex).length
  obtain ⟨r, hr, h0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨m, Host.addrOf (k + 14)⟩
  have he := c7 r hr
  rw [← hret] at he
  have hs : rspOf m = 0x40000008#64 := by rw [hm]; rfl
  have words : ∀ {k' : Nat}, k' + 8 ≤ 16 → WordAt m.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := fun hk' ↦ by rw [hm]; exact wrote_ret _ _ _ hk'
  let m1 : MachineData := { m with regs := (m.regs.set64 .rsp (rspOf m + 8)).set64 .rbx (BitVec.allOnes 64) }
  have hs1 : rspOf m1 = 0x40000010#64 := by show rspOf m + 8#64 = _; rw [hs]; decide
  have hret1 : retOf m1 = noCode := retOf_word (by rw [hs1]; exact words (k' := 8) (by decide))
  have h1 : r 1 = ⟨m1, Host.addrOf (k + 15)⟩ := trace_instr hr d4 h0 (pop_step d4 (by rw [hs]; exact words (k' := 0) (by decide)) (by unfold NoWrap; rw [hs]; decide))
  have h2 : r 2 = after m1 := trace_instr hr d5 h1 (ret_step d5 (by rw [hs1]; exact (words (k' := 8) (by decide)).1) (by unfold NoWrap; rw [hs1]; decide) hret1)
  have rsp2 : rspOf (r 2).data = rspOf m + 16#64 := by rw [h2]; show rspOf m1 + 8#64 = _; rw [hs1, hs]; decide
  have at_ : (r 2).pc = retOf m := by rw [h2, hret]; rfl
  refine ⟨_, thrE, _, σ, m0, m, a, r, _, c1, c2, c3, c4, c5, c6, hr, h0, he, at_, rsp2, by rw [h2]; show status m = 3; rw [hm]; rfl, ?_, fun h ↦ ?_⟩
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
  have R : ∃ K' σ', Closed.Returned thrE thrE.file σ a m K' σ' r 2 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 2) at_ (fun i hi ↦ ?_)
      (cases2 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d4 d3 instr_ne) (by rw [h1]; exact instr_off d5 d4 instr_ne) (by rw [h2]; exact noCode_off))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [h1]; exact hax) (by rw [h2]; exact hax))
    rw [hret]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; exact (noCode_neE _).symm
    · rw [h1]; exact (noCode_neE _).symm
  obtain ⟨_, _, R⟩ := R
  have h := R.back.2
  rw [rsp2, hs] at h
  exact absurd h (by decide)

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.waits_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_status_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_write_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_wait_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_rsp_refused
