import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverAsm.Heavy

/-!
# Entries that the text refuses, on one host (x86-64)

Two wrong entries, each in the code of the host, and a proper first call (`written_call`) whose execution returns at once.

- **`wrong_status_refused`**: an entry at a `ret`. The call returns with status 1, which the text allows for no call, and the output not written. `CallsCorrect` is false of it.
- **`wrong_write_refused`**: an entry at a store of 8 bytes and the `ret` after it. The call returns with status 3, "the buffer is too small", and the right length in the output, so `ExecuteOutcome` holds; but it has changed a byte of the caller's input.
  `CallsCorrect` is false of it.

In both the return stands in the execution, and no end of `End` is at it or before it. An end after the return does not help.

**What they do not show**: that each wrong entry is refused.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.Hrk (HrkCallsOn)
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.ColdLib ProverAsm.Witness.LibHost ProverAsm.Witness.CallInput
open ProverAsm.Runtime (WordAt)
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (BackFrom Trace exists_trace)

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

/-- The address of an instruction after an instruction is not the one of a label. -/
private theorem addr_ne {k kl : Nat} {i i' : Instr} {l : Label} (h1 : Host.prog[k]? = some (.instr i)) (h2 : Host.prog[k + 1]? = some (.instr i')) (hl : Host.prog[kl]? = some (.label l)) : Host.addrOf kl ≠ Host.addrOf (k + 1) := fun h ↦ by
  have e : SeqHost.bytes (prog2.take kl) = SeqHost.bytes (prog2.take (k + 1)) := (addr_low kl).1.symm.trans ((congrArg (fun a : Int64 ↦ a.toBitVec.toNat) h).trans (addr_low (k + 1)).1)
  have s1 := bytes_instr (p := prog2) h1
  have s2 := bytes_instr (p := prog2) h2
  rcases Nat.lt_trichotomy kl (k + 1) with hlt | rfl | hlt
  · have := bytes_mono prog2 kl (k - kl)
    rw [show kl + (k - kl) = k by omega] at this
    omega
  · rw [hl] at h2
    cases h2
  · have := bytes_mono prog2 (k + 1 + 1) (kl - (k + 1 + 1))
    rw [show k + 1 + 1 + (kl - (k + 1 + 1)) = kl by omega] at this
    omega

/-- A directive of a placed function. -/
private theorem placed_get {F : List Directive} {k j : Nat} {d : Directive} (h : Placed F k) (hj : F[j]? = some d) : Host.prog[k + j]? = some d := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.isInfixAt_iff_getElem?.1 h.1 j hl).trans (congrArg some e)

/-- `pc` is at no label of a placed function, nor at one. -/
private def Off (pc : Int64) : Prop := ∀ (F : List Directive) (l : Label) (j : Nat), F[j]? = some (.label l) → (∃ k, Placed F k) → pc ≠ Kraken.label! l

private theorem off_noCode : Off noCode := fun _ _ _ hj ⟨_, h⟩ ↦ h.label hj ▸ noCode_ne _

private theorem off_instr {k : Nat} {i i' : Instr} (h1 : Host.prog[k]? = some (.instr i)) (h2 : Host.prog[k + 1]? = some (.instr i')) : Off (Host.addrOf (k + 1)) := fun F _ j hj ⟨_, h⟩ ↦ by
  rw [h.label hj]
  exact (addr_ne h1 h2 ((placed_get h hj))).symm

private theorem Off.random {pc : Int64} (h : Off pc) {l : Label} (hl : l ∈ randomCalls) : pc ≠ Kraken.label! l := by
  obtain ⟨_, he⟩ := entropy2
  obtain ⟨_, hc⟩ := libc_in
  simp only [randomCalls, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact h _ _ 0 rfl ⟨_, he⟩
  · exact h syscallCode _ 0 rfl ⟨_, ProverX64V3Clmul.Trace.Append.Placed.infix hc (in_libc (i := 16) (b := sysc) rfl) (by simp [syscallCode])⟩
  · exact h _ _ 3 rfl ⟨_, he⟩
  · exact h _ _ 0 rfl open_in

/-! ## An execution that returns at once -/

/-- **No end is at a place up to `J`** of an execution that stands at no label and whose RAX is never 0 there, and that does return at `J`. -/
private theorem no_end {e : BitVec 64} {r : Nat → MachineState} {J j : Nat} (off : ∀ i ≤ J, Off (r i).pc) (rax : ∀ i ≤ J, reg (r i).data .rax ≠ 0#64) (ret : ∀ i ≤ J, retOf (r i).data = noCode)
    (back : BackFrom (r 0).data (r J)) (hj : j ≤ J) : ¬ End e r j := fun h ↦ by
  cases h with
  | memory none _ =>
    obtain ⟨a, b, -, hab, hb, -, -, h0⟩ := none
    exact rax b (Nat.le_trans hb hj) h0
  | taskMemory call _ _ => exact off _ (Nat.le_trans call.1 hj) _ _ 0 rfl drain_in call.2
  | processors _ call _ _ => exact off _ (Nat.le_trans call.1 hj) _ _ 0 rfl topoEntry_in call.2
  | threads _ call _ _ => exact off _ (Nat.le_trans call.1 hj) _ _ 0 rfl poolEntry_in call.2
  | refused _ at_ => exact at_.elim (fun h ↦ noCode_ne _ ((ret j hj).symm.trans h.2)) fun h ↦ noCode_ne _ ((ret j hj).symm.trans h.2)
  | silent call _ => exact (off j hj).random call.1 call.2
  | again _ never => exact never J back

/-- So the text asks for a proper return at `J`. -/
private theorem must_return {p : Thread} {σ : RtState} {m0 m : MachineData} {a : Args} {entry : Int64} {r : Nat → MachineState} {e : BitVec 64} {J : Nat} (h : CallsCorrect p entry) (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m)
    (hP : Proper p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : HrkCallsOn r p.rt p.rt.budget e anyAnswer) (off : ∀ i ≤ J, Off (r i).pc) (rax : ∀ i ≤ J, reg (r i).data .rax ≠ 0#64) (ret : ∀ i ≤ J, retOf (r i).data = noCode)
    (back : BackFrom m (r J)) (first : ∀ i < J, (r i).pc ≠ noCode) : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r J := by
  obtain ⟨Ready, h1, h2, h3⟩ := h
  obtain ⟨j, hn, hj⟩ := h3 σ _ m a (h2 _ _ _ _ _ (h1 σ m0 hS) hB) hP r e hr h0 hH
  have hm : m = (r 0).data := by rw [h0]
  have hle : j ≤ J := Nat.le_of_not_lt fun hlt ↦ hn J hlt back
  rcases hj with hE | ⟨K', σ', hR, -⟩
  · exact absurd hE (no_end off rax ret (hm ▸ back) hle)
  · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · refine absurd (hR.back.1.trans ?_) (first j hlt)
      rw [hm]
      exact ret 0 (Nat.zero_le _)
    · exact ⟨K', σ', hR⟩

/-! ## The steps -/

/-- An execution takes the step that the code has. -/
private theorem trace_step {r : Nat → MachineState} {i : Nat} {s t : MachineState} (hr : Trace r) (hi : r i = s) (h : step1 Host.exe s (· = t)) : r (i + 1) = t := by
  subst hi
  rcases hr i with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1 _ h
  · exact absurd ⟨_, h⟩ h1

/-- **The code of a small function**: a store through RDI, then a return. -/
private theorem mount_in : ∃ k, Placed ProverX64V3Clmul.Runtime.CgroupMount0.code k :=
  placed2 (f := Place.Runtime1.fCgroupMount0) (in_Runtime1 (List.mem_of_getElem? (i := 5) rfl))

/-- The state after the return from `m`. -/
private def after (m : MachineData) : MachineState := ⟨{ m with regs := m.regs.set64 .rsp (rspOf m + 8) }, noCode⟩

private theorem ret_step {m : MachineData} {k : Nat} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : Mapped m.dmem (rspOf m) 8) (hw : NoWrap (rspOf m) 8) (hret : retOf m = noCode) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (· = after m) :=
  step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = after m)) (retq_step hd hm hw (fun _ _ ↦ trivial) (by rw [hret]; rfl))) fun _ h ↦ h.1

/-- After the return no step has a directive: the execution stays. -/
private theorem stay_step (m : MachineData) : step1 Host.exe (after m) (· = after m) :=
  (step_none fun k _ h ↦ absurd h.symm (noCode_ne k)).2 rfl

/-! ## The state -/

section
variable {s v : BitVec 64} {n : Nat}

/-- The state at the call. -/
private abbrev mC (s v : BitVec 64) (n : Nat) : MachineData := mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v n

private theorem ret_word {d d' : DataMem} (h : d = wrote d' n) {k : Nat} (hk : k + 8 ≤ 16) {m : MachineData} (hm : m.dmem = d) (hs : rspOf m = 0x40000008#64 + BitVec.ofNat 64 k) : retOf m = noCode := by
  refine retOf_word ?_
  rw [hm, h, hs]
  exact wrote_ret _ _ hk

private theorem ret_mapped (k : Nat) (hk : k + 8 ≤ 16) : Mapped (mC s v n).dmem (0x40000008#64 + BitVec.ofNat 64 k) 8 := (wrote_ret _ n hk).1

end

/-! ## A wrong status -/

/-- **An entry that returns a wrong status at once does not meet the text**: a proper first call of it returns, with status 1. -/
theorem wrong_status_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ HrkCallsOn r p.rt p.rt.budget e anyAnswer ∧
    BackFrom m (r 1) ∧ status (r 1).data = 1 ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, c7, -, -, -, -, -, hm⟩ := written_call 1 0 0
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 8)⟩
  obtain ⟨e, he⟩ := c7 r hr
  have hret : retOf m = noCode := ret_word rfl (k := 0) (by decide) (congrArg MachineData.dmem hm) (by rw [hm]; rfl)
  have h1 : r 1 = after m := trace_step hr h0 (ret_step d8 (by rw [hm]; exact ret_mapped 0 (by decide)) (by rw [hm]; show (0x40000008#64).toNat + 8 ≤ 2 ^ 64; decide) hret)
  have back : BackFrom m (r 1) := by rw [h1]; exact ⟨hret.symm, by rw [hm]; rfl⟩
  have st : status (r 1).data = 1 := by rw [h1, hm]; rfl
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, fun h ↦ ?_⟩
  have R : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r 1 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 1) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) back fun i hi ↦ ?_
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [h0]; exact off_instr d7 d8
      · rw [h1]; exact off_noCode
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [h0, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)
      · rw [h1, hm]; exact (by decide : (1#64 : BitVec 64) ≠ 0#64)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [h0]; exact hret
      · rw [h1]
        exact ret_word rfl (k := 8) (by decide) (congrArg MachineData.dmem hm) (by rw [hm]; rfl)
    · obtain rfl : i = 0 := by omega
      rw [h0]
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

/-- **An entry that returns properly but for one write does not meet the text**: a proper first call of it returns with status 3 and the right length, so the outcome is right, and it has changed a byte of the caller's input. -/
theorem wrong_write_refused : ∃ (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ HrkCallsOn r p.rt p.rt.budget e anyAnswer ∧
    BackFrom m (r 2) ∧ status (r 2).data = 3 ∧ ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 3 ∧ (∃ q, a.R q ∧ (r 2).data.dmem.get? q ≠ m.dmem.get? q) ∧ ¬ CallsCorrect p entry := by
  obtain ⟨k, hk⟩ := mount_in
  have d6 := placed_get hk (j := 6) rfl
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨ex, hex, n0, hn⟩ := short_result
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length).get? 0x28000020#64 := by
    by_cases h : some (0 : UInt8) = (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length).get? 0x28000020#64
    · exact ⟨1, fun h' ↦ absurd (h'.trans h.symm) (by decide)⟩
    · exact ⟨0, h⟩
  obtain ⟨p, σ, m0, m, a, c1, c2, c3, c4, c5, c6, c7, -, ax, aR, ab, ac, hm⟩ := written_call 3 v (executionWords ex).length
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨m, Host.addrOf (k + 7)⟩
  obtain ⟨e, he⟩ := c7 r hr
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
    have h : ProverAsm.Runtime.WordAt m.dmem (0x40000008#64 + BitVec.ofNat 64 k') 8 (BitVec.allOnes 64).toNat := by rw [hm]; exact wrote_ret _ _ hk'
    refine h.of_agree fun i hi ↦ far _ fun hx ↦ ?_
    unfold InRange at hx
    bv_omega
  have hret : retOf m = noCode := ret_word rfl (k := 0) (by decide) (congrArg MachineData.dmem hm) (by rw [hs]; rfl)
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
    refine .inr (.inl ⟨rfl, (executionWords ex).length, ac ▸ n0, ?_, .inl ?_⟩)
    · have W := wrote_out (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) hn
      have e : reg m .rsi = 0x28000300#64 := by rw [hm]; rfl
      have keep : ∀ q : BitVec 64, 0x28000300 ≤ q.toNat → (r 2).data.dmem.get? q = (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) (executionWords ex).length).get? q := fun q h ↦ by
        rw [hd, far q (fun hx ↦ by unfold InRange at hx; bv_omega), hm]
        rfl
      have h8 : ∀ {v i : Nat}, i < (leBytes 8 v).length → i < 8 := fun h ↦ by simpa [leBytes] using h
      rw [e]
      refine ⟨⟨W.1.1, fun i hi ↦ (keep _ ?_).trans (W.1.2.1 i hi), W.1.2.2⟩, ⟨W.2.1, fun i hi ↦ (keep _ ?_).trans (W.2.2.1 i hi), W.2.2.2⟩⟩
      · have hi := h8 hi
        show 0x28000300 ≤ (0x28000300#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat
        bv_omega
      · have hi := h8 hi
        show 0x28000300 ≤ (0x28000300#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i).toNat
        bv_omega
    · rw [ax]
      exact ⟨ex, hex, rfl⟩
  refine ⟨p, _, σ, m0, m, a, r, e, c1, c2, c3, c4, c5, c6, hr, h0, he, back, st, out, ⟨_, hq, changed⟩, fun h ↦ ?_⟩
  have cases2 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ i ≤ 2, P i := fun h0 h1 h2 i hi ↦ by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  have hax : reg m .rax ≠ 0#64 := by rw [hm]; exact (by decide : (3#64 : BitVec 64) ≠ 0#64)
  have R : ∃ K' σ', Closed.Returned p p.file σ a m K' σ' r 2 := by
    refine must_return h c4 c5 c6 hr h0 he (J := 2) (cases2 (P := fun i ↦ Off (r i).pc) (by rw [h0]; exact off_instr d6 d7) (by rw [h1]; exact off_instr d7 d8) (by rw [h2]; exact off_noCode))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [h1]; exact hax) (by rw [h2]; exact hax))
      (cases2 (P := fun i ↦ retOf (r i).data = noCode) (by rw [h0]; exact hret) (by rw [h1]; exact hret1) (by
        rw [h2]
        refine retOf_word ?_
        show ProverAsm.Runtime.WordAt m1.dmem (rspOf m + 8#64) 8 _
        rw [hs]
        exact words (k' := 8) (by decide))) back fun i hi ↦ ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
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

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_status_refused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.wrong_write_refused
