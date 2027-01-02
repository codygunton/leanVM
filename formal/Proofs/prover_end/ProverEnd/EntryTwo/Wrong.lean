import ProverEnd.EntryTwo.Rows
import ProverX64V3Clmul.Shim.ExecuteJoin.Wrong
import ProverAsm.Heavy

/-!
# Entries that the text for Prove refuses, on one host (x86-64)

Three wrong entries, each at an instruction of the pinned code, and a proper first call of each, in the process of `States.lean`. `ProveCallsCorrect` is false of each.

- **`wrong_status_refused`**: a `ret`. The call returns with status 1, which the text allows for no call, and the output not written.
- **`no_request_refused`**: the same `ret`, with status 4, "out of memory". `ProveOutcome` allows this status with no condition; but no request for memory was made, so the return is not proper (`ReturnedProve.refused`).
- **`wrong_write_refused`**: a store of 8 bytes and the `ret` after it, in a call at the rate 5. The call returns with status 16, which is right for this rate, and with the two words of the result 0, so `ProveOutcome` holds; but it has changed a byte of the caller's input.

**`waits_refused`** is a general text, on each host: an entry for which one proper call never comes to its return address is refused, if the execution enters none of the four functions inside which an end can stand, gets no null pointer for a request for memory, and does not end for its threads.
What it waits for does not matter.

**What they do not show**: that each wrong entry is refused. The process is a model on a model library.
-/

namespace ProverEnd.EntryTwo.Wrong

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.LibHost ProverAsm.Witness.SmallInput
open ProverX64V3Clmul.DispKit (Trace trace_exists BackFrom)
open ProverX64V3Clmul.Shim.ExecuteJoin
open ProverX64V3Clmul.Shim.ProveJoin ProverX64V3Clmul.Shim.ProveJoin.Example

/-! ## On each host -/

section
variable [Host] {p : Thread} {σ : RtState} {m0 m : MachineData} {a : Args} {entry : Int64} {r : Nat → MachineState} {e : BitVec 64}

/-- What the text asks for: a place that the execution has not left before, with an end or a proper return. -/
private theorem must_come (h : ProveCallsCorrect p entry) (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : ProperProve p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e) :
    ∃ j, (∀ l < j, (r l).pc ≠ retOf m) ∧ (End e r j ∨ ManyThreads r j ∨ ∃ K' σ', ReturnedProve p p.file σ a m K' σ' r j) := by
  obtain ⟨_, h1, h2, h3⟩ := h
  obtain ⟨j, hn, hj⟩ := h3 σ _ m a (h2 _ _ _ _ _ (h1 σ m0 hS) hB) hP r e hr h0 hH
  exact ⟨j, fun l hl ↦ by have h := hn l hl; rwa [h0] at h, hj.imp_right fun h ↦ h.imp_right fun ⟨K', σ', h, _⟩ ↦ ⟨K', σ', h⟩⟩

/-- **An execution that never comes to the return address is refused**, on each host, unless it enters one of `endCalls`, is refused a request for memory, or ends for its threads. -/
theorem waits_refused (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : ProperProve p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e)
    (never : ∀ b, (r b).pc ≠ retOf m) (off : ∀ i, ∀ f ∈ endCalls, (r i).pc ≠ Kraken.label! f) (mem : ∀ j, ¬ NoMemory r 0 j) (few : ∀ j, ¬ ManyThreads r j) : ¬ ProveCallsCorrect p entry := fun h ↦ by
  obtain ⟨j, -, hE | hE | ⟨_, _, hR⟩⟩ := must_come h hS hB hP hr h0 hH
  · exact no_end (fun i _ ↦ off i) (mem j) hE
  · exact few j hE
  · exact never j hR.back.1

/-- No request for memory got none, up to a place before which no return has a null pointer. -/
private theorem no_refusal {J j : Nat} (off : ∀ i ≤ J, ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (rax : ∀ i ≤ J, reg (r i).data .rax ≠ 0#64) (hle : j ≤ J) : ¬ NoMemory r 0 j := fun ⟨a, b, _, hab, hb, _, _, h⟩ ↦
  h.elim (fun h ↦ rax b (Nat.le_trans hb hle) h.2) fun h ↦ off a (by omega) _ List.mem_cons_self h.1

/-- **If the execution comes to the return address at `J`, first there, it has to return properly there.** -/
private theorem must_return {J : Nat} (h : ProveCallsCorrect p entry) (hS : Started p σ m0) (hB : Between p p.file σ m0 σ m) (hP : ProperProve p p.file σ a m) (hr : Trace r) (h0 : r 0 = ⟨m, entry⟩) (hH : KeepsOff p (retOf m) r e)
    (at_ : (r J).pc = retOf m) (first : ∀ i < J, (r i).pc ≠ retOf m) (off : ∀ i ≤ J, ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (rax : ∀ i ≤ J, reg (r i).data .rax ≠ 0#64) (few : ∀ i ≤ J, ∀ T, ¬ TopologyAt T (r i).data.dmem) :
    ∃ K' σ', ReturnedProve p p.file σ a m K' σ' r J := by
  obtain ⟨j, hn, hj⟩ := must_come h hS hB hP hr h0 hH
  have hle : j ≤ J := Nat.le_of_not_lt fun hlt ↦ hn J hlt at_
  rcases hj with hE | ⟨-, i, hi, T, hT, -⟩ | ⟨K', σ', hR⟩
  · exact absurd hE (no_end (fun i hi ↦ off_end (off i (Nat.le_trans hi hle))) (no_refusal off rax hle))
  · exact absurd hT (few i (Nat.le_trans hi hle) T)
  · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact absurd hR.back.1 (first j hlt)
    · exact ⟨K', σ', hR⟩

end

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-! ## The call -/

/-- The small input at the rate `ρ`. -/
def xR (ρ : Nat) : Input := { xI with rho := ρ }

theorem small_rate {ρ : Nat} (h : ρ < 2 ^ 32) : Small (xR ρ) aI where
  encodes := small_in.encodes
  frame := small_in.frame
  rate := h
  counts := small_in.counts
  size := small_in.size
  words := small_in.words
  widths := small_in.widths

/-- The state at the call at the rate `ρ`, with `s` in RAX and `v` in RDX. -/
def mB (ρ : Nat) (ra s v : BitVec 64) : MachineData :=
  let m := atCall (xR ρ) aI ra mN
  { m with regs := { m.regs with rax := .ofBitVec s, rdx := .ofBitVec v } }

section
variable {ρ : Nat} {ra s v : BitVec 64}

theorem mB_dmem : (mB ρ ra s v).dmem = (atCall (xR ρ) aI ra mN).dmem := rfl

theorem mB_ret (h : ρ < 2 ^ 32) : retOf (mB ρ ra s v) = Int64.ofBitVec ra := ret_at (m0 := mN) (ra := ra) (small_rate h)

theorem mB_between : Between thr thr.file σN mN σN (mB ρ ra s v) :=
  let ⟨⟨q1, q2, q3, q4, q5, q6⟩, h2, h3⟩ := between (x := xR ρ) (A := aI) (ra := ra) fresh
  ⟨⟨q1, q2, q3, q4, q5, q6⟩, h2, h3⟩

/-- **The call is proper**, whatever RAX and RDX hold. -/
theorem mB_proper (h : ρ < 2 ^ 32) (h1 : 2 ^ 31 ≤ ra.toNat) (h2 : ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ Kraken.label! l) : ProperProve thr thr.file σN (args (xR ρ) aI) (mB ρ ra s v) :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := proper_prove (x := xR ρ) (A := aI) (ra := ra) fresh (small_rate h) valid_small fits_in h1 h2
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩

theorem mB_regs : reg (mB ρ ra s v) .rax = s ∧ reg (mB ρ ra s v) .rdx = v ∧ reg (mB ρ ra s v) .rdi = 0x31000000#64 ∧ reg (mB ρ ra s v) .rsi = 0x3F000000#64 ∧ rspOf (mB ρ ra s v) = 0x40000008#64 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A byte of the caller's input. -/
theorem in_byte : (args (xR ρ) aI).R 0x31000020#64 := by
  have h1 : recSize (xR ρ) aI = 8 * off aI 7 + (nameBytes aI.names).length := recSize_eq
  have h2 : 24 + (bodyWords aI).length = off aI 7 := body_length
  generalize off aI 7 = n, (nameBytes aI.names).length = k, (bodyWords aI).length = l at h1 h2
  show 0x31000000 ≤ 0x31000020 ∧ 0x31000020 < 0x31000000 + recSize (xR ρ) aI
  rw [h1]
  omega

/-- The prover's variables are below `0x5000000`. -/
theorem static_low {l : Label × Nat} (hl : l ∈ proveImageAll.statics) {i : Nat} (hi : i < l.2) : (addrOf l.1 + BitVec.ofNat 64 i).toNat < 0x5000000 := by
  have h1 := WarmProve.static_rg hostFacts2 hl (inRange_add hi)
  have h2 := WarmProve.static_at hostFacts2 hl
  omega

/-- `Once` of `TOPOLOGY` is not done yet. -/
theorem mB_topo : WordAt (mB ρ ra s v).dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 := fresh_pool.2.of_agree fun i hi ↦ by
  rw [add_ofNat_add]
  exact same_static (x := xR ρ) (A := aI) (ra := ra) fresh topo_static (show 16 + i < 24 by omega)

theorem no_count [Kraken.Labels] {d : DataMem} (h : WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3) (T : Nat) : ¬ TopologyAt T d := fun ⟨_, _, _, _, h', _⟩ ↦ absurd (h'.2.symm.trans h.2) (by decide)

/-- The byte at `p` of the caller's memory. -/
theorem mB_some {p : BitVec 64} (h1 : 4096 ≤ p.toNat) (h2 : p.toNat < 0x40001000) : ((mB ρ ra s v).dmem.get? p).isSome := callMem_some (Nat.le_refl _) h1 h2

private theorem byt_out : ∀ j : Fin 16, ProverAsm.Runtime.LibcWitness.SetupRun.byt (0x3F000010 + j.val) = 0 := by decide +kernel

/-- The two words of the result are 0 at the call. -/
theorem mB_out (h : ρ < 2 ^ 32) {p : BitVec 64} (h1 : 0x3F000010 ≤ p.toNat) (h2 : p.toNat < 0x3F000020) : (mB ρ ra s v).dmem.get? p = some 0 := by
  have hs := small_size (small_rate h)
  have hI : inAt = 0x31000000 := rfl
  have hO : outAt = 0x3F000000 := rfl
  have hl := LaterCall.few_windows
  have e : mN.dmem.get? p = some 0 := by
    rw [mN_get, ite_eq_left (by omega), FirstCall.dX_far (.inr (by omega)), EntryProve.dP_get, ite_eq_left (by omega)]
    unfold EntryProve.bytP EntryLoaded.bytE
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨j, hj⟩ : ∃ j : Fin 16, p.toNat = 0x3F000010 + j.val := ⟨⟨p.toNat - 0x3F000010, by omega⟩, by simp only []; omega⟩
    rw [hj]
    exact congrArg some (byt_out j)
  show (callMem (xR ρ) aI 4096 4096 ra mN.dmem).get? p = _
  rw [callMem_get (Nat.le_refl _), ite_eq_left (by omega)]
  unfold callByte
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]
  rfl

end

theorem rate_five : ¬ (xR 5).RateOk := fun h ↦ absurd h.2 (by decide)

private theorem zero_bytes : ∀ i < 8, (leBytes 8 0)[i]? = some 0 := by decide

/-- Zeros at the two words of the result. -/
theorem zero_out {d : DataMem} (h : ∀ p : BitVec 64, 0x3F000010 ≤ p.toNat → p.toNat < 0x3F000020 → d.get? p = some 0) : OutputWritten d 0x3F000000#64 0 0 := by
  have h8 : ∀ {i : Nat}, i < (leBytes 8 0).length → i < 8 := fun h ↦ by simpa [leBytes] using h
  have key : ∀ o, o = 16 ∨ o = 24 → ∀ i (hi : i < (leBytes 8 0).length), d.get? (at' 0x3F000000#64 o + BitVec.ofNat 64 i) = some (leBytes 8 0)[i] := fun o ho i hi ↦ by
    have hi8 := h8 hi
    have e := zero_bytes i hi8
    rw [List.getElem?_eq_getElem hi] at e
    rw [e]
    unfold at'
    exact h _ (by rcases ho with rfl | rfl <;> bv_omega) (by rcases ho with rfl | rfl <;> bv_omega)
  exact ⟨⟨by decide, key 16 (.inl rfl), fun _ _ ↦ trivial⟩, ⟨by decide, key 24 (.inr rfl), fun _ _ ↦ trivial⟩⟩

end

/-! ## The steps, beside the library -/

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostU

theorem addr_U {l : Label} : addrOf l = @addrOf (@instLabelsOfHost host2) l := by rw [labelsM]

theorem off_codeU {ra : BitVec 64} (h : 2 ^ 31 ≤ ra.toNat) (j : Nat) : Int64.ofBitVec ra ≠ Host.addrOf j := fun e ↦ off_code h j (e.trans (addrM j))

theorem started_U : Started thr σN mN := by rw [Closed.Started.hostSame _ _ sameM]; exact started

theorem mB_topoU {ρ : Nat} {ra s v : BitVec 64} : WordAt (mB ρ ra s v).dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 := by rw [addr_U]; exact mB_topo

theorem mB_betweenU {ρ : Nat} {ra s v : BitVec 64} : Between thr thr.file σN mN σN (mB ρ ra s v) := by
  rw [file_U]
  exact between_U mB_between

theorem mB_properU {ρ : Nat} {ra s v : BitVec 64} (h : ρ < 2 ^ 32) (h1 : 2 ^ 31 ≤ ra.toNat) (h2 : ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ @Kraken.Labels.label! (@instLabelsOfHost host2) l) : ProperProve thr thr.file σN (args (xR ρ) aI) (mB ρ ra s v) := by
  rw [file_U]
  exact prove_U (mB_proper h h1 h2) (by rw [mB_ret h]; exact high h1)

/-- The state after the return from `m`. -/
private def after (m : MachineData) : MachineState := ⟨{ m with regs := m.regs.set64 .rsp (rspOf m + 8) }, retOf m⟩

private theorem ret_step {m : MachineData} {k : Nat} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : Mapped m.dmem (rspOf m) 8) (hw : NoWrap (rspOf m) 8) : _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (· = after m) :=
  step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = after m)) (retq_step hd hm hw (fun _ _ ↦ trivial) rfl)) fun _ h ↦ h.1

private theorem ret_off {ra : BitVec 64} (h1 : 2 ^ 31 ≤ ra.toNat) : ∀ f ∈ offCalls, Int64.ofBitVec ra ≠ Kraken.label! f := high_off (high h1)

private theorem ret_mapped {ρ : Nat} {ra s v : BitVec 64} : Mapped (mB ρ ra s v).dmem 0x40000008#64 8 := callMem_mapped (a := 0x40000008) (Nat.le_refl _) (by decide) (by decide)

/-! ## A wrong status -/

/-- **What a call of a bare `ret` comes to**: its return at the place 1, and if the text held of this entry, this return would be proper. -/
private theorem ret_returns {s : BitVec 64} (hs : s ≠ 0#64) : ∃ (entry : Int64) (m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    Between thr thr.file σN mN σN m ∧ ProperProve thr thr.file σN a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff thr (retOf m) r e ∧ BackFrom m (r 1) ∧ status (r 1).data = s.toNat % 2 ^ 32 ∧ ¬ NoMemory r 0 1 ∧
    (ProveCallsCorrect thr entry → ∃ K' σ', ReturnedProve thr thr.file σN a m K' σ' r 1) := by
  obtain ⟨ra, h1, h2⟩ := ret_free
  obtain ⟨k, hk⟩ := mount_in
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  have hret : retOf (mB 1 ra s 0) = Int64.ofBitVec ra := mB_ret (by decide)
  obtain ⟨r, hr, h0⟩ := trace_U ⟨mB 1 ra s 0, Host.addrOf (k + 8)⟩
  have he : KeepsOff thr (retOf (mB 1 ra s 0)) r bumpW := hret ▸ keeps_off h1 hr
  have hP := mB_properU (ρ := 1) (ra := ra) (s := s) (v := 0) (by decide) h1 h2
  have e1 : r 1 = after (mB 1 ra s 0) := trace_instr hr d8 h0 (ret_step d8 ret_mapped (by show (0x40000008#64).toNat + 8 ≤ 2 ^ 64; decide))
  have back : BackFrom (mB 1 ra s 0) (r 1) := by rw [e1]; exact ⟨rfl, rfl⟩
  have cases1 : ∀ {P : Nat → Prop}, P 0 → P 1 → ∀ i ≤ 1, P i := fun h0 h1 i hi ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, h1]
  have off : ∀ i ≤ 1, ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f := cases1 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d8 d7 instr_ne) (by
    rw [e1]
    show ∀ f ∈ offCalls, retOf (mB 1 ra s 0) ≠ Kraken.label! f
    rw [hret]
    exact ret_off h1)
  have rax : ∀ i ≤ 1, reg (r i).data .rax ≠ 0#64 := cases1 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hs) (by rw [e1]; exact hs)
  refine ⟨_, _, _, r, _, mB_betweenU, hP, hr, h0, he, back, by rw [e1]; rfl, no_refusal off rax (Nat.le_refl _), fun h ↦ ?_⟩
  refine must_return h started_U mB_betweenU hP hr h0 he (J := 1) back.1 (fun i hi ↦ ?_) off rax (cases1 (P := fun i ↦ ∀ T, ¬ TopologyAt T (r i).data.dmem) (by rw [h0]; exact no_count (mB_topoU (ρ := 1) (ra := ra) (s := s) (v := 0))) (by rw [e1]; exact no_count (mB_topoU (ρ := 1) (ra := ra) (s := s) (v := 0))))
  obtain rfl : i = 0 := by omega
  rw [h0, hret]
  exact (off_codeU h1 _).symm

end

/-- **An entry that returns a wrong status at once does not meet the text**: a proper first call of it returns, with status 1. -/
theorem wrong_status_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ ProvePlacement p ∧ Library p ∧ NoProcessBytes p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ ProperProve p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 1) ∧ status (r 1).data = 1 ∧ ¬ ProveCallsCorrect p entry := by
  let _ : Host := hostU
  obtain ⟨entry, m, a, r, e, hB, hP, hr, h0, he, back, st, -, h⟩ := ret_returns (s := 1#64) (by decide)
  have st : status (r 1).data = 1 := st
  refine ⟨hostU, thr, entry, σN, mN, m, a, r, e, loadedM, placement_U, library, noProcessBytes, started_U, hB, hP, hr, h0, he, back, st, fun h' ↦ ?_⟩
  obtain ⟨_, _, R⟩ := h h'
  have O := R.outcome
  rw [st] at O
  rcases O with ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ | ⟨-, _, ⟨h, -⟩, -⟩ <;> exact absurd h (by decide)

/-- **An entry that says "out of memory" and has asked for none does not meet the text**: a proper first call of it returns with status 4, which `ProveOutcome` allows in each memory. -/
theorem no_request_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ ProvePlacement p ∧ Library p ∧ NoProcessBytes p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ ProperProve p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 1) ∧ status (r 1).data = 4 ∧ ProveOutcome a.x (reg m .rsi) a.buf a.cap (r 1).data.dmem 4 ∧ ¬ NoMemory r 0 1 ∧ ¬ ProveCallsCorrect p entry := by
  let _ : Host := hostU
  obtain ⟨entry, m, a, r, e, hB, hP, hr, h0, he, back, st, hn, h⟩ := ret_returns (s := 4#64) (by decide)
  exact ⟨hostU, thr, entry, σN, mN, m, a, r, e, loadedM, placement_U, library, noProcessBytes, started_U, hB, hP, hr, h0, he, back, st, .inr (.inr (.inl rfl)), hn, fun h' ↦ let ⟨_, _, R⟩ := h h'; hn (R.refused st)⟩

/-! ## A byte outside -/

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostU

/-- **The store and the `ret` after it**, from a proper call at the rate 5 whose state is `m`: with 16 in RAX, and in RDX a word whose first byte is not the input's byte at `0x31000020`. -/
private theorem store_refused {m : MachineData} {ra v : BitVec 64} {k : Nat} (h1 : 2 ^ 31 ≤ ra.toNat) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.CgroupMount0.code k)
    (hv : some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ m.dmem.get? 0x31000020#64) (hret : retOf m = Int64.ofBitVec ra) (hP : ProperProve thr thr.file σN (args (xR 5) aI) m) (hB : Between thr thr.file σN mN σN m)
    (hout : ∀ p : BitVec 64, 0x3F000010 ≤ p.toNat → p.toNat < 0x3F000020 → m.dmem.get? p = some 0) (htopo : WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3)
    (hsome : ∀ p : BitVec 64, 4096 ≤ p.toNat → p.toNat < 0x40001000 → (m.dmem.get? p).isSome) (hrax : reg m .rax = 16#64) (hrdx : reg m .rdx = v) (hrdi : reg m .rdi = 0x31000000#64) (hrsi : reg m .rsi = 0x3F000000#64)
    (hrsp : rspOf m = 0x40000008#64) (hretw : Mapped m.dmem 0x40000008#64 8) : ∃ r : Nat → MachineState, Trace r ∧ r 0 = ⟨m, Host.addrOf (k + 7)⟩ ∧ KeepsOff thr (retOf m) r bumpW ∧ BackFrom m (r 2) ∧ status (r 2).data = 16 ∧
      ProveOutcome (xR 5) (reg m .rsi) (args (xR 5) aI).buf (args (xR 5) aI).cap (r 2).data.dmem 16 ∧ (∃ q, (args (xR 5) aI).R q ∧ (r 2).data.dmem.get? q ≠ m.dmem.get? q) ∧ ¬ ProveCallsCorrect thr (Host.addrOf (k + 7)) := by
  have d6 := placed_get hk (j := 6) rfl
  have d7 := placed_get hk (j := 7) rfl
  have d8 := placed_get hk (j := 8) rfl
  obtain ⟨r, hr, h0⟩ := trace_U ⟨m, Host.addrOf (k + 7)⟩
  have he : KeepsOff thr (retOf m) r bumpW := hret ▸ keeps_off h1 hr
  have hq : (args (xR 5) aI).R 0x31000020#64 := in_byte
  have hmap : Mapped m.dmem 0x31000020#64 8 := fun i hi ↦ hsome _ (by bv_omega) (by bv_omega)
  -- the store, and the return after it
  let m1 : MachineData := { m with dmem := put m.dmem 0x31000020#64 v }
  have far : ∀ q, ¬ InRange 0x31000020#64 8 q → m1.dmem.get? q = m.dmem.get? q := fun q h ↦ put_out h
  have hret1 : retOf m1 = retOf m := by
    unfold retOf
    refine congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (Option.getD x 0))) (LibcWitness.loadInt_congr fun i hi ↦ far _ fun hx ↦ ?_)
    have hs : rspOf m1 = 0x40000008#64 := hrsp
    rw [hs] at hx
    unfold InRange at hx
    bv_omega
  have map1 : Mapped m1.dmem (rspOf m1) 8 := fun i hi ↦ by
    have hs : rspOf m1 = 0x40000008#64 := hrsp
    rw [hs, far _ (by unfold InRange; bv_omega)]
    exact hretw i hi
  have e1 : r 1 = ⟨m1, Host.addrOf (k + 7 + 1)⟩ := trace_instr hr d7 h0 (step1_mono (step1In_fr (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (P := (· = ⟨m1, Host.addrOf (k + 7 + 1)⟩))
    (store_step d7 (a := 0x31000020#64) (fun _ ↦ by rw [base_addr, show m.regs.get64 .rdi = 0x31000000#64 from hrdi]; rfl) hmap (by unfold NoWrap; decide) (fun _ _ ↦ trivial) (by
      rw [show m.regs.get64 .rdx = v from hrdx]))) fun _ h ↦ h.1)
  have e2 : r 2 = after m1 := trace_instr hr d8 e1 (ret_step d8 map1 (by show (rspOf m).toNat + 8 ≤ 2 ^ 64; rw [hrsp]; decide))
  have back : BackFrom m (r 2) := by rw [e2]; exact ⟨hret1, rfl⟩
  have st : status (r 2).data = 16 := by
    rw [e2]
    show (reg m .rax).toNat % 2 ^ 32 = 16
    rw [hrax]
    rfl
  have hd : (r 2).data.dmem = m1.dmem := by rw [e2]; rfl
  have changed : (r 2).data.dmem.get? 0x31000020#64 ≠ m.dmem.get? 0x31000020#64 := by
    have h := (put_word m.dmem 0x31000020#64 v).byte (i := 0) (by decide)
    rw [show 0x31000020#64 + BitVec.ofNat 64 0 = 0x31000020#64 by decide] at h
    rw [hd]
    exact fun h' ↦ hv (h.symm.trans h')
  have out : ProveOutcome (xR 5) (reg m .rsi) (args (xR 5) aI).buf (args (xR 5) aI).cap (r 2).data.dmem 16 := by
    refine .inr (.inr (.inr (.inl ⟨rfl, rate_five, ?_⟩)))
    rw [hrsi, hd]
    refine zero_out fun q h1 h2 ↦ ?_
    rw [far _ (by unfold InRange; bv_omega)]
    exact hout _ h1 h2
  refine ⟨r, hr, h0, he, back, st, out, ⟨_, hq, changed⟩, fun h ↦ ?_⟩
  have cases2 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ i ≤ 2, P i := fun h0 h1 h2 i hi ↦ by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h0, h1, h2]
  have hax : reg m .rax ≠ 0#64 := by rw [hrax]; decide
  have topo1 : WordAt m1.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 := htopo.of_agree fun i hi ↦ far _ fun hx ↦ by
    have h3 := static_low topo_static (show 16 + i < 24 by omega)
    rw [← addr_U] at h3
    rw [add_ofNat_add] at hx
    unfold InRange at hx
    dsimp only at h3
    generalize addrOf topologyLabel + BitVec.ofNat 64 (16 + i) = q at hx h3
    bv_omega
  have R : ∃ K' σ', ReturnedProve thr thr.file σN (args (xR 5) aI) m K' σ' r 2 := by
    refine must_return h started_U hB hP hr h0 he (J := 2) back.1 (fun i hi ↦ ?_)
      (cases2 (P := fun i ↦ ∀ f ∈ offCalls, (r i).pc ≠ Kraken.label! f) (by rw [h0]; exact instr_off d7 d6 instr_ne) (by rw [e1]; exact instr_off d8 d7 instr_ne) (by
        rw [e2]
        show ∀ f ∈ offCalls, retOf m1 ≠ Kraken.label! f
        rw [hret1, hret]
        exact ret_off h1))
      (cases2 (P := fun i ↦ reg (r i).data .rax ≠ 0#64) (by rw [h0]; exact hax) (by rw [e1]; exact hax) (by rw [e2]; exact hax))
      (cases2 (P := fun i ↦ ∀ T, ¬ TopologyAt T (r i).data.dmem) (by rw [h0]; exact no_count htopo) (by rw [e1]; exact no_count topo1) (by rw [e2]; exact no_count topo1))
    rw [hret]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; exact (off_codeU h1 _).symm
    · rw [e1]; exact (off_codeU h1 _).symm
  obtain ⟨_, _, R⟩ := R
  refine changed (R.memory _ fun hx ↦ ?_)
  have hc := hP.own _ (.inl hq)
  rcases hx with hx | hx | hx | hx | hx
  · refine hx.elim (fun hx ↦ ?_) fun hx ↦ (hP.apart.1 _ hq).2.1 (by simpa using hx)
    rw [hrsi] at hx
    exact absurd (show (0x31000020#64 - (0x3F000000#64 + BitVec.ofNat 64 16)).toNat < 16 from hx) (by decide)
  · exact (hP.apart.1 _ hq).2.2 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact hc.1 hx
  · exact hc.2 hx
  · exact ProverAsm.Runtime.not_none_of_some (hmap 0 (by decide)) (by simpa using hx)

end

/-- **An entry that returns properly but for one write does not meet the text**: a proper first call of it at the rate 5 returns with status 16 and the right words in the output, and it has changed a byte of the caller's input. -/
theorem wrong_write_refused : ∃ (_ : Host) (p : Thread) (entry : Int64) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64),
    CodeLoaded ∧ ProvePlacement p ∧ Library p ∧ NoProcessBytes p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ ProperProve p p.file σ a m ∧ Trace r ∧ r 0 = ⟨m, entry⟩ ∧ KeepsOff p (retOf m) r e ∧
    BackFrom m (r 2) ∧ status (r 2).data = 16 ∧ ProveOutcome a.x (reg m .rsi) a.buf a.cap (r 2).data.dmem 16 ∧ (∃ q, a.R q ∧ (r 2).data.dmem.get? q ≠ m.dmem.get? q) ∧ ¬ ProveCallsCorrect p entry := by
  let _ : Host := hostU
  obtain ⟨ra, h1, h2⟩ := ret_free
  obtain ⟨k, hk⟩ := mount_in
  have h5 : 5 < 2 ^ 32 := by decide
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ (atCall (xR 5) aI ra mN).dmem.get? 0x31000020#64 := by
    by_cases h : some (0 : UInt8) = (atCall (xR 5) aI ra mN).dmem.get? 0x31000020#64
    · exact ⟨1, fun h' ↦ absurd (h'.trans h.symm) (by decide)⟩
    · exact ⟨0, h⟩
  have hv : some (UInt8.ofNat (v.toNat / 256 ^ 0)) ≠ (mB 5 ra 16#64 v).dmem.get? 0x31000020#64 := by rw [mB_dmem]; exact hv
  have hret : retOf (mB 5 ra 16#64 v) = Int64.ofBitVec ra := mB_ret h5
  have hP := mB_properU (ρ := 5) (ra := ra) (s := 16#64) (v := v) h5 h1 h2
  have hout := fun p ↦ mB_out (ρ := 5) (ra := ra) (s := 16#64) (v := v) h5 (p := p)
  have htopo := mB_topoU (ρ := 5) (ra := ra) (s := 16#64) (v := v)
  have hsome := fun p ↦ mB_some (ρ := 5) (ra := ra) (s := 16#64) (v := v) (p := p)
  have hB := mB_betweenU (ρ := 5) (ra := ra) (s := 16#64) (v := v)
  obtain ⟨hrax, hrdx, hrdi, hrsi, hrsp⟩ := mB_regs (ρ := 5) (ra := ra) (s := 16#64) (v := v)
  have hretw : Mapped (mB 5 ra 16#64 v).dmem 0x40000008#64 8 := ret_mapped
  obtain ⟨r, hr, h0, he, h⟩ := store_refused h1 hk hv hret hP hB hout htopo hsome hrax hrdx hrdi hrsi hrsp hretw
  exact ⟨hostU, thr, _, σN, mN, _, _, r, _, loadedM, placement_U, library, noProcessBytes, started_U, hB, hP, hr, h0, he, h⟩

end ProverEnd.EntryTwo.Wrong

#guard_axioms ProverEnd.EntryTwo.Wrong.waits_refused
#guard_axioms ProverEnd.EntryTwo.Wrong.wrong_status_refused
#guard_axioms ProverEnd.EntryTwo.Wrong.no_request_refused
#guard_axioms ProverEnd.EntryTwo.Wrong.wrong_write_refused
