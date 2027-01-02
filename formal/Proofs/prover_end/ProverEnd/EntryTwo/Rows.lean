import ProverEnd.EntryTwo.States
import ProverEnd.EndPremises
import ProverAsm.Witness.SmallInput
import ProverX64V3Clmul.Shim.C11.ExecuteReturnsTarget
import ProverX64V3Clmul.Shim.ProveJoin.EachTarget
import ProverX64V3Clmul.Shim.ProveJoin.Closed
import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
import ProverAsm.Heavy

/-!
# States with two threads that meet the premises of the entry's rows (x86-64)

Each theorem gives ONE host, library, process, call and execution that meet all premises of a row together. The process is that of `States.lean`, with the limits that are said there: one model library, which is code on the host, and the second thread in the library's state.
The call is on a small input on which the executor halts after one step (`SmallInput.lean`), with a buffer that is not empty.

Three calls: **later**, which finds a ready pool of two threads; **first use**, where two threads are detected and no pool is there; **first**, of a process that has done nothing yet. The last one's count of threads is not known before its run.

- `later_call`, `firstUse_call`, `first_call`: the end statement of Prove (`ProveCorrect`, C11.11), and Execute's.
- `proveRun_later`, `proveRun_firstUse`: C11.06 and C11.07 for Prove.
- `execute_later`, `execute_firstUse`: C11.06 and C11.07 for Execute.
- `packet_later`, `packet_firstUse`: C5.08.
- `start_later`, `start_firstUse`: C11.02, the decoder, at the call of `start` on the execution of Prove.

**Left out**: `FewOn`, that each state of the execution has fewer than `2 ^ 56` threads. It speaks of all states of the execution, so it is a part of the run's proof. At the entry it holds, as the count is 2.
-/

namespace ProverEnd.EntryTwo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.Hrk (HrkCallsWith HrkCallsOn CallSpec)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.SmallInput
open ProverX64V3Clmul.DispKit (Trace exists_trace BackFrom CallOff)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverX64V3Clmul.Shim.ProveJoin ProverX64V3Clmul.Shim.ProveJoin.Example
open Frozen.P08 (exitHost)
open Deployment.C5.Target (PacketCall EvalPlaces)

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-! ## The return address -/

/-- **A return address that is at no code and at no function that ends the process.** -/
theorem ret_free : ∃ ra : BitVec 64, 2 ^ 31 ≤ ra.toNat ∧ ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ Kraken.label! l := by
  by_contra h
  push Not at h
  have at_ : ∀ i : Fin 43, ∃ j : Fin 42, Int64.ofBitVec (0xFFFFFFFFFFFFFFFF#64 - BitVec.ofNat 64 i.val) = Kraken.label! (stopEntries.getD j.val "") := fun i ↦ by
    obtain ⟨l, hl, e⟩ := h (0xFFFFFFFFFFFFFFFF#64 - BitVec.ofNat 64 i.val) (by have := i.isLt; bv_omega)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact ⟨⟨j, hj⟩, by rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  choose f hf using at_
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have h1 := (hf i).trans ((congrArg (fun k : Fin 42 ↦ (Kraken.label! (stopEntries.getD k.val "") : Int64)) e).trans (hf j).symm)
  have h2 := congrArg Int64.toBitVec h1
  simp only [Int64.toBitVec_ofBitVec] at h2
  have := i.isLt
  have := j.isLt
  exact hij (Fin.ext (by bv_omega))

theorem off_code {ra : BitVec 64} (h : 2 ^ 31 ≤ ra.toNat) (j : Nat) : Int64.ofBitVec ra ≠ Host.addrOf j := fun e ↦ by
  have := (addr_low j).2
  rw [← e, Int64.toBitVec_ofBitVec] at this
  omega

/-- The thread-locals are at the same places with data at `a`. -/
theorem exit_cell [Host] {a : Int64} : @addrOf (@instLabelsOfHost (exitHost [a])) workerIdDtpoffLabel = addrOf workerIdDtpoffLabel := by rw [mask_inst]

/-- No code is there, so the host with data at the return address is the same one. -/
theorem exit_host {ra : BitVec 64} (h : 2 ^ 31 ≤ ra.toNat) : exitHost [Int64.ofBitVec ra] = host2 := mask_none fun k hk ↦ off_code h k (List.mem_singleton.1 hk).symm

/-- **The library keeps off the return address.** -/
theorem keeps_off {ra : BitVec 64} (h : 2 ^ 31 ≤ ra.toNat) {T : Nat → MachineState} (hT : Trace T) : KeepsOff thr (Int64.ofBitVec ra) T bumpW := by
  have h0 := hrkCalls_of_lib dfKept2 entropy2 libc_in (400 + 1312) (400 + 1312)
  have hc : ProverAsm.Runtime.Hrk.HrkCalls rtN (400 + 1312) bumpW seenE := HrkCallsWith.unmapped h0
  have off : ∀ {st : MachineState} {P : MachineState → Prop}, Eventually (step1 Host.exe) P st → (∀ r, P r → BackFrom st.data r) → CallOff (· ∈ [Int64.ofBitVec ra]) T st P := fun {st P} h1 hP ↦ by
    have h' : ∀ H : Host, H = host2 → Eventually (step1 (@Host.exe H)) P st := by
      rintro _ rfl
      exact h1
    exact NativeRustcX64.Eventually.callOff (Bad := (· ∈ [Int64.ofBitVec ra])) (h' _ (exit_host h)) hT hP
  have weak : ∀ {l : Label} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}, (∀ m m', Q m m' → Q' m m') → CallSpec ProverAsm.Runtime.Hrk.Comes l P Q → CallSpec (CallOff (· ∈ [Int64.ofBitVec ra]) T) l P Q' :=
    fun hQ h m hm ↦ off ((h m hm).mono fun _ h ↦ ⟨h.1, h.2.1, hQ _ _ h.2.2⟩) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hR : HrkCallsWith rtN (CallOff (· ∈ [Int64.ofBitVec ra]) T) (fun _ _ _ _ ↦ True) (400 + 1312) bumpW anyAnswer :=
    ⟨hc.errno, fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (hc.getrandom σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (hc.syscall σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (hc.read σ),
      fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, trivial⟩) (hc.open64 σ)⟩
  have key : ∀ H : Host, H = host2 → @Library H thr ∧ @HrkCallsWith H rtN (CallOff (· ∈ [Int64.ofBitVec ra]) T) (fun _ _ _ _ ↦ True) (400 + 1312) bumpW anyAnswer := by
    rintro _ rfl
    exact ⟨library, hR⟩
  exact ⟨(key _ (exit_host h)).1, (key _ (exit_host h)).2⟩

/-- **The library answers each request for random bytes** of an execution. -/
theorem answers {T : Nat → MachineState} (hT : Trace T) : HrkCallsOn T rtN (400 + 1312) bumpW seenE :=
  (HrkCallsWith.unmapped (hrkCalls_of_lib dfKept2 entropy2 libc_in (400 + 1312) (400 + 1312))).on hT

/-! ## The call -/

/-- The state at the call of the input `x` from the memory of `m0`. -/
def atCall (x : Input) (A : Areas) (ra : BitVec 64) (m0 : MachineData) : MachineData := callM x A 4096 4096 ra m0.dmem

/-- Its arguments, for a buffer of 4096 units: 256 KiB of stack. -/
def args (x : Input) (A : Areas) : Args := ⟨x, inR x A, BitVec.ofNat 64 bufAt, 4096, 0x40000⟩

section
variable {x : Input} {A : Areas} {σ : RtState} {K : BitVec 64 → Prop} {m0 : MachineData} {ra : BitVec 64}

theorem between (B : Base thr σ K m0 4096) : Between thr K σ m0 σ (atCall x A ra m0) :=
  between_base (Sw := thr.Sw) B (Nat.le_refl _) (Nat.le_refl _) (.refl _ _ _) (fun q _ ↦ by
    by_cases hn : NoByte q
    · obtain ⟨_, -, -, hU⟩ := B.inv.1.1
      exact .inr ⟨hU q hn, hn.symm⟩
    · exact .inl hn) fun _ _ hn ↦ hn.symm

theorem proper_prove (B : Base thr σ K m0 4096) (h : Small x A) (hv : ValidInput x) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (h1 : 2 ^ 31 ≤ ra.toNat) (h2 : ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ Kraken.label! l) :
    ProperProve thr K σ (args x A) (atCall x A ra m0) :=
  properProve_base (Sw := thr.Sw) B (Nat.le_refl _) (.refl _ _ _) h hv hf (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ _ _ ↦ off_code h1 _) h2

theorem proper_execute (B : Base thr σ K m0 4096) (h : Small x A) (hv : ValidInput x) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (h1 : 2 ^ 31 ≤ ra.toNat) :
    Proper thr K σ (args x A) (atCall x A ra m0) :=
  proper_base (Sw := thr.Sw) B (Nat.le_refl _) (.refl _ _ _) h hv hf (by decide) (by decide) (by decide) fun _ _ _ _ _ _ ↦ off_code h1 _

theorem ret_at (h : Small x A) : retOf (atCall x A ra m0) = Int64.ofBitVec ra := callM_ret (Nat.le_refl _) (small_size h)

/-- The prover's data is as before the call. -/
theorem same_data (B : Base thr σ K m0 4096) {q : BitVec 64} (h : 4096 ≤ q.toNat ∧ q.toNat < 0x31000000) : (atCall x A ra m0).dmem.get? q = m0.dmem.get? q :=
  callMem_same (Nat.le_refl _) h.1 h.2 (B.there q h.1 (by omega))

theorem same_static (B : Base thr σ K m0 4096) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {i : Nat} (hi : i < s.2) :
    (atCall x A ra m0).dmem.get? (addrOf s.1 + BitVec.ofNat 64 i) = m0.dmem.get? (addrOf s.1 + BitVec.ofNat 64 i) := same_data B (by
  have h1 := WarmProve.static_rg hostFacts2 hs (ProverAsm.Runtime.inRange_add hi)
  have h2 := WarmProve.static_at hostFacts2 hs
  omega)

theorem topo_static : ((topologyLabel, 24) : Label × Nat) ∈ proveImageAll.statics := by decide +kernel
theorem pool_static : ((poolLabel, 16) : Label × Nat) ∈ proveImageAll.statics := by decide +kernel

theorem two_kept (B : Base thr σ K m0 4096) (h : TopologyAt 2 m0.dmem) : TopologyAt 2 (atCall x A ra m0).dmem :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun _ hi ↦ same_static B topo_static (Nat.lt_of_lt_of_le hi (by decide))

theorem pool_kept (B : Base thr σ K m0 4096) : PoolUninit (atCall x A ra m0).dmem ↔ PoolUninit m0.dmem := by
  have h : ∀ i < 4, (atCall x A ra m0).dmem.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) = m0.dmem.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact same_static B pool_static (show 8 + i < 16 by omega)
  exact ⟨fun hp ↦ hp.of_agree fun i hi ↦ (h i hi).symm, fun hp ↦ hp.of_agree h⟩

end

/-- **The input of the calls**: a program of two instructions, whose run has one step. -/
abbrev xI : Input := sInput

/-- Its records. -/
def aI : Areas where
  instructions := [[0, 0, 1, 2] ++ zeros 8, [0, 0, 1, 2] ++ zeros 8]
  hints := []
  armSizes := []
  names := []
  streams := []
  entries := []
  values := []

theorem small_in : Small xI aI where
  encodes := by
    have hnil : ∀ {α β : Type} (r : α → β → Prop), AllPairs r [] [] := fun _ ↦ ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    refine ⟨⟨by simp [aI, sInput, sProg], fun i h h' ↦ ?_⟩, ⟨[], .refl _, .nil, hnil _, rfl⟩, fun _ h ↦ absurd h List.not_mem_nil, hnil _, rfl, rfl⟩
    have key : OpRec ([0, 0, 1, 2] ++ zeros 8) (sProg.instructions ⟨0, by decide⟩) := ⟨0, 1, 2, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩
    have h2 : i < 2 := h
    simp only [List.getElem_map]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact key
  frame := by decide
  rate := by decide
  counts := by decide +kernel
  size := by decide +kernel
  words := by decide +kernel
  widths := by decide +kernel

theorem fits_in : ProverAsm.Model.Segments.eventsFit xI.adv = true := by decide +kernel

theorem halts_in : ∃ ex, xI.execution = .ok ex := ⟨_, execution_small⟩

theorem witness_in : ∃ W ex, xI.execution = .ok ex ∧ LeanVM.Prover.witness? xI.prog xI.input ex = some W := let ⟨W, h⟩ := witness_small; ⟨W, _, execution_small, h⟩

end

/-! ## C11.11 · The end statements -/

/-- The count of threads is small wherever it is known, in the state `st`: `FewOn` at one place. -/
def FewAt [Host] (st : MachineState) : Prop := ∀ T, TopologyAt T st.data.dmem → FewThreads T

theorem few_two [Host] {st : MachineState} (h : TopologyAt 2 st.data.dmem) : FewAt st := fun T hT ↦ by
  obtain ⟨p, e, h1, h2, -, hs, -⟩ := h
  obtain ⟨p', e', h1', h2', -, hs', -⟩ := hT
  have h3 := h1.2.symm.trans h1'.2
  have h4 := h2.2.symm.trans h2'.2
  unfold FewThreads
  omega

/-- **The premises of `ProveCorrect` and of `ExecuteCorrect`** on the process `p` with the calling thread's caller at `m0` and the two calls from `m`, on one execution of each: `r` of Prove, `r'` of Execute. `K`: what the prover keeps. `e`: the address of `errno`. But for `FewOn`, for
which there is `FewAt` at the entry. -/
structure EndPremises [Host] (p : Thread) (K : BitVec 64 → Prop) (σ : RtState) (m0 m : MachineData) (a : Args) (r r' : Nat → MachineState) (e : BitVec 64) : Prop where
  code : CodeLoaded
  placed : ProvePlacement p
  library : Library p
  noBytes : NoProcessBytes p
  between : Between p K σ m0 σ m
  prove : ProperProve p K σ a m
  trace : Trace r
  start : r 0 = ⟨m, Kraken.label! proveLabel⟩
  keepsOff : KeepsOff p (retOf m) r e
  few : FewAt (r 0)
  execute : Proper p K σ a m
  trace' : Trace r'
  start' : r' 0 = ⟨m, Kraken.label! executeLabel⟩
  keepsOff' : KeepsOff p (retOf m) r' e
  halts : ∃ ex, a.x.execution = .ok ex
  rate : a.x.RateOk

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

theorem end_of {σ : RtState} {K : BitVec 64 → Prop} {m0 : MachineData} {ra : BitVec 64} (B : Base thr σ K m0 4096) (h1 : 2 ^ 31 ≤ ra.toNat) (h2 : ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ Kraken.label! l)
    (hf : ∀ T, TopologyAt T (atCall xI aI ra m0).dmem → FewThreads T) : ∃ r r', EndPremises thr K σ m0 (atCall xI aI ra m0) (args xI aI) r r' bumpW := by
  obtain ⟨r, hr, h0⟩ := exists_trace ⟨atCall xI aI ra m0, Kraken.label! proveLabel⟩
  obtain ⟨r', hr', h0'⟩ := exists_trace ⟨atCall xI aI ra m0, Kraken.label! executeLabel⟩
  exact ⟨r, r', {
    code := loaded
    placed := placement
    library := library
    noBytes := noProcessBytes
    between := between B
    prove := proper_prove B small_in valid_small fits_in h1 h2
    trace := hr
    start := h0
    keepsOff := ret_at (m0 := m0) (ra := ra) small_in ▸ keeps_off h1 hr
    few := fun T hT ↦ hf T (by rw [h0] at hT; exact hT)
    execute := proper_execute B small_in valid_small fits_in h1
    trace' := hr'
    start' := h0'
    keepsOff' := ret_at (m0 := m0) (ra := ra) small_in ▸ keeps_off h1 hr'
    halts := halts_in
    rate := rate_small }⟩

end

/-- **C11.11, a later call, with a pool of two threads.** `Inv` is the invariant that the proof of the end statements has for `Ready`. -/
theorem later_call : ∃ (_ : Host) (p : Thread) (K : BitVec 64 → Prop) (σ : RtState) (m0 m : MachineData) (a : Args) (r r' : Nat → MachineState) (e : BitVec 64),
    Inv p σ K m0 ∧ EndPremises p K σ m0 m a r r' e ∧ TopologyAt 2 m.dmem ∧ ¬ PoolUninit m.dmem ∧ σ.tls 1 ≠ 0 := by
  let _ : Host := host2
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) warm warm_pool.1
  obtain ⟨r, r', h⟩ := end_of warm h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mR, 0⟩) hT T hT'
  exact ⟨host2, thr, KW, σW, mR, _, _, r, r', _, warm.inv, h, hT, fun hp ↦ warm_pool.2 ((pool_kept warm).1 hp), second_thread⟩

/-- **C11.11, the first use of the pool**: two threads are detected, and no pool is there. Each dispatch of the call reads the count 2, so a setup that comes back has made one worker. -/
theorem firstUse_call : ∃ (_ : Host) (p : Thread) (K : BitVec 64 → Prop) (σ : RtState) (m0 m : MachineData) (a : Args) (r r' : Nat → MachineState) (e : BitVec 64),
    Inv p σ K m0 ∧ EndPremises p K σ m0 m a r r' e ∧ TopologyAt 2 m.dmem ∧ PoolUninit m.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) detected two_detected
  obtain ⟨r, r', h⟩ := end_of detected h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mT, 0⟩) hT T hT'
  exact ⟨host2, thr, thr.file, σN, mT, _, _, r, r', _, detected.inv, h, hT, (pool_kept detected).2 no_pool⟩

/-- **C11.11, the first call of a process** that starts at `m0`. Its count of threads is not known yet. -/
theorem first_call : ∃ (_ : Host) (p : Thread) (σ : RtState) (m0 m : MachineData) (a : Args) (r r' : Nat → MachineState) (e : BitVec 64),
    Started p σ m0 ∧ EndPremises p p.file σ m0 m a r r' e ∧ PoolUninit m.dmem ∧ ∀ T, ¬ TopologyAt T m.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have none_ : ∀ T, ¬ TopologyAt T (atCall xI aI ra mN).dmem := fun T ⟨_, _, _, _, h, _⟩ ↦ by
    have h3 : ProverAsm.Runtime.WordAt (atCall xI aI ra mN).dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 := fresh_pool.2.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact same_static fresh topo_static (show 16 + i < 24 by omega)
    exact absurd (h.2.symm.trans h3.2) (by decide)
  obtain ⟨r, r', h⟩ := end_of fresh h1 h2 fun T hT ↦ absurd hT (none_ T)
  exact ⟨host2, thr, σN, mN, _, _, r, r', _, started, h, (pool_kept fresh).2 fresh_pool.1, none_⟩

/-! ## C11.06 and C11.07 · Prove -/

section
variable [Host] {p : Thread} {K : BitVec 64 → Prop} {σ : RtState} {m0 m : MachineData} {a : Args} {r r' : Nat → MachineState} {e : BitVec 64}

/-- The library's contracts at the stacks of the calls below Prove. -/
theorem prove_library (B : Library p) {S : Nat} (h1 : 2 * p.rt.budget + 131072 ≤ 912 + S) (h2 : p.rt.budget + 68736 ≤ p.Sw) :
    ProveLibraryDf p.rt S p.Sw (p.rt.budget + 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232 + segRunFrame + ProverX64V3Clmul.Execute.ExecOnce.frameSize) p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off := by
  have f1 : ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232 + segRunFrame + ProverX64V3Clmul.Execute.ExecOnce.frameSize + 1696 + 6128 ≤ 130160 := by decide +kernel
  exact {
    contracts := B.contracts
    df := B.flag
    build := by omega
    layout := by omega
    once := by omega
    worker := by omega }

/-- **A proper call is one of `ProveRun`**, at the stacks of the join. -/
theorem run_of (P : EndPremises p K σ m0 m a r r' e) (I : Inv p σ K m) {V : ProverAsm.Runtime.Hrk.Seen} (hV : HrkCallsOn r p.rt p.rt.budget e V) : ∃ b R M t kp ke,
    b.m0 = m ∧ b.σ₀ = σ ∧ b.rt = p.rt ∧ b.S = a.n - 912 ∧
      ProveRun r b a.x R M t p.tb p.off p.Sw (p.rt.budget + 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232) (p.rt.budget + 6128) kp ke V e := by
  have hl : AllPlaced := ⟨fun f hf ↦ P.code f (List.mem_append_left _ hf), fun f hf ↦ P.code f (List.mem_append_right _ hf)⟩
  have at_ : ∀ (i : Nat) {j : Nat} {dir : List (String × Program)} {l : String} {F : Program} (_ : ProverAsm.Statement.X64.proverDirs[i]? = some dir) (_ : dir[j]? = some (l, F)), ∃ k, Placed F k := fun i {j dir l F} ha hb ↦
    hl.1 (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨k, hk⟩ := at_ 9 (j := 10) rfl rfl
  obtain ⟨kp, hkp⟩ := at_ 9 (j := 0) rfl rfl
  obtain ⟨ke, hke⟩ := at_ 9 (j := 1) rfl rfl
  have L := P.placed
  have C := P.prove
  obtain ⟨r1, r2⟩ := C.room
  have hS : a.n = ProverX64V3Clmul.Shim.frameSize + (a.n - 912) := (show a.n = 912 + (a.n - 912) by omega)
  obtain ⟨M, t, hK, hs, hc, hx⟩ := legalProve (S := a.n - 912) L hS hk I C
  have f2 : 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame ≤ 68736 := by decide +kernel
  exact ⟨ctxOf p σ a m k (a.n - 912), InMem a.R m.dmem, M, t, kp, ke, rfl, rfl, rfl, rfl, {
    hints := C.hints
    listed := hl.1
    more := hl.2
    entry := hk
    execution := hke
    core := hkp
    link := L.prove.toBuildRunLink
    sections := L.sections
    execLink := ⟨L.link.path, L.aligned, Nat.pos_of_ne_zero fun h ↦ L.positive _ (by simp) (BitVec.eq_of_toNat_eq h)⟩
    objects := by
      show ExecOnlyAt σ p.tb (ProverX64V3Clmul.Shim.frameSize + (a.n - 912)) 1 _ a.buf a.cap m
      rw [← hS]
      exact hx
    library := prove_library (S := a.n - 912) P.library (by omega) r2
    profile := P.library.profile
    room := ⟨Nat.le_refl _, by omega, Nat.le_add_right _ _⟩
    legal := hc
    kept := hs.objects.1
    valid := C.valid
    rate := C.rate
    trace := P.trace
    start := P.start.trans (congrArg (fun a ↦ (⟨m, a⟩ : MachineState)) (hk.label (j := 0) (l := ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel) rfl))
    random := hV
    mask := (hs.file.table (".LCPI1124_0", ProverAsm.Runtime.Hrk.pathMask) (by decide +kernel)).1
    tables := L.positive _ (by simp)
    replay := replay_of_execute a.x }⟩

end

/-- **The premises of `ProveReturnsClassified` and `ProveAbiFrame` in a later call**, with a pool of two threads, and the rate is taken. -/
theorem proveRun_later : ∃ (_ : Host) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : ProverAsm.Runtime.Hrk.Seen) (eno : BitVec 64),
    ProveRun r b x R M t tb off Sw S Sc kp ke V eno ∧ FewAt (r 0) ∧ x.RateOk ∧ (∃ ex, x.execution = .ok ex) ∧ TopologyAt 2 b.m0.dmem ∧ ¬ PoolUninit b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 := by
  let _ : Host := host2
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) warm warm_pool.1
  obtain ⟨r, r', h⟩ := end_of warm h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mR, 0⟩) hT T hT'
  obtain ⟨b, R, M, t, kp, ke, e1, e2, -, -, P⟩ := run_of h (inv_step warm.inv h.between) (answers h.trace)
  exact ⟨host2, r, b, _, R, M, t, _, _, _, _, _, kp, ke, _, _, P, h.few, h.rate, h.halts, e1 ▸ hT, fun hp ↦ warm_pool.2 ((pool_kept warm).1 (e1 ▸ hp)), e2 ▸ second_thread⟩

/-- **The same at the first use of the pool.** -/
theorem proveRun_firstUse : ∃ (_ : Host) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : ProverAsm.Runtime.Hrk.Seen) (eno : BitVec 64),
    ProveRun r b x R M t tb off Sw S Sc kp ke V eno ∧ FewAt (r 0) ∧ x.RateOk ∧ (∃ ex, x.execution = .ok ex) ∧ TopologyAt 2 b.m0.dmem ∧ PoolUninit b.m0.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) detected two_detected
  obtain ⟨r, r', h⟩ := end_of detected h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mT, 0⟩) hT T hT'
  obtain ⟨b, R, M, t, kp, ke, e1, -, -, -, P⟩ := run_of h (inv_step detected.inv h.between) (answers h.trace)
  exact ⟨host2, r, b, _, R, M, t, _, _, _, _, _, kp, ke, _, _, P, h.few, h.rate, h.halts, e1 ▸ hT, e1 ▸ (pool_kept detected).2 no_pool⟩

/-! ## C11.06 and C11.07 · Execute -/

section
variable [Host] {p : Thread} {K : BitVec 64 → Prop} {σ : RtState} {m0 m : MachineData} {a : Args} {r r' : Nat → MachineState} {e : BitVec 64}

/-- **A proper call is a legal one of the join**, on an execution with what `AtExit` asks. -/
theorem call_of (P : EndPremises p K σ m0 m a r r' e) (I : Inv p σ K m) : ∃ c : ProverX64V3Clmul.Shim.ExecuteJoin.Call, AllPlaced ∧ c.Legal ∧ r' 0 = c.start ∧ AtExit c r' anyAnswer e ∧ c.m = m ∧ c.σ = σ ∧ c.x = a.x := by
  obtain ⟨⟨n, Sw, x, R, buf, cap, mc, rt, σc, tb, off, M, t, pool⟩, hc, e1, e2, e3, e4, -, -, -, e5, e6, e7, -⟩ := legal_of P.placed.toPlacement P.library I P.execute
  dsimp only at e1 e2 e3 e4 e5 e6 e7
  subst e1 e2 e3 e4 e5 e6 e7
  refine ⟨_, ⟨fun f hf ↦ P.code f (List.mem_append_left _ hf), fun f hf ↦ P.code f (List.mem_append_right _ hf)⟩, hc, P.start', ?_, rfl, rfl, rfl⟩
  have h := P.keepsOff'
  have L1 := @Library.contracts (exitHost [retOf mc]) p h.library
  rw [exit_cell] at L1
  exact { contracts := L1, library := @Library.flag (exitHost [retOf mc]) p h.library, profile := @Library.profile (exitHost [retOf mc]) p h.library, random := h.random }

end

/-- **The premises of `ClassifyExecuteReturns` and `ExecuteAbiFrame` in a later call**, with a pool of two threads. -/
theorem execute_later : ∃ (_ : Host) (c : ProverX64V3Clmul.Shim.ExecuteJoin.Call) (r : Nat → MachineState) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64),
    AllPlaced ∧ c.Legal ∧ Trace r ∧ AtExit c r V e ∧ r 0 = c.start ∧ (∃ ex, c.x.execution = .ok ex) ∧ TopologyAt 2 c.m.dmem ∧ ¬ PoolUninit c.m.dmem ∧ c.σ.tls 1 ≠ 0 := by
  let _ : Host := host2
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) warm warm_pool.1
  obtain ⟨r, r', h⟩ := end_of warm h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mR, 0⟩) hT T hT'
  obtain ⟨c, h3, h4, h5, h6, e1, e2, e3⟩ := call_of h (inv_step warm.inv h.between)
  exact ⟨host2, c, r', _, _, h3, h4, h.trace', h6, h5, e3 ▸ h.halts, e1 ▸ hT, fun hp ↦ warm_pool.2 ((pool_kept warm).1 (e1 ▸ hp)), e2 ▸ second_thread⟩

/-- **The same at the first use of the pool.** -/
theorem execute_firstUse : ∃ (_ : Host) (c : ProverX64V3Clmul.Shim.ExecuteJoin.Call) (r : Nat → MachineState) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64),
    AllPlaced ∧ c.Legal ∧ Trace r ∧ AtExit c r V e ∧ r 0 = c.start ∧ (∃ ex, c.x.execution = .ok ex) ∧ TopologyAt 2 c.m.dmem ∧ PoolUninit c.m.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) detected two_detected
  obtain ⟨r, r', h⟩ := end_of detected h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mT, 0⟩) hT T hT'
  obtain ⟨c, h3, h4, h5, h6, e1, -, e3⟩ := call_of h (inv_step detected.inv h.between)
  exact ⟨host2, c, r', _, _, h3, h4, h.trace', h6, h5, e3 ▸ h.halts, e1 ▸ hT, e1 ▸ (pool_kept detected).2 no_pool⟩

/-! ## C5.08 -/

section
variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {p : Thread} {kp ke : Nat} {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64}

/-- **A legal call of `PacketReturn` with its execution**, from `ProveRun`, for an input with a reference witness. -/
theorem packet_of (P : ProveRun r b x R M t p.tb p.off p.Sw (p.rt.budget + 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232) (p.rt.budget + 6128) kp ke V e) (hL : ProveLink) (hrt : b.rt = p.rt)
    (hS : 2 * p.rt.budget + 131072 ≤ 912 + b.S) (hw : p.rt.budget + 68736 ≤ p.Sw) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hW : ∃ W ex, x.execution = .ok ex ∧ LeanVM.Prover.witness? x.prog x.input ex = some W) (hK : KeepsOff p (retOf b.m0) r e)
    (hout : ∀ j, retOf b.m0 ≠ Host.addrOf j) : ∃ c : PacketCall, c.Legal ∧ c.b = b ∧ c.x = x ∧ (∃ km k1 k2 k3, EvalPlaces km k1 k2 k3) ∧ c.Runs e r := by
  obtain ⟨W, ex, he, hW⟩ := hW
  obtain ⟨Rp, hRp⟩ := replay_of_execute x ex he
  have hc := PlacedCode.runCode P.listed P.more P.execution
  obtain ⟨⟨k, h1⟩, ⟨ks, h2⟩, -⟩ := execFns_of_listPlaced P.listed P.more
  obtain ⟨kw, h3⟩ := walk_of_list P.listed
  obtain ⟨ka, hka⟩ := hc.alloc
  obtain ⟨kl, hkl⟩ := hc.layout.code
  obtain ⟨_, _, kR, _, _, _, _, _, _, _, _, hb, -⟩ := hc.build
  have hC := ProverAsm.Commit.X64.Keep.CommitCode.of_placed hc.commit
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨kt, hkt⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kv, hkv⟩ := hC.sampleVec
  obtain ⟨kh, hkh⟩ := hC.finishGrowBytes
  obtain ⟨kc, hkc⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (hc.commit.mono (List.subset_append_left _ _))).onceClosure
  have r1 := P.room
  rw [hrt] at r1
  refine ⟨{ b, x, ex, Rp, W, R, tb := p.tb, off := p.off, M, t, Sw := p.Sw, S := _, Sc := _, cd := ke, ka, kR, ko := k, kr := ks, ke := kw, kn, ks := kt, kf, kg, kc, kv, kh, kl }, {
    listed := P.listed
    more := P.more
    shim := P.entry
    body := P.execution
    alloc := hka
    blocks := hb.run
    once := h1
    run := h2
    walk := h3
    commit := ⟨hkn, hkt, hkf, hkg, hkc, hkv, hkh⟩
    layout := hkl
    link := hL
    secs := P.sections
    execLink := P.execLink
    execOnly := P.objects
    tables := P.tables
    library := P.library
    profile := P.profile
    walkStack := hrt ▸ r1.1
    workerStack := r1.2.1
    onceStack := r1.2.2
    call := P.legal
    keptOff := P.kept
    valid := P.valid
    rate := hρ
    fits := P.hints
    halts := he
    replay := hRp
    witness := hW
    mask := P.mask }, rfl, rfl, ?_, {
    trace := P.trace
    start := P.start
    outside := fun _ _ _ _ _ _ ↦ hout _
    library := by
      rw [hrt]
      have h := @prove_library (exitHost [retOf b.m0]) p hK.library b.S hS hw
      rw [exit_cell] at h
      exact h
    profile := by
      rw [hrt]
      exact @Library.profile (exitHost [retOf b.m0]) p hK.library
    random := by
      rw [hrt]
      exact hK.random }⟩
  obtain ⟨_, e1⟩ := hC.evalPar
  obtain ⟨_, e2⟩ := hC.eval
  obtain ⟨_, e3⟩ := hC.packedEq
  obtain ⟨_, e4⟩ := hC.fillEqTable
  exact ⟨_, _, _, _, e1, e2, e3, e4⟩

end

/-- **The premises of `PacketReturn` in a later call**, with a pool of two threads. -/
theorem packet_later : ∃ (_ : Host) (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState), c.Legal ∧ (∃ km ke kp kf, EvalPlaces km ke kp kf) ∧ c.Runs e r ∧ TopologyAt 2 c.b.m0.dmem ∧ ¬ PoolUninit c.b.m0.dmem ∧ c.b.σ₀.tls 1 ≠ 0 := by
  let _ : Host := host2
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) warm warm_pool.1
  obtain ⟨r, r', h⟩ := end_of warm h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mR, 0⟩) hT T hT'
  obtain ⟨b, R, M, t, kp, ke, e1, e2, e3, e4, P⟩ := run_of h (inv_step warm.inv h.between) (answers h.trace)
  obtain ⟨c, c1, c2, -, c3, c4⟩ := packet_of P h.placed.prove e3 (by rw [e4]; decide) (by decide) h.rate witness_in (e1 ▸ h.keepsOff) fun j ↦ by rw [e1, ret_at small_in]; exact off_code h1 j
  refine ⟨host2, c, _, r, c1, c3, c4, ?_⟩
  rw [c2, e1, e2]
  exact ⟨hT, fun hp ↦ warm_pool.2 ((pool_kept warm).1 hp), second_thread⟩

/-- **The same at the first use of the pool.** -/
theorem packet_firstUse : ∃ (_ : Host) (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState), c.Legal ∧ (∃ km ke kp kf, EvalPlaces km ke kp kf) ∧ c.Runs e r ∧ TopologyAt 2 c.b.m0.dmem ∧ PoolUninit c.b.m0.dmem := by
  let _ : Host := host2
  obtain ⟨ra, h1, h2⟩ := ret_free
  have hT := two_kept (x := xI) (A := aI) (ra := ra) detected two_detected
  obtain ⟨r, r', h⟩ := end_of detected h1 h2 fun T hT' ↦ few_two (st := ⟨atCall xI aI ra mT, 0⟩) hT T hT'
  obtain ⟨b, R, M, t, kp, ke, e1, e2, e3, e4, P⟩ := run_of h (inv_step detected.inv h.between) (answers h.trace)
  obtain ⟨c, c1, c2, -, c3, c4⟩ := packet_of P h.placed.prove e3 (by rw [e4]; decide) (by decide) h.rate witness_in (e1 ▸ h.keepsOff) fun j ↦ by rw [e1, ret_at small_in]; exact off_code h1 j
  refine ⟨host2, c, _, r, c1, c3, c4, ?_⟩
  rw [c2, e1]
  exact ⟨hT, (pool_kept detected).2 no_pool⟩

/-! ## C11.02 · The decoder -/

/-- **The premises of `DecodeMappedRecords` at the call of `start`** that an execution of Prove makes at its place `i`. `StartMeets`: `start`'s code, its precondition with an input in memory, and the calls for random bytes. -/
def DecodePremises [Host] (r : Nat → MachineState) (i : Nat) : Prop := ∃ (rt : ProverAsm.Runtime.Runtime) (S L Sw off : Nat) (tls : BitVec 64) (x : Input) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64),
  RuntimeContracts rt L Sw tls (tls + addrOf workerIdDtpoffLabel) off ∧ GetenvDbgProfSpec rt L ∧ Frozen.P06.SeedLinked Frozen.P06.pinnedFns ∧ ProverX64V3Clmul.DispKit.LibDf rt L tls off ∧ Frozen.P06.SeedStacks S L Sw ∧
    Frozen.P06.StartMeets rt S L tls x V e r i

theorem decode_of [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64}
    (P : ProveRun r b x R M t tb off Sw S Sc kp ke V e) : ∃ i, DecodePremises r i := by
  obtain ⟨i, h⟩ := Frozen.P06.start_at_prove P.listed P.entry P.link ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P.legal P.trace P.start P.random P.mask
  have b1 := P.library.build
  have b2 := P.library.worker
  have hf : ProverX64V3Clmul.Shim.Start.fsz = 976 := rfl
  exact ⟨i, b.rt, b.S, b.rt.budget, Sw, off, tb, x, V, e, P.library.contracts, P.profile, Frozen.P06.seedLinked_of P.listed P.more P.tables, P.library.df, ⟨by omega, by omega⟩, h⟩

/-- **C11.02 in a later call**: the execution starts at Prove's entry with a pool of two threads, and its place `i` is the call of `start`. -/
theorem start_later : ∃ (_ : Host) (r : Nat → MachineState) (i : Nat), DecodePremises r i ∧ (r 0).pc = Kraken.label! proveLabel ∧ TopologyAt 2 (r 0).data.dmem ∧ ¬ PoolUninit (r 0).data.dmem := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, -, -, h1, h2, -⟩ := proveRun_later
  obtain ⟨i, h⟩ := decode_of P
  refine ⟨H, r, i, h, ?_, ?_⟩
  · rw [P.start]
    exact (P.entry.label (j := 0) (l := ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel) rfl).symm
  · rw [P.start]
    exact ⟨h1, h2⟩

/-- **The same at the first use of the pool.** -/
theorem start_firstUse : ∃ (_ : Host) (r : Nat → MachineState) (i : Nat), DecodePremises r i ∧ (r 0).pc = Kraken.label! proveLabel ∧ TopologyAt 2 (r 0).data.dmem ∧ PoolUninit (r 0).data.dmem := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, -, -, h1, h2⟩ := proveRun_firstUse
  obtain ⟨i, h⟩ := decode_of P
  refine ⟨H, r, i, h, ?_, ?_⟩
  · rw [P.start]
    exact (P.entry.label (j := 0) (l := ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel) rfl).symm
  · rw [P.start]
    exact ⟨h1, h2⟩

end ProverEnd.EntryTwo

#guard_axioms ProverEnd.EntryTwo.later_call
#guard_axioms ProverEnd.EntryTwo.firstUse_call
#guard_axioms ProverEnd.EntryTwo.first_call
#guard_axioms ProverEnd.EntryTwo.proveRun_later
#guard_axioms ProverEnd.EntryTwo.proveRun_firstUse
#guard_axioms ProverEnd.EntryTwo.execute_later
#guard_axioms ProverEnd.EntryTwo.execute_firstUse
#guard_axioms ProverEnd.EntryTwo.packet_later
#guard_axioms ProverEnd.EntryTwo.packet_firstUse
#guard_axioms ProverEnd.EntryTwo.start_later
#guard_axioms ProverEnd.EntryTwo.start_firstUse
