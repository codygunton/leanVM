module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.LoneDisp

/-!
# Claims that allocate, on the caller's thread

`ClaimRunAlloc.lone`: the walk that `ClaimRunAlloc.dispatch` gives to the pool also makes one run of the program when
a function calls the
job's trampoline itself, with all tasks as one claim (`LocalJob.lone`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **The job's bytes for a claim on the caller's thread** that enters the trampoline at `e`. -/
theorem LoneRoom.bytes [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {e : MachineData} {stop : MachineState → Prop} (h : LoneRoom rt S tbs
    off cell σ lines e) {J : BitVec 64 → Prop}
    {R W : Claim → BitVec 64 → Prop}
    (hJ : ∀ q, J q → (¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat) ∧ ¬ InRange cell 8 q ∧
        OffRt σ 1 tbs off lines q ∧ (e.dmem.get? q).isSome)
    (hR : ∀ c q, ClaimOf 1 job.tasks c → R c q → J q ∨ CallGot q)
    (hW : ∀ c q, ClaimOf 1 job.tasks c → W c q → J q ∧ ¬ LoneStk S e q ∧
      ¬ (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q)) :
    ClaimBytes (loneDisp rt S tbs off job cell σ lines e stop) J R W := by
  have got : ∀ {q}, (∃ l ∈ runtimeSyms, l ≠ "__tls_get_addr" ∧ InRange (gotAddr l) 8 q) → _ := fun {q} ⟨_, hl, hne,
      hq⟩ ↦
    h.got_free (job := job) (stop := stop) (q := q) hl hne hq
  have apart : ∀ q, J q → GotApart q 1 := fun q hq ↦ (hJ q hq).2.2.1.2.1
  have use : ∀ q, J q → ¬ (loneDisp rt S tbs off job cell σ lines e stop).Local q ∧ (e.dmem.get? q).isSome ∧
      ¬ RtMem σ 1 lines e.dmem q ∧
      ¬ (loneDisp rt S tbs off job cell σ lines e stop).Barred q ∧ ∀ w < 1, ¬ InRange (scratchCell (tbs w) off)
          scratchCellBytes q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hJ q hq
    obtain ⟨a1, a2⟩ := h.free (job := job) (stop := stop) h1 h2 fun hx ↦ LoneRoom.slot_got hx (apart q hq)
    obtain ⟨b1, b2⟩ := LoneRoom.off_mem h3 h4
    exact ⟨a1, h4, b1, a2, b2⟩
  refine ⟨fun c q hc hq ↦ ⟨rfl, ?_⟩, fun c q hc hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ got hq⟩
  · rcases hq.elim (hR c q hc) fun hq ↦ .inl (hW c q hc hq).1 with hq | ⟨l, hl, hq⟩
    · exact use q hq
    · refine got ⟨l, ?_, ?_, hq⟩ <;> simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hl <;> rcases hl with rfl | rfl | rfl | rfl
      all_goals decide
  · obtain ⟨h1, h2, h3⟩ := hW c q hc hq
    exact h.unfixed h2 h3 (apart q h1)
  · exact ⟨rfl, use q hq⟩

/-- **The claim of all tasks on the caller's thread**, from the trampoline's entry at `e` to its return or a stop: the
claim's bytes hold its
effect, it keeps no block, and the runtime made a step for the caller's `T` workers. -/
theorem ClaimRunAlloc.lone [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {e : MachineData} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 →
        Prop}
    {stop : MachineState → Prop} {Inv : DataMem → Prop} {eff : Claim → DataMem → DataMem} {N : Claim → Nat}
    (hrun : ClaimRunAlloc rt S 1 tbs False job cell Inv J eff W R N stop) (L : LoneLib rt (tbs 0))
    (h : LoneRoom rt S tbs off cell σ lines e)
    (hB : ClaimBytes (loneDisp rt S tbs off job cell σ lines e stop) J R W) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf 1 job.tasks c → ClaimOf 1 job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hInv : ∀ c d, ClaimOf 1 job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = e.dmem.get? q) → (∀ q, J q →
        (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped e.dmem) (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨0, job.tasks, 0⟩ e) {T : Nat}
        (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q → ¬ W ⟨0, job.tasks, 0⟩ q ∧
        ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e stop) T W
      (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c e.dmem).get? q) ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  LocalJob.lone (c := ⟨0, job.tasks, 0⟩) (m0 := e)
    (ClaimRunAlloc.localJob (D := loneDisp rt S tbs off job cell σ lines e stop) (U := True) h.entryOk hB hrun hc hap
    hInv hhu
      False.elim) rfl L h.entryOk
    (fun _ hs ↦ hs) ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩ hpre rfl (fun hx ↦ hx.elim) rfl h0 ht hoff

#guard_axioms ClaimRunAlloc.lone

end

end ProverAsm.Runtime
