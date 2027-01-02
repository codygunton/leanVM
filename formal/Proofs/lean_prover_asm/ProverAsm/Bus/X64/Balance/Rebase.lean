module

public import ProverAsm.Whir.Open.Free
import ProverAsm.Commit.X64.Ood.Inv
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# What a cut keeps, after the body writes its caller's result

`CallKept` says what changed since the entry `m0`: nothing of the caller's but the `ProverState` and the blocks that the call takes. A body that writes its result leaves it. But nobody reads the result's old bytes, so
the run is as good from another entry: `m0` with the bytes that the body writes already in the result. `CallKept.onto` goes over to that entry, `Home.onto` and `Args.onto` give its premises, and `run_onto` and
`dispatchMem_onto` lead back at the return.

`Idle`: a byte of the caller's that the call may write and that no part of the runtime, the pool or the threads uses.
-/

namespace ProverAsm.Bus.X64.Balance.Rebase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- **A byte that only the caller and the body use**: data memory, none of the runtime's, the pool's, its threads', the `ProverState`'s or the taken blocks', off the stack, `IN_TASK` and the GOT slots. -/
structure Idle [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop where
  map : (m0.dmem.get? q).isSome
  still : Still σ T pool wp cell sc blocks ps m0 q
  stack : ¬ scratchRet m0 S q
  task : q ≠ tb + addrOf inTaskDtpoffLabel
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i
  thread : 2 ≤ T → ¬ ThreadRo q

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {d : DataMem} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' n : Nat} {q : BitVec 64} {W V : BitVec 64 → Prop}

omit [Kraken.Labels] in
theorem isNone_back (hk : Kept m0.dmem d) (h : (d.get? q).isNone) : (m0.dmem.get? q).isNone := by
  cases hx : m0.dmem.get? q with
  | none => rfl
  | some v => exact absurd h (not_none_of_some (hk q (by rw [hx]; rfl)))

/-- **Another entry** runs to the same runtime and pool. -/
theorem run_onto (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hW : ∀ q, W q → Idle S σ T pool wp tb cell sc blocks ps m0 q) (hs : SameOutside m0.dmem d W) (hk : Kept m0.dmem d) :
    DispatchRt rt σ σ pool wp cell T sc [] sc.lines m0 { m0 with dmem := d } := by
  have hrt : rt.Inv σ d ∧ LiveApart σ d ∧ GotSlots σ d := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ hk hs (fun q hq ho ↦ (hW q hq).still.1 (.inl ho)) fun l hl i hi hq ↦ (hW _ hq).got l hl i hi rfl
  exact DispatchRt.of_agree hrt H.ready ⟨rfl, rfl⟩ (fun q _ hq ↦ hk q hq) (fun q hq _ ↦ hs q fun hx ↦ (hW q hx).still.2.1 (hq.elim .inl fun h ↦ .inr (.inr h))) rfl (fun q hq ↦ .inl hq)
    fun q ⟨i, _, hi, hin⟩ ↦ hs q fun hx ↦ (hW q hx).still.2.1 (.inr (.inl (.inl ⟨i, hi, .inr hin⟩)))

theorem poolByte_onto (hD : DispatchRt rt σ σ pool wp cell T sc [] sc.lines m0 { m0 with dmem := d }) (h : PoolByte σ T pool wp cell sc { m0 with dmem := d } q) : PoolByte σ T pool wp cell sc m0 q := by
  have key := fun h ↦ ProverAsm.Commit.X64.Ood.shared_back hD (q := q) h
  rcases h with h | h | h
  · exact (key (.inl h)).imp_right .inl
  · exact (key (.inr h)).imp_right .inl
  · exact .inr (.inr h)

theorem still_onto (hD : DispatchRt rt σ σ pool wp cell T sc [] sc.lines m0 { m0 with dmem := d }) (hk : Kept m0.dmem d) (h : Still σ T pool wp cell sc blocks ps m0 q) :
    Still σ T pool wp cell sc blocks ps { m0 with dmem := d } q :=
  ⟨fun hx ↦ h.1 (hx.imp_right (Or.imp_left (isNone_back hk))), fun hx ↦ h.2.1 (poolByte_onto hD hx), h.2.2⟩

theorem Idle.onto (hD : DispatchRt rt σ σ pool wp cell T sc [] sc.lines m0 { m0 with dmem := d }) (hk : Kept m0.dmem d) (h : Idle S σ T pool wp tb cell sc blocks ps m0 q) :
    Idle S σ T pool wp tb cell sc blocks ps { m0 with dmem := d } q := ⟨hk q h.map, still_onto hD hk h.still, h.stack, h.task, h.got, h.thread⟩

/-- What a dispatch may write from the other entry. -/
theorem dispatchMem_onto (hD : DispatchRt rt σ σ pool wp cell T sc [] sc.lines m0 { m0 with dmem := d }) (hk : Kept m0.dmem d) (h : DispatchMem S σ pool wp T sc { m0 with dmem := d } q) :
    DispatchMem S σ pool wp T sc m0 q := by
  rcases h with h | h | h | (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (isNone_back hk h)))
  · exact (hD.2.2.2.1 q h).elim (fun h ↦ .inr (.inr (.inr (.inl (.inl h))))) fun ⟨i, h0, hi, hin⟩ ↦ .inr (.inr (.inr (.inl (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩))))
  · exact .inr (.inr (.inr (.inl (.inr h))))
  · exact .inr (.inr (.inr (.inr (h.imp_right (Or.imp_right (isNone_back hk))))))

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hW : ∀ q, W q → Idle S σ T pool wp tb cell sc blocks ps m0 q) (hs : SameOutside m0.dmem d W) (hk : Kept m0.dmem d)
include H hW hs hk

theorem Home.onto : Home rt S σ T pool wp tb cell sc blocks ps { m0 with dmem := d } := by
  have hD := run_onto H hW hs hk
  have key := fun q h ↦ ProverAsm.Commit.X64.Ood.shared_back hD (q := q) h
  exact {
    rt := ⟨⟨H.rt.1.1, H.rt.1.2.1, fun i hi ↦ hk _ (H.rt.1.2.2 i hi)⟩, hD.1.1, hD.1.2.1, H.rt.2.2.2.1, hD.1.2.2, H.rt.2.2.2.2.2⟩
    align := H.align
    ready := hD.2.2.1
    live := H.live
    psMap := fun i hi ↦ hk _ (H.psMap i hi)
    regs := H.regs
    apart := H.apart
    scr := H.scr
    scrStack := H.scrStack
    shared := fun q hq ↦ H.shared q (key q hq)
    got := fun q hq ↦ H.got q (key q hq)
    wraps := H.wraps
    threadRo := H.threadRo
    start := ProverAsm.Runtime.StartReady.of_agree H.start (fun _ q _ h ↦ hk q h) fun hT q hq ↦ hs q fun hx ↦ (hW q hx).thread hT hq
    task0 := H.task0.of_agree fun i hi ↦ hs _ fun hx ↦ (hW _ hx).task (by
      obtain rfl : i = 0 := by omega
      exact BitVec.add_zero _)
    taskMap := hk _ H.taskMap
    taskOwn := H.taskOwn
    taskOff := H.taskOff
    taskPool := ⟨fun hx ↦ (hD.2.2.2.1 _ hx).elim H.taskPool.1 fun ⟨i, h0, hi, hin⟩ ↦ H.taskPool.2 (by omega) (.inl (.inl ⟨i, h0, hi, .inl hin⟩)), H.taskPool.2⟩ }

theorem Args.onto (hA : Args σ T pool wp tb cell sc blocks ps m0 n) : Args σ T pool wp tb cell sc blocks ps { m0 with dmem := d } n :=
  ⟨hA.wrap, fun i hi ↦ hk _ (hA.map i hi), fun i hi ↦ still_onto (run_onto H hW hs hk) hk (hA.still i hi), hA.task⟩

/-- The way back. -/
theorem run_from : DispatchRt rt σ σ pool wp cell T sc [] sc.lines { m0 with dmem := d } m0 :=
  run_onto (d := m0.dmem) (Home.onto H hW hs hk) (fun q hq ↦ (hW q hq).onto (run_onto H hW hs hk) hk) (fun q hq ↦ (hs q hq).symm) fun q hq ↦ by
    by_cases hx : W q
    · exact (hW q hx).map
    · rw [← hs q hx]
      exact hq

/-- **The body writes its caller's result** `W`, and bytes `V` of its own: from the entry with the result's bytes in place, it wrote only its own. -/
theorem CallKept.onto (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') (hdf : m'.df = m.df) (hk' : Kept m.dmem m'.dmem)
    (hs' : SameOutside m.dmem m'.dmem fun q ↦ W q ∨ V q) (hV : ∀ q, V q → Mine S ps own m0 q) (hr : ∀ q, W q → m'.dmem.get? q = d.get? q) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps { m0 with dmem := d } σ' lines' own m' := by
  have h1 := H.rsp
  have H1 := Home.onto H hW hs hk
  have hB := run_from H hW hs hk
  have hkB : Kept d m0.dmem := fun q hq ↦ by
    by_cases hx : W q
    · exact (hW q hx).map
    · rw [← hs q hx]
      exact hq
  obtain ⟨freed, hfr, hD, hK⟩ := h.run
  have hM := fun q hq ↦ h.mine H hS (hV q hq)
  have hWrt := fun q hq ↦ h.still_rt (hW q hq).still
  have hWp : ∀ q, W q → ¬ (PoolReads pool wp T cell sc.tbs sc.off m.dmem q ∨ IdMem T sc.tbs q) := fun q hq hx ↦ (hW q hq).still.2.1 (h.pool_back (hx.imp_right .inl))
  obtain ⟨hsv, hret⟩ := h.kept_words H hS (m' := m') fun q hq ↦ hs' q fun hx ↦ hx.elim (fun hx ↦ (hW q hx).stack (H.stkR.mpr (by omega))) fun hx ↦ (hM q hx).2.2.2.1 hq
  have hra : retOf { m0 with dmem := d } = retOf m0 := by
    unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d (rspOf m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ hs _ fun hx ↦ (hW _ hx).stack (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))]
  have h2 : DispatchRt rt σ σ' pool wp cell T sc freed lines' m0 m' := hD.keep hk' hs'
    (fun q hx ↦ hx.elim (fun hx ↦ ⟨fun ho ↦ hWrt q hx (.inl ho), fun hp ↦ hWp q hx (.inl hp)⟩) fun hx ↦ ⟨fun ho ↦ (hM q hx).2.1 (.inl ho), fun hp ↦ (hM q hx).1 (h.pool_back (.inl hp))⟩)
    (fun l hl i hi hx ↦ hx.elim (fun hx ↦ (hW _ hx).got l hl i hi rfl) fun hx ↦ (hM _ hx).2.2.1 l hl i hi rfl)
    fun q hq hx ↦ hx.elim (fun hx ↦ hWp q hx (.inr hq)) fun hx ↦ (hM q hx).1 (h.pool_back (.inr (.inl hq)))
  refine ⟨hsp, hdf.trans h.df, hsv, hret.trans hra.symm, ⟨freed, hfr, ?_, fun q hq hm ↦ hk' q (hK q (fun hx ↦ hq (hx.imp_left ?_)) (hkB q hm))⟩, h.inTask.of_agree fun i hi ↦ hs' _ fun hx ↦ ?_, fun q hq ↦ ?_, h.old, h.offLines,
    ⟨h.own.live, h.own.apart, h.own.stack⟩⟩
  · exact hB.trans h2 (fun q _ hm ↦ hkB q hm) ⟨H1.rt.2.1, H1.rt.2.2.1, H1.rt.2.2.2.2.1⟩ H1.ready fun _ hx ↦ absurd hx List.not_mem_nil
  · exact Or.imp_right (Or.imp_left (isNone_back (m0 := { m0 with dmem := d }) hkB))
  · obtain rfl : i = 0 := by omega
    have e : tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = tb + addrOf inTaskDtpoffLabel := BitVec.add_zero _
    exact hx.elim (fun hx ↦ (hW _ hx).task e) fun hx ↦ (hM _ hx).2.2.2.2 e
  · by_cases hx : W q
    · exact hr q hx
    have hR : RtMem σ T sc.lines m0.dmem q → DispatchMem S σ pool wp T sc { m0 with dmem := d } q := fun hx ↦ rtMem_disp (hx.imp_right (Or.imp_left (isNone_back (m0 := { m0 with dmem := d }) hkB)))
    have hv : ¬ V q := fun hv ↦ by
      rcases hV q hv with ⟨hx, -⟩ | hx | ⟨b, hb, hx⟩
      · exact hq (.inl (.inl hx))
      · exact hq (.inr (.inr ⟨_, List.mem_cons_self, hx⟩))
      · exact (h.own_src hb hx).elim (fun hx ↦ hq (.inl (hR hx))) fun ⟨r, hr, hin⟩ ↦ hq (.inr (.inr ⟨r, List.mem_cons_of_mem _ hr, hin⟩))
    exact ((hs' q fun hy ↦ hy.elim hx hv).trans (h.mem q fun hy ↦ hq (hy.imp_left (dispatchMem_onto (m0 := { m0 with dmem := d }) (d := m0.dmem) hB hkB)))).trans (hs q hx).symm

end

#guard_axioms CallKept.onto

end

end ProverAsm.Bus.X64.Balance.Rebase
