module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.HeapBaseMiss
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# `heap_base::<Mem>` meets `HeapFullSpec` (x86-64)

`heap_full_spec`: from `GPow::log_miss`'s contract, `heap_base::<Mem>` meets `HeapFullSpec`. A cell
below `used` (`entry_step`) has its word read from its page: outside `K` the run returns `NotInK`;
in `K` it goes on to 38. A cell past `used` (`un_step`) reads `Cell::UNWRITTEN`'s zero word and
goes on to 38. From 38 (`after_k`) the index's probe (`lookup_step`) finds the key, its exponent
below `MAX_CELLS` the `Ok`, else `NotAGPower`, with the `GPow` unchanged (`HeapCore.ret_run`); a
miss calls `GPow::log_miss` (`miss_step`). Each end is the model's `heapBase` (`heapModelFacts`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes scratchRet_iff scratch_iff)
open ProverAsm.Model.Execute (Mem Fault heapBase inK)

/-! ## The model -/

public section

theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

theorem kOf_lane (a : LeanVM.Parameters.K) : kOf a.lane.toBitVec = a := by
  cases a; rfl

theorem inK_zero : inK (0 : LeanVM.Parameters.E) = .ok (kOf 0#64) := rfl

end

/-! ## The return with the `GPow` unchanged -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

/-- The pushes are on the budget's window. -/
theorem HeapCore.push_win (H : HeapCore rt S σ0 h t tb m0) {p : BitVec 64}
    (hp : InRange (stackBelow m0 hbFrame + 8#64) 40 p) : scratchRet m0 (budget S) p ∧
      scratch m0 (budget S) p := by
  have hT := H.T
  have htop := H.top
  have hT48 := H.T48
  have hsb := stackBelow_toNat (F := hbFrame) hT48
  have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
    rw [KeccakGkr.toNat_add_of_lt (i := 8) (by rw [hsb]; unfold hbFrame; omega), hsb]
    unfold hbFrame; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb8]; omega), hsb8] at hp
  refine ⟨?_, ?_⟩
  · rw [H.win]; simp only [budget, logMissFrame, hbFrame] at hp hT hT48 ⊢; omega
  · rw [scratch_iff hT]; simp only [budget, logMissFrame, hbFrame] at hp hT hT48 ⊢; omega

/-- **The return's frame**: the pushes and the result written, neither the runtime's. -/
theorem HeapCore.ret_frame (H : HeapCore rt S σ0 h t tb m0) {st : MachineState} (R : Ret m0 st) :
    Frame rt σ0 σ0 (fun p ↦ InRange (stackBelow m0 hbFrame + 8#64) 40 p ∨ InRange (reg m0 .rdi) 48 p)
      (fun _ ↦ False) m0 st.data := by
  obtain ⟨-, hinv, hla, hsc, hgs, hgo⟩ := H.rt
  refine ⟨fun p _ hp ↦ R.kept p hp, rt.inv_frame σ0 _ _ hinv fun p hp ↦ R.same p fun hw ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla R.kept, fun p hp ↦ R.same p fun hw ↦ hp (.inr (.inl hw)),
    fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs R.same fun l hl i hi hw ↦ ?_, rfl, rfl⟩
  · rcases hw with hw | hw
    · exact hsc p (H.push_win hw).1 hp
    · exact H.outOwn p ⟨_, List.mem_singleton_self _, hw⟩ hp
  · rcases hw with hw | hw
    · exact hgo l hl i hi (H.push_win hw).1
    · exact H.outGot l hl i hi hw

/-- **A return with the `GPow` unchanged**: the run's effect, the runtime, the `GPow` and the
table as at the entry. -/
theorem HeapCore.ret_run (H : HeapCore rt S σ0 h t tb m0) {st : MachineState} (R : Ret m0 st) :
    HeapRun rt S σ0 h t t tb m0 st.data := by
  have F := H.ret_frame R
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 (budget S) p :=
    ProverX64V3Clmul.Hints.FindProof.tableMem_off_stack H.rt.1 H.table H.tableStack H.tableBlocks
  refine ⟨σ0, h, tb, ⟨R.df, ?_, H.heap.2.2.2.1, ?_, ?_, .inl rfl, ?_,
    ⟨fun r hr ↦ H.constsOff r (List.mem_cons_of_mem _ hr),
      ⟨fun r hr ↦ H.heap.2.2.1.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
        (List.pairwise_cons.1 (List.pairwise_cons.1 H.heap.2.2.1.2).2).2⟩,
      HoleKept.of_sameOutside R.same fun p hp ↦ hp.elim
        (fun hw ↦ rt_stack_mapped H.rt (H.push_win hw).1) fun hw ↦ (H.out_off hw).2.1⟩⟩, ?_,
    fun _ ↦ rfl,
    H.offTable, fun p hp ↦ .inl hp⟩
  · refine ⟨⟨R.saved, fun p _ hm ↦ R.kept p hm⟩, F.2.1, F.2.2.1, fun p hp ↦ R.same p fun hw ↦ hp ?_,
      fun p hp ↦ .inl hp, F.2.2.2.2.2⟩
    rcases hw with hw | hw
    · exact .inr (.inl (H.push_win hw).2)
    · exact .inr (.inr (.inl (.inr (.inr (.inl hw)))))
  · refine GPowAt.of_agree H.gpow fun p hp ↦ R.same p fun hin ↦ ?_
    rcases hin with hin | hin
    · exact H.obj_off p hp (H.push_win hin).1
    · obtain ⟨-, -, hg, hbl, -⟩ := H.out_off hin
      rcases hp with hp | hp
      · exact hg hp
      · exact hbl hp
  · intro b
    rw [tableNew_self, List.append_nil]
    constructor
    · intro hb
      by_cases hm : b ∈ h.blocks t
      · exact .inr hm
      · exact .inl ⟨hb, hm⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (H.heap.1 b hb).1
  · intro b hb
    rw [tableNew_self] at hb
    exact absurd hb List.not_mem_nil
  · refine DlogTableAt.of_agree H.table fun p hp ↦ R.same p fun hin ↦ ?_
    rcases hin with hin | hin
    · exact hTo p hp (H.push_win hin).1
    · exact (H.out_off hin).2.2.2.2 hp

/-- **From 38**: the return with `GPow::log`'s result for the word `x`, or a stop. -/
theorem after_k (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0) (hlm : LogMissSpec rt S)
    {d : DataMem} (P : Pushed m0 d) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 38))
    (B : Base m0 x d st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      HeapRun rt S σ0 h t (t.log (kOf x)).2 tb m0 st'.data ∧
      ResOut st'.data.dmem (reg m0 .rdi) x (reg m0 .rcx) (reg m0 .r8) (t.log (kOf x)).1) ∨
      AllocAbort st') st := by
  refine Eventually.bind (lookup_step hp H P hpc B) fun st' hst ↦ ?_
  rcases hst with ⟨kk, F | G⟩ | M
  · rw [log_of_found F.find F.lt]
    exact .done _ (.inl ⟨F.pc, F.rsp, H.ret_run F.toRet, ResOut_some.2 ⟨F.w0, F.w4⟩⟩)
  · rw [log_of_big G.find G.ge]
    exact .done _ (.inl ⟨G.pc, G.rsp, H.ret_run G.toRet, ResOut_none.2 G.out⟩)
  · rw [log_of_miss M.none]
    exact miss_step hp H hlm P M

end

/-! ## The contract -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- The post from 38, as `HeapFullPost` when the model's word is `x` in `K`. -/
theorem post_of_k {σ : RtState} {mm : Mem GPow} {h : GPowHdr} {tb : Option GPowHdr}
    {m m' : MachineData} {x : BitVec 64} (hk : inK (mm.word (cellOf m)) = .ok (kOf x))
    (hrun : HeapRun rt S σ h mm.g (mm.g.log (kOf x)).2 tb m m')
    (hres : ResOut m'.dmem (reg m .rdi) x (reg m .rcx) (reg m .r8) (mm.g.log (kOf x)).1) :
    HeapFullPost rt S σ mm h tb m m' := by
  obtain ⟨hg, hb⟩ := (heapModelFacts mm (cellOf m)).1 _ hk
  refine ⟨by rw [hg]; exact hrun, ?_⟩
  rw [hb]
  revert hres
  generalize mm.g.log (kOf x) = r
  rcases r with ⟨_ | kk, g'⟩
  · exact fun hres ↦ ResOut_none.1 hres
  · exact fun hres ↦ ResOut_some.1 hres

omit [Host] in
/-- **The precondition from the walk's representation**: the `Mem` as `SegRun.MemAt` keeps it (the
walk's `Held.mem.mem`), `Cell::UNWRITTEN` as `KeccakConsts` (`Held.wconsts`). -/
theorem HeapFullPre.of_mem [Kraken.Labels] {σ : RtState} {pt : VecHdr} {pg : Nat → BitVec 64}
    {ctrl : BitVec 64} {lt : ProverAsm.Model.Segments.RawTable (List Nat)} {mm : Mem GPow}
    {h : GPowHdr} {tb : Option GPowHdr} {m : MachineData} (Hc : HeapCore rt S σ h mm.g tb m)
    (hm : SegRun.MemAt m.dmem (reg m .rsi) pt pg ctrl lt mm) (hk : WalkMem.KeccakConsts m.dmem)
    (hcov : cellOf m < mm.used →
      Away m S (pt.ptr + BitVec.ofNat 64 (8 * (cellOf m / SegRun.pageCells))) 8 ∧
        Away m S (SegRun.cellAddr pg (cellOf m)) 24 ∧ SegRun.cellAddr pg (cellOf m) ≠ 0) :
    HeapFullPre rt S σ pt pg mm h tb m :=
  { Hc with pages := hm.pages, used := hm.used, usedLe := hm.usedLe, zero := hk.2.2.1, covered := hcov }

/-- **`heap_base::<Mem>` meets `HeapFullSpec`**, given `GPow::log_miss`'s contract. -/
theorem heap_full_spec (hp : Placed code k) (hlm : LogMissSpec rt S) : HeapFullSpec rt S := by
  intro σ pt pg mm h tb m H
  have hF := heapModelFacts
  rw [hp.label entry_at, heap_entry_zero]
  have Hc := H.toHeapCore
  have hcont : ∀ x : BitVec 64, inK (mm.word (cellOf m)) = .ok (kOf x) → ∀ {d st},
      Pushed m d → st.pc = Host.addrOf (k + 38) → Base m x d st →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        HeapFullPost rt S σ mm h tb m st'.data) ∨ AllocAbort st') st :=
    fun x hk _ _ P hpc B ↦ (after_k hp Hc hlm P hpc B).mono fun _ hs ↦
      hs.imp_left fun ⟨h1, h2, hrun, hres⟩ ↦ ⟨h1, h2, post_of_k hk hrun hres⟩
  by_cases hc : cellOf m < mm.used
  · -- The cell covered: its word from its page.
    have hcp : cellOf m < SegRun.pageCells * mm.pages := lt_of_lt_of_le hc H.usedLe
    have hpg : cellOf m / SegRun.pageCells < mm.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hcp
    have C := H.pages.cell _ hcp
    obtain ⟨hea, hca, hcne⟩ := H.covered hc
    set w := (mm.cells (cellOf m)).word with hw
    have HE : HeapEnt rt S σ pt.ptr (pg (cellOf m / SegRun.pageCells)) w.c0.lane.toBitVec
        w.c1.lane.toBitVec w.c2.lane.toBitVec h mm.g tb m :=
      { Hc with
        used := by rw [H.used.2]; exact hc
        pages := H.pages.hdr.2
        inTable := by rw [H.pages.len.2]; exact hpg
        entry := H.pages.ptr _ hpg
        entryAway := hea
        cell := C.c0
        upper := ⟨C.c1, C.c2⟩
        cellAway := hca
        cellNe := hcne }
    refine Eventually.bind (entry_step hp HE) fun st hst ↦ ?_
    rcases hst with ⟨hpc, hy1, hy2, d, P, B⟩ | ⟨R, hy, hout⟩
    · have h1 : w.c1 = 0 := by rw [← kOf_lane w.c1, hy1]; rfl
      have h2 : w.c2 = 0 := by rw [← kOf_lane w.c2, hy2]; rfl
      have hk : inK (mm.word (cellOf m)) = .ok (kOf w.c0.lane.toBitVec) := by
        rw [word_of_lt hc, kOf_lane, ← hw]
        unfold inK
        split_ifs with hh
        · rfl
        · exact absurd ⟨h1, h2⟩ hh
      exact hcont _ hk P hpc B
    · -- Outside `K`: `NotInK`.
      have hk : inK (mm.word (cellOf m)) = .error (.notInK w) := by
        rw [word_of_lt hc, ← hw]
        unfold inK
        split_ifs with hh
        · exact absurd ⟨by rw [hh.1]; rfl, by rw [hh.2]; rfl⟩ hy
        · rfl
      refine .done _ (.inl ⟨R.pc, R.rsp, ?_, ?_⟩)
      · rw [((hF mm (cellOf m)).2 _ hk).1]
        exact Hc.ret_run R
      · rw [((hF mm (cellOf m)).2 _ hk).2]
        exact hout
  · -- Past `used`: `Cell::UNWRITTEN`'s zero word.
    have hused : wordOf m.dmem (reg m .rsi + 736#64) 8 ≤ cellOf m := by rw [H.used.2]; omega
    refine Eventually.bind (un_step hp Hc hused H.zero) fun st ⟨hpc, d, P, B⟩ ↦ ?_
    exact hcont 0#64 (by rw [word_of_ge hc]; exact inK_zero) P hpc B

#guard_axioms heap_full_spec

end

end ProverX64V3Clmul.Execute.HeapBase
