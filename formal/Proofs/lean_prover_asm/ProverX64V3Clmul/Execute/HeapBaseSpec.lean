module

public import ProverX64V3Clmul.Execute.HeapBaseMiss
public import ProverAsm.Heavy

/-!
# `heap_base::<Mem>` meets `HeapFullSpec` (x86-64)

`heap_full_spec`: from `GPow::log_miss`'s contract, `heap_base::<Mem>` meets `HeapFullSpec`. A cell
below `used` (`entry_step`) has its word read from its page: outside `K` the run returns `NotInK`;
in `K` it goes on to 38. A cell past `used` (`un_step`) reads `Cell::UNWRITTEN`'s zero word and
goes on to 38. From 38 (`after_k`) the index's probe (`lookup_step`) finds the key, its exponent
below `MAX_CELLS` the `Ok`, else `NotAGPower`, with the `GPow` unchanged (`HeapCore.ret_run`); a
miss calls `GPow::log_miss` (`miss_step`). Each end is the model's `heapBase` (`heapBase_of_inK`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes scratchRet_iff scratch_iff)
open ProverAsm.Model.Execute (Mem Fault heapBase inK)

/-! ## The model -/

public section

theorem log_of_found {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hlt : kk < 2 ^ 28) : t.log y = (some kk, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = true from decide_eq_true hlt]
  rfl

theorem log_of_big {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hge : ¬ kk < 2 ^ 28) : t.log y = (none, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = false from decide_eq_false hge]
  rfl

theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

theorem kOf_lane (a : LeanVM.Parameters.K) : kOf a.lane.toBitVec = a := by
  cases a; rfl

/-- `heap_base` on a word in `K`: `GPow::log`'s exponent, or `NotAGPower`. -/
theorem heapBase_of_inK {mm : Mem GPow} {c : Nat} {y : LeanVM.Parameters.K}
    (hk : inK (mm.word c) = .ok y) :
    heapBase mm c = match (mm.g.log y).1 with
      | some k => .ok (k, { mm with g := (mm.g.log y).2 })
      | none => .error (.notAGPower y) := by
  unfold heapBase
  rw [hk]
  show Mem.gLogOr mm y ProverAsm.Model.Execute.maxCells (.notAGPower y) = _
  unfold Mem.gLogOr Mem.gLogBelow
  have e : ProverAsm.Model.Execute.GPowTable.logBelow mm.g y ProverAsm.Model.Execute.maxCells =
      mm.g.log y := rfl
  rw [e]
  generalize mm.g.log y = r
  rcases r with ⟨_ | k, g'⟩ <;> rfl

theorem heapG_of_inK {mm : Mem GPow} {c : Nat} {y : LeanVM.Parameters.K}
    (hk : inK (mm.word c) = .ok y) : heapG mm c = (mm.g.log y).2 := by
  unfold heapG; rw [hk]

/-- **`heap_base`'s `Ok` keeps the `Mem` but its `GPow`**, which is `heapG`'s. -/
theorem heapBase_ok {mm mm' : Mem GPow} {c k : Nat} (h : heapBase mm c = .ok (k, mm')) :
    mm' = { mm with g := heapG mm c } := by
  rcases hk : inK (mm.word c) with f | y
  · unfold heapBase at h
    rw [hk] at h
    cases h
  · rw [heapBase_of_inK hk] at h
    rw [heapG_of_inK hk]
    rcases hl : (mm.g.log y).1 with _ | k'
    · rw [hl] at h; cases h
    · rw [hl] at h; cases h; rfl

theorem word_of_lt {mm : Mem GPow} {c : Nat} (hc : c < mm.used) : mm.word c = (mm.cells c).word := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

theorem word_of_ge {mm : Mem GPow} {c : Nat} (hc : ¬ c < mm.used) : mm.word c = 0 := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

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
  refine ⟨R.kept, rt.inv_frame σ0 _ _ hinv fun p hp ↦ R.same p fun hw ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla R.kept, fun p hp ↦ R.same p fun hw ↦ hp (.inr (.inl hw)),
    fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs R.same fun l hl i hi hw ↦ ?_⟩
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
      fun r hr ↦ H.heap.2.2.1.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
      (List.pairwise_cons.1 (List.pairwise_cons.1 H.heap.2.2.1.2).2).2⟩⟩, ?_, fun _ ↦ rfl,
    fun p hp ↦ .inl hp⟩
  · refine ProverX64V3Clmul.Hints.IndexNewProof.rtPost_of_frame R.saved
      (F.mono (fun _ h ↦ h) fun _ h ↦ h.elim) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact .inl (H.push_win hp).2
    · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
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
  · refine DlogTableAt.of_agree H.table R.kept fun p hp ↦ R.same p fun hin ↦ ?_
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
      AtStop st') st := by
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
  refine ⟨by rw [heapG_of_inK hk]; exact hrun, ?_⟩
  rw [heapBase_of_inK hk]
  revert hres
  cases (mm.g.log (kOf x)).1 with
  | some kk => exact fun hres ↦ ResOut_some.1 hres
  | none => exact fun hres ↦ ResOut_none.1 hres

/-- **`heap_base::<Mem>` meets `HeapFullSpec`**, given `GPow::log_miss`'s contract. -/
theorem heap_full_spec (hp : Placed code k) (hlm : LogMissSpec rt S) : HeapFullSpec rt S := by
  intro σ pt pg mm h tb m H
  rw [hp.label entry_at, heap_entry_zero]
  have Hc := H.toHeapCore
  have hcont : ∀ x : BitVec 64, inK (mm.word (cellOf m)) = .ok (kOf x) → ∀ {d st},
      Pushed m d → st.pc = Host.addrOf (k + 38) → Base m x d st →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        HeapFullPost rt S σ mm h tb m st'.data) ∨ AtStop st') st :=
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
      · have : heapG mm (cellOf m) = mm.g := by unfold heapG; rw [hk]
        rw [this]
        exact Hc.ret_run R
      · have : heapBase mm (cellOf m) = .error (.notInK w) := by unfold heapBase; rw [hk]; rfl
        rw [this]
        exact hout
  · -- Past `used`: `Cell::UNWRITTEN`'s zero word.
    have hused : wordOf m.dmem (reg m .rsi + 736#64) 8 ≤ cellOf m := by rw [H.used.2]; omega
    refine Eventually.bind (un_step hp Hc hused H.zero) fun st ⟨hpc, d, P, B⟩ ↦ ?_
    exact hcont 0#64 (by rw [word_of_ge hc]; exact inK_zero) P hpc B

#guard_axioms heap_full_spec

end

end ProverX64V3Clmul.Execute.HeapBase
