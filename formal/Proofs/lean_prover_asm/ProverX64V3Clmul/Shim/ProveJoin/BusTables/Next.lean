import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Home
import ProverAsm.Contract.Prove.WarmDrop
import ProverAsm.Heavy

/-!
# From a cut in `prove_execution` to the next one

- `Cut.next`: a state of the kit, reached from a cut, is a cut: what the stretch kept of the cut and what the cut kept of the entry make what the new cut keeps of the entry.
- `Cut.back`: after the return of a function that dispatches, called at a cut, there is a cut. The held blocks are those that the callee did not take, and the result's. `SameHeld` says which bytes stayed.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (eq_of_inRange_one)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowTablesLabel gPowBlocks)

set_option linter.unusedSectionVars false

/-- **The bytes of the frame and of the held blocks that the code did not write stayed**: `W` has the bytes that it wrote, `freed` the blocks that it took. -/
structure SameHeld (mx : MachineData) (own freed : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (d d' : DataMem) : Prop where
  frame : ∀ o < 2888, ¬ W (xf mx o) → d'.get? (xf mx o) = d.get? (xf mx o)
  blocks : ∀ b ∈ own, b ∉ freed → ∀ q, InRange b.1 b.2 q → ¬ W q → d'.get? q = d.get? q

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' σ'' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own own'' : List (BitVec 64 × Nat)} {δ δ' : Nat} {m m'' : MachineData} {q : BitVec 64} {lines'' : Nat → BitVec 64 × Nat}

namespace Cut
variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m)
include C

theorem shared_map (h : DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) : (m.dmem.get? q).isSome := by
  rcases C.shared h with hp | ⟨i, hi, hp⟩ | ⟨hp, -⟩
  · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
    exact (live_byte C.kept.rt.2.1 hb hq).1
  · exact (C.tls_word hi (.inr hp)).1
  · exact (C.image_off (writable_image hp)).1

/-- **Memory that the runtime may change is off what is shared**, as the stack and the held blocks are. -/
theorem rt_mine (h : RtMem σ' T' sc'.lines m.dmem q) : ¬ DispatchReads pool' wp' T' cell m.dmem q ∧ ¬ WorkerMem σ' wp' T' sc'.tbs m.dmem q ∧ (∀ i < T', ¬ TlsByte sc' i q) ∧
    q ≠ tb + addrOf inTaskDtpoffLabel ∧ (2 ≤ T' → ¬ ThreadRo q) ∧ ¬ PowByte m.dmem q := by
  have off : (m.dmem.get? q).isSome → ¬ σ'.own q → ¬ InRegions (sc'.regions T') q → False := fun h1 h2 h3 ↦ by
    rcases h with h | h | ⟨i, hi, h⟩
    · exact h2 h
    · exact ProverAsm.Runtime.not_none_of_some h1 h
    · exact h3 (line_region hi h)
  have free : Free S mx σ' T' pool' wp' tb sc' own m.dmem q → False := fun h ↦ off h.map h.rt h.scr
  have shr : ¬ (DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) := fun hx ↦
    off (C.shared_map hx) (C.shared_off hx).2.1 fun ⟨r, hr, hq⟩ ↦ (C.shared_off hx).2.2.1 ⟨r, List.mem_append_left _ hr, hq⟩
  refine ⟨fun hx ↦ shr (.inl hx), fun hx ↦ shr (.inr hx), fun i hi hx ↦ ?_, fun hx ↦ ?_, fun _ hx ↦ free (C.free_fixed (threadRo_fixed hx)), fun hx ↦ free (C.free_pow hx)⟩
  · obtain ⟨h1, h2, h3⟩ := C.tls_word hi hx
    rcases h with h | h | ⟨j, hj, h⟩
    · exact h2 h
    · exact ProverAsm.Runtime.not_none_of_some h1 h
    · exact h3 _ (line_live (cold := none) C.kept.ready hj h) h
  · subst hx
    exact off C.task_off.1 C.task_off.2.1 C.task_scr

omit C in
theorem pow_static : (gPowTablesLabel, 56) ∈ proveImageAll.statics := by decide +kernel

/-! The state of the kit may be one where the code also wrote the result: `rw` has no other bytes. -/

variable {rw W : List (BitVec 64 × Nat)} (H : Home rt S σ' T' pool' wp' tb cell sc' own rw W (atEntry mx m)) (hrw : ∀ q, InRegions rw q → InRange (reg mx .rdi) 296 q)
  (h : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + δ') own W (atEntry mx m) σ'' lines'' own'' m'')
include H hrw h

theorem image_rw (hq : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q) : ¬ InRegions rw q := fun hx ↦ (C.kept.result.2.2 q (hrw q hx)).2.2.2.2.2.1 hq

theorem pow_rw (hq : PowByte m.dmem q) : ¬ InRegions rw q := by
  rcases hq with hq | ⟨b, hb, hq⟩
  · refine C.image_rw H hrw h ⟨(addrOf gPowTablesLabel, 56), List.mem_append_left _ (List.mem_append_right _ ?_), hq⟩
    unfold Image.writable
    exact List.mem_map.mpr ⟨_, pow_static, rfl⟩
  · exact fun hx ↦ (C.kept.result.2.2 q (hrw q hx)).2.2.2.1 b (gPow_live C.kept.tables.1 hb) hq

/-- A live block now: it was live at the cut, or its bytes were the runtime's to change, or a held block's. -/
theorem new_live {b : BitVec 64 × Nat} (hb : b ∈ σ''.live) (hq : InRange b.1 b.2 q) : b ∈ σ'.live ∨ RtMem σ' T' sc'.lines m.dmem q ∨ InRegions own q := by
  by_cases hl : b ∈ σ'.live
  · exact .inl hl
  · exact .inr (h.run.2.2.2.2.2.1 b hb hl q hq)

theorem same_free (hf : Free S mx σ' T' pool' wp' tb sc' own m.dmem q) (hn : ¬ InRegions rw q) : m''.dmem.get? q = m.dmem.get? q ∧ Free S mx σ'' T' pool' wp' tb { sc' with lines := lines'' } own'' m''.dmem q := by
  have hq : InRegions [(q, 1)] q := ⟨_, List.mem_singleton.mpr rfl, by simp [InRange]⟩
  have R : RoAt S σ' T' pool' wp' tb cell sc' own rw (atEntry mx m) [(q, 1)] := by
    have R0 := C.free_byte hf
    refine ⟨R0.map, R0.off, fun p hp ↦ ?_⟩
    obtain ⟨a, b, c, d⟩ := R0.free p hp
    obtain ⟨r, hr, hp⟩ := hp
    obtain rfl := List.mem_singleton.mp hr
    obtain rfl := eq_of_inRange_one hp
    refine ⟨a, fun ⟨r, hr, hx⟩ ↦ ?_, c, d⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact b ⟨r, List.mem_append_left _ hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hn ⟨r, hr, hx⟩
    · exact b ⟨r, List.mem_append_right _ hr, hx⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := R.now H h hq
  refine ⟨h1, h2, h6, h3, h4, fun ⟨b, hb, hx⟩ ↦ ?_, h5, fun h2 hx ↦ hf.late h2 (lateMem_threads h.threads hx), hf.task⟩
  rcases h.own_src hb hx with (hx | hx | ⟨i, hi, hx⟩) | hx
  · exact hf.rt hx
  · exact ProverAsm.Runtime.not_none_of_some hf.map hx
  · exact hf.scr (line_region hi hx)
  · exact hf.blocks hx

theorem pow_same : gPowBlocks m''.dmem = gPowBlocks m.dmem ∧ ∀ q, PowByte m.dmem q → m''.dmem.get? q = m.dmem.get? q := by
  have key : ∀ q, PowByte m.dmem q → m''.dmem.get? q = m.dmem.get? q := fun q hq ↦ (C.same_free H hrw h (C.free_pow hq) (C.pow_rw H hrw h hq)).1
  exact ⟨gPowBlocks_same fun i hi ↦ key _ (.inl (inRange_offset hi)), key⟩

theorem nextR : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' { sc' with lines := lines'' } own'' δ' m'' := by
  have K := C.kept
  have hla := K.rt.2.1
  obtain ⟨hpw, hps⟩ := C.pow_same H hrw h
  have hpow : ∀ q, PowByte m''.dmem q ↔ PowByte m.dmem q := fun q ↦ by unfold PowByte; rw [hpw]
  have ownLive : ∀ {q}, InRegions own q → ∃ b ∈ σ'.live, InRange b.1 b.2 q := fun h ↦ let ⟨b, _, hb, hq⟩ := C.own_live' h; ⟨b, hb, hq⟩
  -- a byte of the image now
  have img : ∀ q, InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q → ¬ RtMem σ' T' sc'.lines m.dmem q ∧ ¬ InRegions own q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := C.image_off hq
    refine ⟨?_, fun hx ↦ let ⟨b, hb, hq⟩ := ownLive hx; h3 b hb hq⟩
    rintro (hx | hx | ⟨i, hi, hx⟩)
    · exact h2 hx
    · exact ProverAsm.Runtime.not_none_of_some h1 hx
    · exact h3 _ (line_live (cold := none) K.ready hi hx) hx
  have stk : ∀ q, scratchRet mx S q → ¬ RtMem σ' T' sc'.lines m.dmem q ∧ ¬ InRegions own q := fun q hq ↦
    ⟨(H.stk_rt (q := q) hq).2, fun hx ↦ H.stk_blocks (q := q) hq (inr_reg hx)⟩
  have e : ∀ n o : Nat, n + o = 2936 → xf mx o = rspOf mx - BitVec.ofNat 64 n := fun n o hno ↦ by
    unfold xf
    rw [show (2936#64 : BitVec 64) = BitVec.ofNat 64 (n + o) by rw [hno], BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  -- a block that is live at the cut and named now was held or a scratch's
  have old : ∀ b, b ∈ own'' ∨ b ∈ ({ sc' with lines := lines'' } : Scratches).blocks T' → b ∈ σ'.live → 0 < b.2 → b ∈ own ∨ b ∈ sc'.blocks T' := fun b hb hl h0 ↦ by
    rcases hb with hb | hb
    · exact h.old b hb hl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have hi := List.mem_range.mp hi
      have hq := inRange_self (a := (lineBlock (lines'' i)).1) h0
      obtain ⟨h1, h2⟩ := live_byte hla hl hq
      rcases h.run.2.2.2.2.1 i hi _ hq with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
      · exact absurd hx h2
      · exact absurd hx (ProverAsm.Runtime.not_none_of_some h1)
      · exact .inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, (ProverAsm.Bus.X64.BodyKit.live_eq hla hl (line_live (cold := none) K.ready hj hx) hq hx).symm⟩)
      · exact .inl (ProverAsm.Bus.X64.BodyKit.live_eq hla hl (K.own.live r hr) hq hx ▸ hr)
  refine ⟨?_, C.image, C.room⟩
  refine
    { rsp := by rw [h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]; unfold xf; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      df := h.df
      saved := fun r hr ↦ ?_
      ret := h.ret.trans K.ret
      rt := h.run.1
      live := fun b hb h0 h1 h2 ↦ ?_
      ready := h.ready
      tbs := K.tbs
      samePool := K.samePool
      count := K.count
      inTask := h.inTask
      tables := ?_
      hole := HoleKept.trans K.hole h.hole
      mem := fun q hq ↦ ?_
      source := fun q hq ↦ ?_
      taken := fun b hb hl h0 ↦ ?_
      offLines := h.offLines
      frame := ?_
      image := ?_
      apart := ?_
      own := ⟨h.own.live, h.own.apart, h.own.stack⟩
      result := ?_ }
  · have hs := h.saved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e 48 2888 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 48) 8 _ from hs (.rbx, rspOf mx - 48#64) (by simp [rbpSlots, rspOf]))
    · rw [e 40 2896 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 40) 8 _ from hs (.r12, rspOf mx - 40#64) (by simp [rbpSlots, rspOf]))
    · rw [e 32 2904 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 32) 8 _ from hs (.r13, rspOf mx - 32#64) (by simp [rbpSlots, rspOf]))
    · rw [e 24 2912 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 24) 8 _ from hs (.r14, rspOf mx - 24#64) (by simp [rbpSlots, rspOf]))
    · rw [e 16 2920 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 16) 8 _ from hs (.r15, rspOf mx - 16#64) (by simp [rbpSlots, rspOf]))
    · rw [e 8 2928 rfl]; exact (show WordAt _ (rspOf mx - BitVec.ofNat 64 8) 8 _ from hs (.rbp, rspOf mx - 8#64) (by simp [rbpSlots, rspOf]))
  · refine h.run.2.1 b (K.live b hb h0 h1 h2) (fun hx ↦ ?_) fun hx ↦ ?_
    · exact (K.taken b (.inr hx) hb h0).elim h1 h2
    · exact (K.taken b (.inl hx) hb h0).elim h1 h2
  · have ht := gPowTables_same K.tables.1 (fun i hi ↦ hps _ (.inl (inRange_offset hi))) fun p hp ↦ hps p (.inr hp)
    refine ⟨⟨fun i hi ↦ (C.same_free H hrw h (C.free_pow (.inl (inRange_offset hi))) (C.pow_rw H hrw h (.inl (inRange_offset hi)))).2.rt, gPowMem_live ht.2 fun b hb ↦ ?_⟩, ?_⟩
    · rw [hpw] at hb
      have hl := gPow_live K.tables.1 hb
      have h0 : 0 < b.2 := (hla.2.2 b hl).2.2.2.2.1
      have hf := C.free_pow (q := b.1) (.inr ⟨b, hb, inRange_self h0⟩)
      refine h.run.2.1 b hl (fun hx ↦ ?_) fun hx ↦ hf.blocks ⟨b, hx, inRange_self h0⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hf.scr (line_region (List.mem_range.mp hi) (inRange_self h0))
    · have h0 := K.tables.2
      unfold ProverAsm.Contract.Layout.TablesBuilt at h0 ⊢
      rw [← h0]
      refine wordOf_congr fun i hi ↦ hps _ (.inl ?_)
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_offset (by omega)
  · have src : ¬ (RtMem σ' T' sc'.lines m.dmem q ∨ (PoolMem pool' wp' T' m.dmem q ∨ 2 ≤ T' ∧ LateMem σ' T' sc'.tbs q) ∨ (∃ i < T', InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q) ∨ InRegions own q) :=
      fun hx ↦ hq (K.source q hx)
    by_cases ht : q = tb + addrOf inTaskDtpoffLabel
    · have e1 := h.inTask.byte (i := 0) (by omega)
      have e2 := K.inTask.byte (i := 0) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← ht] at e1 e2
      exact e1.trans (e2.symm.trans (K.mem q hq))
    refine (h.mem q fun hx ↦ ?_).trans (K.mem q hq)
    rcases hx with (hx | hx | hx | hx | (⟨i, hi, hx | hx⟩ | hx | hx)) | hx | hx
    · exact hq (.inl hx)
    · exact src (.inl (.inl hx))
    · exact src (.inl (.inr (.inl hx)))
    · exact src (.inr (.inl hx))
    · exact src (.inr (.inr (.inl ⟨i, hi, hx⟩)))
    · exact src (.inl (.inr (.inr ⟨i, hi, hx⟩)))
    · exact src (.inl (.inl hx))
    · exact src (.inl (.inr (.inl hx)))
    · exact ht (eq_of_inRange_one hx)
    · obtain ⟨r, hr, hx⟩ := (H.written q).mpr hx
      rcases List.mem_append.mp hr with hr | hr
      · exact hq (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, hrw q ⟨r, hr, hx⟩⟩))))
      · exact src (.inr (.inr (.inr ⟨r, hr, hx⟩)))
  · refine K.source q ?_
    rcases hq with hq | (hq | ⟨h2, hq⟩) | hq | ⟨b, hb, hq⟩
    · exact (h.back hq).elim .inl fun hx ↦ .inr (.inr (.inr hx))
    · rcases h.run.2.2.2.1 q hq with hx | ⟨i, h0, hi, hx⟩
      · exact .inr (.inl (.inl hx))
      · exact .inr (.inl (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))
    · exact .inr (.inl (.inr ⟨h2, lateMem_threads h.threads hq⟩))
    · exact .inr (.inr (.inl hq))
    · exact (h.own_src hb hq).elim .inl fun hx ↦ .inr (.inr (.inr hx))
  · by_cases hl' : b ∈ σ'.live
    · exact K.taken b (old b hb hl' h0) hl h0
    · by_cases h1 : b ∈ ebl ++ kbl
      · exact .inl h1
      by_cases h2 : b ∈ sc.blocks T
      · exact .inr h2
      exact absurd (K.live b hl h0 h1 h2) hl'
  · have hst : StackOk (atEntry mx m) S := K.frame.stack
    refine ⟨K.frame.rule, ⟨hst.1, hst.2.1, fun i hi ↦ show (m''.dmem.get? _).isSome = true from h.stk_map H (inRange_lt' hi)⟩, K.frame.low, fun q hq hx ↦ h.stk_rt H hq (.inl hx), fun b hb ↦ ?_, K.frame.got⟩
    have hb' := h.la.2.2 b hb
    refine ⟨hb'.2.1, Fragment.apart_of_disjoint hb'.2.2.2.2.1 (by omega) hb'.2.1 C.stk_wrap fun q hq hs ↦ ?_⟩
    rcases C.new_live H hrw h hb hq with hl | hl | hl
    · exact C.live_stack hl hq hs
    · exact (stk q hs).1 hl
    · exact (stk q hs).2 hl
  · refine ⟨fun q hq ↦ (C.same_free H hrw h (C.free_fixed hq) (C.image_rw H hrw h (fixed_image hq))).1.trans (K.image.same q hq), fun q hq ↦ ?_, K.image.threads, fun h2 ↦ ?_⟩
    · obtain ⟨h1, h3⟩ := img q hq
      obtain ⟨h4, h5, h6⟩ := C.image_off hq
      refine ⟨h.kept q (fun hx ↦ hx.elim h1 h3) h4, fun hx ↦ (h.back (.inl hx)).elim h1 h3, fun b hb hx ↦ ?_⟩
      rcases C.new_live H hrw h hb hx with hl | hl | hl
      · exact h6 b hl hx
      · exact h1 hl
      · exact h3 hl
    · refine PoolPlaces.of_dispatchRt (K.image.places h2) h2 hla K.ready h.run fun q hq ↦ ?_
      obtain ⟨h1, h3, -⟩ := K.apart.mine q (.inr hq)
      exact ⟨fun hx ↦ h1 (.inl hx), fun j h0 hj hx ↦ h3 (.inr ⟨h2, .inl ⟨j, h0, hj, .inl hx⟩⟩)⟩
  · refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have key : _ := show _ from (by
        rcases hq with hq | ⟨b, hb, hq⟩
        · exact K.apart.mine q (.inl hq)
        · exact (h.own_src hb hq).elim C.rt_mine fun hx ↦ K.apart.mine q (.inr hx) :
          ¬ DispatchReads pool' wp' T' cell m.dmem q ∧ ¬ WorkerMem σ' wp' T' sc'.tbs m.dmem q ∧ (∀ i < T', ¬ TlsByte sc' i q) ∧
            q ≠ tb + addrOf inTaskDtpoffLabel ∧ (2 ≤ T' → ¬ ThreadRo q) ∧ ¬ PowByte m.dmem q)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key
      exact ⟨fun hx ↦ (h.shared_back (.inl hx)).elim h1 h2, fun hx ↦ (h.shared_back (.inr hx)).elim h1 h2, h3, h4, h5, fun hx ↦ h6 ((hpow q).mp hx)⟩
    · have hf := (C.same_free H hrw h (C.free_pow ((hpow q).mp hq)) (C.pow_rw H hrw h ((hpow q).mp hq))).2
      exact ⟨hf.map, hf.rt, hf.scr, hf.pool, hf.late, hf.task⟩
  · obtain ⟨r1, r2, r3⟩ := K.result
    refine ⟨r1, r2, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := r3 q hq
    have hb : ¬ InRegions own q := fun hx ↦ let ⟨b, hb, hq⟩ := ownLive hx; h4 b hb hq
    have hrt : ¬ RtMem σ' T' sc'.lines m.dmem q := fun hx ↦ hx.elim h3 fun hx ↦ hx.elim (ProverAsm.Runtime.not_none_of_some h1) fun ⟨i, hi, hl⟩ ↦ h5 (line_region hi hl)
    have hrt' : ¬ RtMem σ'' T' lines'' m''.dmem q := fun hx ↦ (h.back hx).elim hrt hb
    refine ⟨h.kept q (fun hx ↦ hx.elim hrt hb) h1, h2, fun hx ↦ hrt' (.inl hx), fun b hb' hx ↦ ?_, fun hx ↦ (scr_now hx).elim (fun ⟨i, hi, hc⟩ ↦ h5 (cell_region hi hc)) hrt', h6,
      fun hx ↦ (h.shared_back (.inl hx)).elim h7 h8, fun hx ↦ (h.shared_back (.inr hx)).elim h7 h8, h9⟩
    rcases C.new_live H hrw h hb' hx with hl | hl | hl
    · exact h4 b hl hx
    · exact hrt hl
    · exact hb hl

omit H hrw h in
theorem next (h : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + δ') own own (atEntry mx m) σ'' lines'' own'' m'') :
    Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' { sc' with lines := lines'' } own'' δ' m'' := C.nextR C.home (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) h

end Cut

open ProverAsm.Contract.Bus.Rows (Back) in
/-- **After the return of a function called at a cut**, which took the held blocks `freed` and may have written `W`: bytes of the frame and of held blocks. -/
theorem Cut.back {mc : MachineData} (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 mc) {freed W ownB : List (BitVec 64 × Nat)} {st : MachineState}
    (B : Back rt (S - 2944) σ' T' pool' wp' tb cell sc' freed W mc σ'' ownB st) (hf : ∀ b ∈ freed, b ∈ own) (hW : ∀ q, InRegions W q → (∃ o < 2888, q = xf mx o) ∨ InRegions own q) :
    ∃ lines, Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' { sc' with lines := lines } (own.filter (· ∉ freed) ++ ownB) 0 st.data ∧
      SameHeld mx own freed (InRegions W) mc.dmem st.data.dmem := by
  have H := C.home
  have hS := C.room
  have h0 : KeptAt rt S σ' T' pool' wp' tb cell sc' 2944 own own (atEntry mx mc) σ' sc'.lines own mc := C.start
  obtain ⟨lines, hD, hl⟩ := B.run
  have hdis : ∀ b ∈ own, b ∉ freed → b ∉ ownB := fun b hb hn hx ↦ (B.old b hx (C.kept.own.live b hb)).elim hn (C.kept.offLines b hb)
  have hsrc : ∀ b ∈ ownB, ∀ q, InRange b.1 b.2 q → RtMem σ' T' sc'.lines mc.dmem q ∨ InRegions freed q := fun b hb q hq ↦ by
    by_cases hlv : b ∈ σ'.live
    · rcases B.old b hb hlv with hx | hx
      · exact .inr ⟨b, hx, hq⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact .inl (.inr (.inr ⟨i, List.mem_range.mp hi, hq⟩))
    · exact hD.2.2.2.2.2.1 b (B.own.live b hb) hlv q hq
  have hsame : SameOutside mc.dmem st.data.dmem fun q ↦ DispatchMem (S - 2944) σ' pool' wp' T' { sc' with lines := sc'.lines } mc q ∨ InRegions W q := fun q hq ↦ by
    by_cases ht : q = tb + addrOf inTaskDtpoffLabel
    · have e1 := B.inTask.byte (i := 0) (by omega)
      have e2 := C.kept.inTask.byte (i := 0) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← ht] at e1 e2
      exact e1.trans e2.symm
    · refine B.mem q fun hx ↦ ?_
      rcases hx with hx | hx | hx
      · exact hq (.inl hx)
      · exact ht (eq_of_inRange_one hx)
      · exact hq (.inr hx)
  have hk := h0.dispatch H (by omega) (by omega) hD B.kept hf hsame (fun q hq ↦ by
      rcases hW q hq with ⟨o, ho, rfl⟩ | hx
      · have h1 := H.rsp
        have h4 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
        have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := h1
        refine .inl ⟨H.stk.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat by omega), fun hx ↦ ?_⟩
        have : (rspOf mx).toNat - 48 ≤ (xf mx o).toNat ∧ (xf mx o).toNat < (rspOf mx).toNat := (H.pushes (by omega)).mp hx
        omega
      · exact .inr (.inr hx)) (f' := 2936 + 0) (own' := own.filter (· ∉ freed) ++ ownB)
    (by
      rw [B.rsp, C.kept.rsp]
      show xf mx 0 - BitVec.ofNat 64 8 + 8#64 = rspOf mx - BitVec.ofNat 64 2936
      rw [BitVec.sub_add_cancel]
      unfold xf
      exact BitVec.add_zero _) B.df B.hole
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · exact .inl (by simpa using hb)
      · exact .inr ⟨B.own.live b hb, hsrc b hb, hl b hb⟩)
    (by
      refine List.nodup_append.mpr ⟨(own_nodup h0).filter _, ?_, fun b hb c hc e ↦ ?_⟩
      · refine List.Pairwise.imp_of_mem (fun {b c} hb _ hap e ↦ ?_) B.own.apart
        subst e
        have := (hD.1.2.1.2.2 b (B.own.live b hb)).2.2.2.2.1
        unfold Apart at hap
        omega
      · subst e
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
        exact hdis b h1 (by simpa using h2) hc)
  refine ⟨lines, C.next hk, fun o ho hn ↦ hsame _ fun hx ↦ hx.elim ?_ hn, fun b hb _ q hq hn ↦ hsame q fun hx ↦ hx.elim (h0.own_keep_disp H (by omega) hb hq) hn⟩
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have h4 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
  exact h0.stk_keep_disp H (by omega) (show (rspOf mx).toNat - 2944 ≤ _ by omega) (show _ < (rspOf mx).toNat + 8 by omega)

end

#guard_axioms Cut.next
#guard_axioms Cut.back

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
