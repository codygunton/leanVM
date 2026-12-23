module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Consts

/-!
# `walk::<Mem>`'s precondition is satisfiable

`walkMemPre_sat`: on the witness host (`whost`), with the witness's runtime (`LibcWitness.wrt`),
kit (`wKit`) and machine (`wm`), `WalkMemPre` holds of a one-op plan, an empty `Mem`, `Run` and
`Vec<Lanes>`, `Stop::Never`, the six live blocks `wBl` and `TABLE` not built, for every stack
budget `S` the witness's stack holds. So `walk_mem_spec'`'s contract is not vacuous.

Every region is located by address (`Loc`): the read-only sections from `roBase`, the heap's
blocks, the objects' zone from `dBase`, the stack from `0x40000000`. Each field of the
precondition is a lemma of its own, stated as the field is.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)

/-- The addresses' values, unfolded, for `omega`. -/
macro "wnum" : tactic => `(tactic| (simp only [resA, memA, runA, lanesA, stopA, emptyA, planA, progA,
  atA, opsA, dBase, rspA, roAddr, roBase, heapTop, blkAddr, tableBytes, walkFrame] at *; omega))

/-- The objects: the result, the `Mem`, the `Run`, the `Vec<Lanes>`. -/
theorem objs_eq : [(reg wm .rdi, walkResBytes), (reg wm .rdx, memBytes), (reg wm .rcx, runBytes),
    (reg wm .r8, 24)] = [(A resA, 104), (A memA, 768), (A runA, 288), (A lanesA, 24)] := rfl

theorem objs_toNat {r : Region} (hr : r ∈ [(A resA, 104), (A memA, 768), (A runA, 288),
    (A lanesA, 24)]) : dBase ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ dBase + 0x558 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- A live block's byte is in the heap. -/
theorem inBlk_toNat {p : BitVec 64} (h : InBlk p) : 0x10000020 ≤ p.toNat ∧ p.toNat < heapTop := by
  obtain ⟨k, hk, h1, h2⟩ := h
  have := blkSize_le hk
  simp only [blkAddr, heapTop] at *
  omega

theorem wBl_toNat {b : Region} (hb : b ∈ wBl) :
    0x10000020 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ heapTop := by
  obtain ⟨k, hk, rfl⟩ := mem_wBl hb
  have := blkSize_le hk
  have e : (A (blkAddr k)).toNat = blkAddr k := toNat_A (by simp only [blkAddr]; omega)
  rw [e]
  simp only [blkAddr, heapTop]
  omega

/-- **What the walk writes**: the objects (below `dBase + 0x558`) and the live blocks. -/
theorem walkW_toNat {p : BitVec 64} (h : WalkW wm wBl p) :
    (dBase ≤ p.toNat ∧ p.toNat < dBase + 0x558) ∨ InBlk p := by
  obtain ⟨r, hr, hin⟩ := h
  rw [objs_eq] at hr
  rcases List.mem_append.mp hr with hr | hr
  · have := objs_toNat hr
    have := toNat_of_inRange (by simp only [dBase] at this; omega) hin
    left
    omega
  · right
    have hb := wBl_toNat hr
    obtain ⟨k, hk, rfl⟩ := mem_wBl hr
    have e : (A (blkAddr k)).toNat = blkAddr k := toNat_A (by simp only [blkAddr]; omega)
    simp only [e] at hb
    have := toNat_of_inRange (by rw [e]; simp only [heapTop] at hb; omega) hin
    rw [e] at this
    exact ⟨k, hk, this.1, this.2⟩

/-- What the walk writes is in the objects' zone or the heap. -/
theorem walkW_lo {p : BitVec 64} (h : WalkW wm wBl p) :
    (dBase ≤ p.toNat ∧ p.toNat < dBase + 0x558) ∨ (0x10000020 ≤ p.toNat ∧ p.toNat < heapTop) := by
  rcases walkW_toNat h with h | h
  · exact .inl h
  · exact .inr (inBlk_toNat h)

/-- The stack below the entry's RSP. -/
theorem stk_toNat {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    (rspOf wm - BitVec.ofNat 64 (S + walkFrame)).toNat = rspA - (S + walkFrame) := by
  rw [wm_rsp]
  simp only [A, rspA, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem offStk {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) {p : BitVec 64}
    (hp : p.toNat < 0x40000000) : ¬ scratchRet wm (S + walkFrame) p := fun hs ↦ by
  have := scratchRet_toNat (by omega) hs
  omega

/-- A byte outside the runtime's reserved bytes and its free heap is not the runtime's. -/
theorem offOwn {p : BitVec 64} (hp : (0xA060 ≤ p.toNat ∧ p.toNat < 0x10000000) ∨
    (0x20000000 ≤ p.toNat ∧ p.toNat < 0x40000000) ∨ InBlk p) : ¬ wσ.own p := fun ho ↦ by
  rcases own_toNat ho with h | ⟨h1, h2, h3⟩
  · rcases hp with hp | hp | hp
    · omega
    · omega
    · have := inBlk_toNat hp; simp only [heapTop] at this; omega
  · rcases hp with hp | hp | hp
    · omega
    · omega
    · exact h3 hp

theorem table_bytes {p : BitVec 64} (ht : TableMem none p) :
    roAddr 19 ≤ p.toNat ∧ p.toNat < roAddr 19 + 664 := by
  rcases ht with hp | ⟨_, h, _⟩
  · have := toNat_of_inRange (by rw [table_toNat]; decide) hp
    rw [table_toNat] at this
    exact this
  · exact nomatch h

theorem roData_bytes {r : Region} (hr : r ∈ roData) :
    roBase ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ roAddr 10 := by
  obtain ⟨j, hj, hs⟩ := roData_sec r hr
  unfold InSec at hs
  simp only [roAddr, roBase] at *
  omega

theorem roData_in {r : Region} (hr : r ∈ roData) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    roBase ≤ p.toNat ∧ p.toNat < roAddr 10 := by
  have h := roData_bytes hr
  have := toNat_of_inRange (by simp only [roAddr, roBase] at h; omega) hp
  omega

theorem constRegs_in {r : Region} (hr : r ∈ constRegs) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    roAddr 10 ≤ p.toNat ∧ p.toNat < roAddr 19 := by
  obtain ⟨j, hj1, hj2, hs⟩ := constRegs_sec r hr
  have := inSec_toNat hs (by omega) hp
  simp only [roAddr, roBase] at *
  omega

/-! ## The fields -/

theorem readsOk_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    ∀ p, wKit.reads p → (wm.dmem.get? p).isSome ∧ ¬ wσ.own p ∧
      ¬ scratchRet wm (S + walkFrame) p ∧ ¬ TableMem none p := fun p hp ↦ by
  have := wReads_iff.mp hp
  refine ⟨by rw [wm_dmem, wmem_get]; rfl, offOwn (.inr (.inl (by wnum))), offStk hS (by wnum),
    fun ht ↦ ?_⟩
  have := table_bytes ht
  wnum

/-- A word read twice. -/
theorem WordAt.uniq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

theorem ctrlWord : WordAt wmem (A memA + 696#64) 8 emptyA :=
  dataWord (o := 0x3B8) (by addr) (by omega) (by decide) (by decide)

theorem ctrl_eq {ctrl : BitVec 64} (hc : WordAt wm.dmem (reg wm .rdx + 696#64) 8 ctrl.toNat) :
    ctrl = A emptyA := by
  rw [wm_dmem, wm_rdx] at hc
  exact BitVec.eq_of_toNat_eq ((WordAt.uniq hc ctrlWord).trans (toNat_A (by decide)).symm)

theorem empty_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    EmptyGroupOk wσ wm.dmem (reg wm .rdx) ([(reg wm .rdi, walkResBytes), (reg wm .rdx, memBytes),
      (reg wm .rcx, runBytes), (reg wm .r8, 24), (rspOf wm - BitVec.ofNat 64 (S + walkFrame),
        S + walkFrame + 8)] ++ wBl) ∧ ∀ ctrl : BitVec 64,
      WordAt wm.dmem (reg wm .rdx + 696#64) 8 ctrl.toNat →
      WordAt wm.dmem (reg wm .rdx + 704#64) 8 0 → OffTable none [(ctrl, 16)] := by
  have he : (A emptyA).toNat = emptyA := toNat_A (by decide)
  refine ⟨fun ctrl hc _ ↦ ?_, fun ctrl hc _ r hr ↦ ⟨?_, fun _ h ↦ nomatch h⟩⟩
  · obtain rfl := ctrl_eq hc
    refine ⟨by unfold NoWrap; decide, bytesAt_wmem (by decide) fun i hi ↦ ?_, fun p hp ↦ ?_,
      fun l hl i hi hin ↦ ?_, fun r hr ↦ ?_⟩
    · have hi' : i < 16 := by simpa using hi
      rw [he, show emptyA + i = dBase + (0x580 + i) by wnum, byteAt_data (by omega),
        List.getElem_replicate]
      unfold dataByte
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · obtain ⟨r, hr, hin⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      have := toNat_of_inRange (by decide) hin
      rw [he] at this
      exact offOwn (.inr (.inl (by wnum)))
    · have := toNat_of_inRange (by decide) hin
      rw [he] at this
      have := gotAddr_toNat hl hi
      have := (runtimeSyms_idx l hl).1
      wnum
    · unfold Apart
      rw [he]
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · right; show (A resA).toNat + 104 ≤ emptyA; decide
        · right; show (A memA).toNat + 768 ≤ emptyA; decide
        · right; show (A runA).toNat + 288 ≤ emptyA; decide
        · right; show (A lanesA).toNat + 24 ≤ emptyA; decide
        · left; rw [stk_toNat hS]; wnum
      · have := wBl_toNat hr
        right
        wnum
  · obtain rfl := ctrl_eq hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    unfold Apart
    rw [table_toNat, he]
    right
    wnum

theorem disj_w : ProverAsm.Statement.TranscriptTier.Disjoint
    ([(reg wm .rdi, walkResBytes), (reg wm .rdx, memBytes), (reg wm .rcx, runBytes),
      (reg wm .r8, 24)] ++ wBl) := by
  rw [objs_eq]
  unfold ProverAsm.Statement.TranscriptTier.Disjoint wBl Apart NoWrap
  decide

theorem ro_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    ∀ r ∈ roData, Mapped wm.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      Apart r.1 r.2 (rspOf wm - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) ∧
      ∀ i < r.2, ¬ wσ.own (r.1 + BitVec.ofNat 64 i) := fun r hr ↦ by
  have h := roData_bytes hr
  refine ⟨wmem_mapped _ _, by unfold NoWrap; wnum, ?_, fun i hi ↦ offOwn (.inl ?_)⟩
  · unfold Apart
    rw [stk_toNat hS]
    left
    wnum
  · rw [toNat_add_ofNat _ _ (by wnum)]
    wnum

theorem stopOk_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    Mapped wm.dmem (reg wm .r9) 24 ∧ NoWrap (reg wm .r9) 24 ∧
      ∀ p, InRange (reg wm .r9) 24 p → ¬ WalkW wm wBl p ∧ ¬ scratchRet wm (S + walkFrame) p := by
  refine ⟨wmem_mapped _ _, by unfold NoWrap; decide, fun p hp ↦ ?_⟩
  have hp' := toNat_of_inRange (by decide) hp
  rw [wm_r9, toNat_A (by decide)] at hp'
  refine ⟨fun hw ↦ ?_, offStk hS (by wnum)⟩
  rcases walkW_lo hw with h | h <;> wnum

theorem constsOffTable_w : ConstsOffTable := by
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · obtain ⟨i, hi, he⟩ := addr_lookup hl
    unfold Apart
    rw [he, table_toNat, toNat_A (by wnum)]
    left
    wnum
  · unfold Apart
    rw [addr_frob, table_toNat, toNat_A (by wnum)]
    left
    wnum

theorem tableOffStack_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    TableOffStack wm (S + walkFrame) := by
  unfold TableOffStack Apart
  rw [table_toNat, stk_toNat hS]
  left
  wnum

theorem wOk_w {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    ∀ p, WalkW wm wBl p → ¬ wσ.own p ∧ ¬ scratchRet wm (S + walkFrame) p ∧ ¬ wKit.reads p ∧
      (∀ b ∈ wσ.live, b ∉ wBl → ¬ InRange b.1 b.2 p) ∧ ¬ TableMem none p ∧
      (∀ r ∈ roData, ¬ InRange r.1 r.2 p) ∧ (∀ l ∈ lookupLabels, ¬ InRange (addrOf l) 16 p) ∧
      ¬ InRange (addrOf Field.Inv.frobLabel) 6144 p ∧
      ¬ InRange (addrOf vtableLabel + 32#64) 8 p := fun p hp ↦ by
  have hlo := walkW_lo hp
  refine ⟨fun ho ↦ ?_, offStk hS (by rcases hlo with h | h <;> wnum), fun hr ↦ ?_,
    fun b hb hnb ↦ absurd hb hnb, fun ht ↦ ?_, fun r hr hin ↦ ?_, fun l hl hin ↦ ?_,
    fun hin ↦ ?_, fun hin ↦ ?_⟩
  · rcases walkW_toNat hp with h | h
    · exact offOwn (.inr (.inl (by wnum))) ho
    · exact offOwn (.inr (.inr h)) ho
  · have := wReads_iff.mp hr
    rcases hlo with h | h <;> wnum
  · have := table_bytes ht
    rcases hlo with h | h <;> wnum
  · have := roData_in hr hin
    rcases hlo with h | h <;> wnum
  · have := constRegs_in (List.mem_append_left _ (List.mem_map_of_mem hl)) hin
    rcases hlo with h | h <;> wnum
  · have := constRegs_in (r := (addrOf Field.Inv.frobLabel, 6144))
      (List.mem_append_right _ (List.mem_cons_self ..)) hin
    rcases hlo with h | h <;> wnum
  · have := constRegs_in (r := (addrOf vtableLabel + 32#64, 8))
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hin
    rcases hlo with h | h <;> wnum

theorem wGot_w : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW wm wBl (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi hw ↦ by
    have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    rcases walkW_lo hw with h | h <;> wnum

/-- **`walk::<Mem>`'s precondition holds** on the witness, for any stack budget `S` the witness's
stack holds. -/
theorem walkMemPre_sat {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    WalkMemPre wKit wrt S wσ wPlan wProg (wMem, wRun, #[]) [] .never wBl none wm where
  rt := rtPre (by omega)
  df := rfl
  align := by rw [wm_rsp]; decide
  stop := ⟨dataWord (o := 0x560) (by rw [wm_r9]; addr) (by omega) (by decide) (by decide), wmem_mapped _ _⟩
  shared := ⟨wPh, wKit_shared, dataWord (o := 0x3D8) (by rw [wm_rdx]; addr) (by omega) (lt256 _) (by decide)⟩
  planWF _ _ h := absurd h (by simp [wPlan])
  ins i hi := by
    obtain rfl : i = 0 := by simp [wPlan] at hi; omega
    exact trivial
  readsOk := readsOk_w hS
  counts := ⟨fun _ ↦ Nat.le_refl _, Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩
  empty := empty_w hS
  objs := objsAt wKit trivial
  live b hb := ⟨hb, wmem_mapped _ _, (liveApart.2.2 b hb).2.1⟩
  disj := disj_w
  res := wmem_mapped _ _
  jt _ hpl := jtAt hpl
  wconsts := walkConsts
  roTable := offTable_of fun r hr ↦ by
    obtain ⟨j, hj, hs⟩ := roData_sec r hr
    exact ⟨j, by omega, by omega, hs⟩
  constsTable := offTable_of fun r hr ↦ by
    obtain ⟨j, -, hj, hs⟩ := constRegs_sec r hr
    exact ⟨j, by omega, by omega, hs⟩
  ro := ro_w hS
  stopOk := stopOk_w hS
  objsMapped := ⟨wmem_mapped _ _, wmem_mapped _ _, wmem_mapped _ _⟩
  countsLen := ⟨1, dataWord (o := 0x428) (by rw [wm_rcx]; addr) (by omega) (by decide) (by decide),
    Nat.le_refl _⟩
  pos b hb := by
    obtain ⟨k, hk, rfl⟩ := mem_wBl hb
    exact (blkSize_le hk).1
  consts := ⟨hintsConsts (by omega), vtableAt, vtableOffStack (by omega), constsOffTable_w⟩
  table := ⟨dlogTableAt, tableOffStack_w hS, fun _ h ↦ nomatch h⟩
  wOk := wOk_w hS
  wGot := wGot_w

/-- **The strings `ExecError::new` reads**, as `WalkMemPre`'s `errConsts` asks them (the
statement change of `b-errconsts`, not on this branch's `WalkMemPre`). -/
theorem walkMemErrConsts_sat {S : Nat} (hS : S + walkFrame + 8 ≤ 0x40000000) :
    ProverX64V3Clmul.Execute.ErrConstsAt wσ wm (S + walkFrame) ∧
      OffTable none ProverX64V3Clmul.Execute.errConstRegions ∧
      ∀ p, InRegions ProverX64V3Clmul.Execute.errConstRegions p → ¬ WalkW wm wBl p ∧
        ¬ wKit.reads p := by
  refine ⟨errConstsAt (by omega), offTable_of fun r hr ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨j, hj1, hj2, hs⟩ := errConstRegions_sec r hr
    exact ⟨j, hj2, by omega, hs⟩
  · obtain ⟨r, hr, hin⟩ := hp
    obtain ⟨j, hj1, hj2, hs⟩ := errConstRegions_sec r hr
    have := inSec_toNat hs hj2 hin
    refine ⟨fun hw ↦ ?_, fun hrd ↦ ?_⟩
    · rcases walkW_lo hw with h | h <;> wnum
    · have := wReads_iff.mp hrd
      wnum

#guard_axioms walkMemPre_sat
#guard_axioms walkMemErrConsts_sat

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
