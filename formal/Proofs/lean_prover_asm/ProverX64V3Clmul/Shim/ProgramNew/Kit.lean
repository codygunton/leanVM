module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# `Program::new`: the facts every phase uses

From `ProgramNewPre`, for every phase's walk (the phases' modules import this one):

- the stack (`stack_facts`, `stack_ok`, `frame_stack`, `frame_ok`) and the outer memory
  (`out_cases`, `out_scratch`);
- the bytes the function only reads (`Mine`): the slot, the compiled program, its blocks `cbl`,
  the GOT slots (`res_mine`, `cp_mine`, `cbl_mine`, `got_mine`); one is as at the entry at a cut whose
  dirty ranges are the frame's, `TABLES`' or born regions' (`DirtyOk`, `mine_kept`);
- the frame's base (`base17`);
- the runtime along the function (`RtIn`) across writes that miss the runtime's memory, its GOT
  slots and `TABLES` (`RtIn.frame`), and a callee's `RtPre` at a call (`rtPre_call`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop} {rel : Option (BitVec 64 → Prop)}

/-- A byte the function only reads (until the exit, for the slot): data memory at the entry, not
the runtime's, not the call's stack. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- A cut's dirty ranges are on the frame (region 0, its `fsz + 8` bytes), on `TABLES` (region 8,
56 bytes) or on born regions, each within its region. -/
def DirtyOk (c : Cut2) : Bool :=
  c.rs[0]? == some (17, fsz + 8) && c.rs[8]? == some (23, 56) && c.dirty.all fun q =>
    (q.1 == 0 || q.1 == 8 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- The entry's runtime precondition. -/
theorem pre_rt (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) : RtPre rt S σ0 m0 := hpre.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : scratchRet m0 S a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The frame's `fsz + 8` bytes, from `fsz` below the entry's RSP, are on the call's stack. -/
theorem frame_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : Out σ0 S m0 a) : σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's at the entry or the scratch stack. -/
theorem out_scratch (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : Out σ0 S m0 a) : σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬Out σ0 S m0 a := fun ho => (out_cases hpre ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

omit [Host] in
/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region {b : BitVec 64}
    {n : Nat} (hmap : Mapped m0.dmem b n)
    (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hown : ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i)) {i : Nat} (hi : i < n) :
    Mine σ0 S m0 (b + BitVec.ofNat 64 i) :=
  ⟨hmap i hi, hown i hi, hoff i hi⟩

/-- **A caller object is the function's to read**: the slot, the compiled program, a block of
`cbl`, their bytes. -/
theorem obj_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {q : BitVec 64 × Nat}
    (hq : q ∈ [(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl) {i : Nat} (hi : i < q.2) :
    Mine σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, -, hown⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 q hq
  exact ⟨hmap i hi, (hown i hi).1, (hown i hi).2⟩

/-- The slot's 216 bytes. -/
theorem res_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {i : Nat} (hi : i < 216) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  obj_mine (q := (reg m0 .rdi, 216)) hpre (by simp) hi

/-- The compiled program's 128 bytes. -/
theorem cp_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {i : Nat} (hi : i < 128) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) :=
  obj_mine (q := (reg m0 .rsi, 128)) hpre (by simp) hi

/-- A block of the compiled program's. -/
theorem cbl_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {b : HeapBlock}
    (hb : b ∈ cbl) {i : Nat} (hi : i < b.2) : Mine σ0 S m0 (b.1 + BitVec.ofNat 64 i) :=
  obj_mine hpre (List.mem_append_right _ hb) hi

/-- **A GOT slot of the runtime's is the function's to read.** -/
theorem got_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hrt := pre_rt hpre
  obtain ⟨hw, -, hno⟩ := hrt.2.2.2.2.1.1 l hl
  exact ⟨hw.1 i hi, hno i hi, hrt.2.2.2.2.2 l hl i hi⟩

/-- A callee's stack, its RSP `fsz` below the entry's, lies in the function's. -/
theorem scratch_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    {p : BitVec 64} (h : scratchRet d Sc p) : scratchRet m0 S p := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratchRet at h ⊢
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A callee's runtime precondition** at a call from the function: the callee's RSP `fsz`
below the entry's, `Sc + fsz ≤ S`, data memory kept since the entry. -/
theorem rtPre_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {σ : RtState} {d : MachineData}
    (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) : RtPre rt Sc σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1, fun p hp ho => ?_, hrt.got,
    fun l hl i hi hs => (pre_rt hpre).2.2.2.2.2 l hl i hi (scratch_call hpre hS hrsp hs)⟩
  · have hs : scratchRet d Sc (rspOf d - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
      have h2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf d).toNat - Sc :=
        toNat_sub_ofNat (by omega)
      unfold scratchRet
      rw [inRange_iff (by rw [h2]; omega), h2, toNat_add_ofNat _ _ (by rw [h2]; omega), h2]
      omega
    exact hk.getRt (stack_ok hpre (scratch_call hpre hS hrsp hs)).2 (stack_ok hpre (scratch_call hpre hS hrsp hs)).1
  · obtain ⟨hm, hno⟩ := stack_ok hpre (scratch_call hpre hS hrsp hp)
    rcases hrt.2.2 p ho with h | h
    · exact hno h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- **A dirty byte** is on the stack, in `TABLES`' region (region 8), the runtime's at the entry, or
was not data memory then. -/
theorem dirty_cases (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) :
    scratchRet m0 S a ∨ InRange (g 23) 56 a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨⟨hrs, hrs8⟩, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with (h0 | h8) | hborn
  · rw [h0] at hb'
    rw [Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl (frame_stack hpre hS (by omega) (by omega))
  · rw [h8] at hb'
    rw [Cut.regions_get, hrs8] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inr (.inl ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hpre h).elim (fun h => .inr (.inr (.inl h))) .inl
    · exact .inr (.inr (.inr (by unfold Unm; rw [h]; rfl)))

/-- **A byte the function only reads is as at the entry**, off `TABLES`' region. -/
theorem mine_kept (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) (ht : ¬InRange (g 23) 56 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA hc h with h | h | h | h
    · exact ha.2.2 h
    · exact ht h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hpre h
  · exact ha.not_unm h

end

/-! ## The base regions -/

/-- A byte in the `n` bytes from `x` is in no range apart from them. -/
theorem not_inRange_of_apart {x y : BitVec 64} {n m i : Nat} (hx : NoWrap x n) (hy : NoWrap y m)
    (hap : Apart x n y m) (hi : i < n) : ¬InRange y m (x + BitVec.ofNat 64 i) := by
  unfold NoWrap at hx hy
  unfold Apart at hap
  rw [inRange_iff hy, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of an object off the stack is not on it. -/
theorem not_scratch_of_offStack {m : MachineData} {S : Nat} {a : BitVec 64} {n i : Nat}
    (hS : S ≤ (rspOf m).toNat) (hS1 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (h : OffStack m S a n)
    (hi : i < n) : ¬scratchRet m S (a + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hap⟩ := h
  unfold scratchRet
  have hlo := toNat_sub_ofNat (x := rspOf m) hS
  exact not_inRange_of_apart hnw (by unfold NoWrap; rw [hlo]; omega) hap hi

/-- A byte of a region apart from `rs`, by its offset. -/
theorem not_inRegions_of {a : BitVec 64} {n i : Nat} {rs : List (BitVec 64 × Nat)}
    (h : RegionsApart [(a, n)] rs) (hi : i < n) : ¬InRegions rs (a + BitVec.ofNat 64 i) := by
  refine h _ ⟨(a, n), List.mem_singleton_self _, ?_⟩
  show (a + BitVec.ofNat 64 i - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A cut's base ghost of a label region is the label's address. -/
theorem base_ghost {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    [Host] (hA : At2 k m0 fsz Out H c P g st rel) {l : Label} {r j n : Nat}
    (hrs : c.rs[r]? = some (j, n)) (hl : c.labels.lookup l = some r) :
    g j = (Kraken.label! l).toBitVec := by
  have hb : (c.envAt k g st.data).regions[r]? = some (g j, n) := by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, hrs]
    rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels _ _ hl

/-- A byte the function only reads and none of `cbl`'s: the base regions but the frame. -/
def Safe (σ0 : RtState) (S : Nat) (m0 : MachineData) (cbl : List HeapBlock) (a : BitVec 64) :
    Prop :=
  Mine σ0 S m0 a ∧ ¬InRegions cbl a

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- The base regions' facts: `cbl`'s blocks live at the entry, the GOT slots apart from them. -/
theorem cbl_got (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬InRegions cbl (gotAddr l + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ =>
  (pre_rt hpre).2.2.2.2.1.2.1 b (hpre.2.2.2.2.2.2.2.2.2.1 b hb) l hl i hi hin

/-- A byte of the slot or of the compiled program is none of `cbl`'s. -/
theorem obj_not_cbl (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {q : BitVec 64 × Nat}
    (hq : q = (reg m0 .rdi, 216) ∨ q = (reg m0 .rsi, 128)) {i : Nat} (hi : i < q.2) :
    ¬InRegions cbl (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hpw⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  rintro ⟨b, hb, hin⟩
  have hnq : NoWrap q.1 q.2 := hnw q (by rcases hq with rfl | rfl <;> simp)
  have hnb : NoWrap b.1 b.2 := hnw b (by simp [hb])
  have hap : Apart q.1 q.2 b.1 b.2 := by
    simp only [List.cons_append, List.nil_append, List.pairwise_cons] at hpw
    rcases hq with rfl | rfl
    · exact hpw.1 b (by simp [hb])
    · exact hpw.2.1 b hb
  exact not_inRange_of_apart hnq hnb hap hi hin

/-- `TABLES`' bytes. -/
theorem tables_safe (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {i : Nat} (hi : i < 56) :
    Safe σ0 S m0 cbl (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hown, hmem⟩, hoff, -, hap, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ⟨⟨hmem.1 i hi, hown i hi, not_scratch_of_offStack hS0 hS1 hoff hi⟩, fun h => ?_⟩
  refine not_inRegions_of hap hi ?_
  obtain ⟨b, hb, hin⟩ := h
  exact ⟨b, List.mem_append_right _ hb, hin⟩

/-- The bytes of a jump table placed as `ProgramNewPre` places its tables. -/
theorem jtOk_safe (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {t : Label × List Label}
    (ht : JumpTableOk σ0 m0 S (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) t)
    {i : Nat} (hi : i < 4 * t.2.length) :
    Safe σ0 S m0 cbl ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hmap, hap, hown, -⟩ := ht
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ⟨⟨hmap i hi, hown i hi, not_scratch_of_offStack hS0 hS1 hoff hi⟩, fun h => ?_⟩
  refine not_inRegions_of hap hi ?_
  obtain ⟨b, hb, hin⟩ := h
  exact ⟨b, List.mem_cons_of_mem _ (List.mem_append_right _ hb), hin⟩

/-- A jump table's bytes. -/
theorem jt_safe (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {t : Label × List Label}
    (ht : t ∈ jumpTables) {i : Nat} (hi : i < 4 * t.2.length) :
    Safe σ0 S m0 cbl ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
  jtOk_safe hpre (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht) hi

/-- `drop_glue::<CompiledProgram>`'s jump table at the entry. -/
theorem pre_dropJt (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    DropJtOk σ0 m0 S (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A block live at `σ` is off the call's stack**: live at the entry (`StackOffLive`) or handed out
since (`NewFrom`: the runtime's or not data memory at the entry). -/
theorem live_off_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ : RtState}
    (hnf : NewFrom σ0 m0 σ) {b : HeapBlock} (hb : b ∈ σ.live) {i : Nat} (hi : i < b.2) :
    ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  by_cases h0 : b ∈ σ0.live
  · have hnw := ((pre_rt hpre).2.2.1.2.2 b h0).2.1
    unfold scratchRet
    have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
    exact not_inRange_of_apart hnw (by unfold NoWrap; rw [hlo]; omega) (hpre.2.2.2.1 b h0) hi
  · intro hs
    obtain ⟨hm, hno⟩ := stack_ok hpre hs
    rcases hnf b hb h0 i hi with h | h
    · exact hno h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

end

/-! ## `TABLES` across writes -/

/-- The bytes of `F64` words, eight each. -/
theorem ks_length (xs : List LeanVM.Parameters.K) :
    (xs.flatMap LeanVM.Parameters.K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    omega

/-- A word read through bytes that agree. -/
theorem wordOf_eq {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

section
variable [Kraken.Labels]

/-- A word of `TABLES`' 56 bytes, in memory that agrees on them. -/
theorem tables_wordAt {d d' : DataMem}
    (ht : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    {o n v : Nat} (hon : o + n ≤ 56) (h : WordAt d (off (addrOf gPowTablesLabel) o) n v) :
    WordAt d' (off (addrOf gPowTablesLabel) o) n v := by
  have he : ∀ i < n, d'.get? (off (addrOf gPowTablesLabel) o + BitVec.ofNat 64 i) =
      d.get? (off (addrOf gPowTablesLabel) o + BitVec.ofNat 64 i) := fun i hi => by
    simp only [off]
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact ht (o + i) (by omega)
  exact ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, (wordOf_eq he).trans h.2⟩

/-- A `usize` of `TABLES`' 56 bytes, in memory that agrees on them. -/
theorem tables_usizeAt {d d' : DataMem}
    (ht : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    {o v : Nat} (hon : o + 8 ≤ 56) (h : UsizeAt d (off (addrOf gPowTablesLabel) o) v) :
    UsizeAt d' (off (addrOf gPowTablesLabel) o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi => by
    simp only [off]
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact ht (o + i) (by omega)

/-- **`TABLES` in memory, across writes** that miss its 56 bytes and its
buffers (`gPowBlocks`). -/
theorem gPowTablesMem_frame {Live : BitVec 64 × Nat → Prop} {d d' : DataMem}
    (h : GPowTablesMem Live d)
    (ht : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ gPowBlocks d, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    GPowTablesMem Live d' := by
  unfold GPowTablesMem at h ⊢
  obtain ⟨hmap, hnw, hal, hst⟩ := h
  refine ⟨fun i hi => by rw [ht i hi]; exact hmap i hi, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hk2⟩
  · exact .inl (tables_wordAt ht (o := 48) (by omega) h3)
  · refine .inr ⟨tables_wordAt ht (o := 48) (by omega) h0, fun j hj => ?_⟩
    obtain ⟨buf, cap, hc, hp, hl, hcap, hlive, hks⟩ := hk2 j hj
    have hmem : (buf, 8 * cap) ∈ gPowBlocks d := by
      have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := h0.2
      have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
      have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
      simp only [gPowBlocks, hw0, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨j, hj, by rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    refine ⟨buf, cap, tables_usizeAt ht (by omega) hc, tables_usizeAt ht (by omega) hp,
      tables_usizeAt ht (by omega) hl, hcap, hlive, hks.1, fun i hi => ?_⟩
    have hlen := ks_length ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * j) * i))
    simp only [List.length_map, List.length_range] at hlen
    rw [hb _ hmem i (show i < 8 * cap by omega)]
    exact hks.2 i hi

/-- **`TABLES` across writes** that miss its 56 bytes and its buffers. -/
theorem gPowTablesAt_frame {σ : RtState} {d d' : DataMem} (h : GPowTablesAt σ d)
    (ht : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ gPowBlocks d, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    GPowTablesAt σ d' :=
  ⟨h.1, gPowTablesMem_frame h.2 ht hb⟩

/-- `TABLES`' buffers, read through its 56 bytes. -/
theorem gPowBlocks_frame {d d' : DataMem}
    (ht : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)) :
    gPowBlocks d' = gPowBlocks d := by
  have he : ∀ o n, o + n ≤ 56 → wordOf d' (off (addrOf gPowTablesLabel) o) n =
      wordOf d (off (addrOf gPowTablesLabel) o) n := fun o n hon => wordOf_eq fun i hi => by
    simp only [off]
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact ht (o + i) (by omega)
  dsimp only [gPowBlocks]
  simp only [show wordOf d' (addrOf gPowTablesLabel + 48#64) 4 =
    wordOf d (addrOf gPowTablesLabel + 48#64) 4 from he 48 4 (by omega)]
  split
  · apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    rw [show wordOf d' (off (addrOf gPowTablesLabel) (24 * j + 8)) 8 =
        wordOf d (off (addrOf gPowTablesLabel) (24 * j + 8)) 8 from he (24 * j + 8) 8 (by omega),
      show wordOf d' (off (addrOf gPowTablesLabel) (24 * j)) 8 =
        wordOf d (off (addrOf gPowTablesLabel) (24 * j)) 8 from he (24 * j) 8 (by omega)]
  · rfl

/-- `TABLES` across two calls in turn. -/
theorem _root_.ProverX64V3Clmul.Shim.ProgramNew.TabSince.trans {d0 d1 d2 : DataMem} (h : TabSince d0 d1) (h' : TabSince d1 d2) :
    TabSince d0 d2 := by
  have hw : ∀ {d d' : DataMem} {v : Nat}, (∀ i < 56, d'.get? (tablesRegion.1 + BitVec.ofNat 64 i) =
      d.get? (tablesRegion.1 + BitVec.ofNat 64 i)) → WordAt d (tablesRegion.1 + 48#64) 4 v →
      WordAt d' (tablesRegion.1 + 48#64) 4 v := fun {d d' v} hs hv => by
    have he : ∀ i < 4, d'.get? (tablesRegion.1 + 48#64 + BitVec.ofNat 64 i) =
        d.get? (tablesRegion.1 + 48#64 + BitVec.ofNat 64 i) := fun i hi => by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Model.End.Repr.addr_add]
      exact hs _ (by omega)
    exact ⟨fun i hi => by rw [he i hi]; exact hv.1 i hi, (wordOf_eq he).trans hv.2⟩
  rcases h with h | ⟨h3, h0⟩ <;> rcases h' with h' | ⟨h3', h0'⟩
  · exact .inl fun i hi => (h' i hi).trans (h i hi)
  · exact .inr ⟨hw (fun i hi => (h i hi).symm) h3', h0'⟩
  · exact .inr ⟨h3, hw h' h0⟩
  · exact .inr ⟨h3, h0'⟩

/-- `TabFrom` in memory that keeps `TABLES`' 56 bytes. -/
theorem _root_.ProverX64V3Clmul.Shim.ProgramNew.TabFrom.same {Tb : Prop} {σ0 : RtState} {m0 : MachineData} {d d' : DataMem}
    (h : TabFrom Tb σ0 m0 d)
    (hs : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)) :
    TabFrom Tb σ0 m0 d' := by
  have hgb := gPowBlocks_frame hs
  exact ⟨fun ht => by rw [hgb]; exact h.1 ht, by rw [hgb]; exact h.2.1, h.2.2.trans (.inl hs)⟩

end


/-- `TABLES`' buffers are live. -/
theorem gPowBlocks_live [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d)
    {t : HeapBlock} (ht : t ∈ gPowBlocks d) : t ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := h
  unfold gPowBlocks at ht
  dsimp only at ht
  split at ht
  · rename_i h0
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj2 := List.mem_range.mp hj
    rcases hst with h3 | ⟨-, hk2⟩
    · rw [h3.2] at h0
      cases h0
    · obtain ⟨buf, cap, hc, hp, -, -, hlive, -⟩ := hk2 j hj2
      have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
      have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
      simp only [off] at hwp hwc
      rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hlive
  · cases ht

/-- Two distinct members of a list of pairwise apart blocks are apart. -/
theorem pairwise_apart {l : List HeapBlock} (h : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    {a b : HeapBlock} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.symm (h.1 a ha')
      · exact ih h.2 ha' hb'

/-- **The function's blocks are apart from `TABLES`' buffers**: both live, distinct. -/
theorem nb_tables_apart [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 d : MachineData}
    {nb : List HeapBlock} (h : RtIn Tb rt σ0 m0 nb d) :
    ∀ b ∈ nb, ∀ t ∈ gPowBlocks d.dmem, Apart b.1 b.2 t.1 t.2 := by
  obtain ⟨-, σ, hrt, htab, -, -, how, -, hnt, -⟩ := h
  intro b hb t ht
  have hbl := (how.2 b hb).2.1
  have htl := gPowBlocks_live htab ht
  have hne : b ≠ t := fun he => hnt b hb (he ▸ ht)
  exact pairwise_apart hrt.2.1.1.2.1 hbl htl hne

/-! ## The runtime along the function -/

/-- **The hole across writes** outside `R`, each byte of `R` data memory at the entry or now. -/
theorem _root_.ProverAsm.Runtime.HoleKept.write {m0 d d' : MachineData} (h : HoleKept m0 d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → (m0.dmem.get? a).isSome ∨ (d.dmem.get? a).isSome) : HoleKept m0 d' :=
  fun p hp hn => by
    have hnd := h p hp hn
    rw [hs p fun hr => (hR p hr).elim
      (fun h1 => by rw [Option.isNone_iff_eq_none.mp hn] at h1; cases h1)
      (fun h1 => by rw [Option.isNone_iff_eq_none.mp hnd] at h1; cases h1)]
    exact hnd

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 d d' : MachineData}
  {nb : List HeapBlock}

/-- **`RtIn` across writes** outside `R`, keeping data memory, where each byte of `R` is the
function's (neither the runtime's at the entry nor unmapped then) or in one of its blocks `nb`, and
`R` holds no byte of the GOT slots, of `TABLES` or of its buffers (`nb_tables_apart` for `nb`'s). -/
theorem RtIn.frame (h : RtIn Tb rt σ0 m0 nb d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → (¬σ0.own a ∧ ¬Unm m0 a) ∨ InRegions nb a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i))
    (ht : ∀ i < 56, ¬R (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ gPowBlocks d.dmem, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) :
    RtIn Tb rt σ0 m0 nb d' := by
  obtain ⟨hdf0, σ, hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hR' : ∀ a, R a → ¬σ.own a := fun a hr ho => by
    rcases hR a hr with h | ⟨b, hb, hin⟩
    · exact (hrt.2.2 a ho).elim h.1 h.2
    · have hnw := (hrt.2.1.1.2.2 b (how.2 b hb).2.1).2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := a) (n := b.2) hin.1 hin.2
      exact hrt.2.1.1.1 b (how.2 b hb).2.1 i hi ho
  have hsame : ∀ i < 56, d'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => hs _ (ht i hi)
  refine ⟨hdf.trans hdf0, σ, hrt.frame hs hk hR' hg, ?_, hkl, ?_, how, hnf, ?_, ?_, ?_⟩
  · exact gPowTablesAt_frame htab hsame fun b hb' i hi => hs _ (hb b hb' i hi)
  · intro b hb hb0
    rcases hnl b hb hb0 with h | h
    · exact .inl h
    · exact .inr (by rw [gPowBlocks_frame hsame]; exact h)
  · intro b hb
    rw [gPowBlocks_frame hsame]
    exact hnt b hb
  · exact htf.same hsame
  · -- a byte of `R` was data memory at the entry, or is in a block of `nb`, live
    intro p hp hn
    have hnd := hhk p hp hn
    have hnr : ¬R p := fun hr => by
      rcases hR p hr with h | ⟨b, hb, hin⟩
      · exact h.2 hn
      · have hl := (how.2 b hb).2.1
        have hnw := (hrt.2.1.1.2.2 b hl).2.1
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at hin
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2) hin.1 hin.2
        have := (hrt.2.1.1.2.2 b hl).1 i hi
        rw [Option.isNone_iff_eq_none.mp hnd] at this
        cases this
    rw [hs p hnr]
    exact hnd

/-- **`TabFrom` across a call** that keeps every block live (from `σ0` to `σ`) and whose `TABLES`'
buffers are its buffers before or blocks not live at the call (`GPowPost`'s), `TABLES` built after it
where `Tb` holds. -/
theorem TabFrom.step {Tb Tb' : Prop} {σ : RtState} {d1 d2 : DataMem} (h : TabFrom Tb' σ0 m0 d1)
    (hk : KeepsLive σ0 σ) (hs : ∀ b ∈ gPowBlocks d2, b ∈ gPowBlocks d1 ∨ b ∉ σ.live)
    (hb : Tb → gPowBlocks d2 ≠ []) (hw : TabSince d1 d2) : TabFrom Tb σ0 m0 d2 :=
  ⟨hb, fun b hb => (hs b hb).elim (h.2.1 b) fun hn => .inr fun h0 => hn (hk b h0), h.2.2.trans hw⟩

/-- `TabFrom` where `TABLES` need not be built. -/
theorem TabFrom.weaken {Tb Tb' : Prop} {d : DataMem} (h : TabFrom Tb σ0 m0 d) (hT : Tb' → Tb) : TabFrom Tb' σ0 m0 d :=
  ⟨fun ht => h.1 (hT ht), h.2⟩

/-- `RtIn` where `TABLES` need not be built. -/
theorem RtIn.weaken {Tb Tb' : Prop} (h : RtIn Tb rt σ0 m0 nb d) (hT : Tb' → Tb) : RtIn Tb' rt σ0 m0 nb d := by
  obtain ⟨h0, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h0, σ, h1, h2, h3, h4, h5, h6, h7, h8.weaken hT, h9⟩

/-- `RtIn` where `TABLES` is known built, by its buffers. -/
theorem RtIn.built {Tb Tb' : Prop} (h : RtIn Tb rt σ0 m0 nb d) (hb : gPowBlocks d.dmem ≠ []) : RtIn Tb' rt σ0 m0 nb d := by
  obtain ⟨h0, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h0, σ, h1, h2, h3, h4, h5, h6, h7, ⟨fun _ => hb, h8.2⟩, h9⟩

/-- `TABLES`' `Once` word holds `0`: it has buffers. -/
theorem gPowBlocks_ne_nil {d : DataMem} (h : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) : gPowBlocks d ≠ [] := by
  unfold gPowBlocks
  dsimp only
  rw [ite_eq_left h.2]
  simp

/-- **`TABLES` built**: with buffers, its `Once` word holds `0`. -/
theorem built_of_blocks {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d) (hb : gPowBlocks d ≠ []) :
    WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 := by
  obtain ⟨-, -, -, -, h3 | ⟨h0, -⟩⟩ := h
  · refine absurd ?_ hb
    unfold gPowBlocks
    dsimp only
    rw [ite_eq_right (by rw [h3.2]; decide)]
  · exact h0

end

end

end ProverX64V3Clmul.Shim.ProgramNew
