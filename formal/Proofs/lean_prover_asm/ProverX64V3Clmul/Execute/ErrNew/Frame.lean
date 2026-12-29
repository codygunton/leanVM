module

public import ProverX64V3Clmul.Execute.ErrNew.Cuts
public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.FinishGrow
public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Execute.SegWalk.ErrIn
public import ProverX64V3Clmul.Execute.SegWalk.SitesMapped
public import ProverX64V3Clmul.Execute.LoopEnvDef
public import ProverX64V3Clmul.Execute.Ends.BasicPart
public import ProverAsm.Runtime.Hole

/-!
# `ExecError::new`'s memory (x86-64)

The facts every cut of `ExecError::new` (`Cuts.lean`) shares, from its precondition `ErrNewPre`
with `S` bytes of stack: the function's outer memory (`Out`: the runtime's at the entry and the
stack below the frame), the regions every cut starts with (`frameRs`: the frame, the fault, the
GOT slots of `malloc` and `memcpy`), the bytes the function only reads (`RoByte`: data memory,
none of the runtime's, off the stack), the entry (`entry_at`), a new read-only region at an edge
(`fresh_ro`), the runtime across the function (`RtAt`) and the hole across a write
(`holeKept_step`).
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.SegWalk
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off)

public section

/-! ## The function's memory -/

section
variable [Kraken.Labels]

/-- The function's outer memory: the runtime's at the entry, the stack below the frame. -/
@[expose] def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 144) a

/-- **The precondition under the run `E`**: `ExecErrorNewSpec`'s, and the run's bytes that the function takes. -/
structure Pre (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  pre : ErrNewPre rt S σ0 m0
  acc : ErrIn E σ0 S m0

/-- A byte the function only reads: data memory at the entry, none of the runtime's, off the stack
and the return address, and the run's to read. -/
@[expose] def RoByte (E : RunCfg) (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ∀ d, E.Rd d a

/-- The regions every cut starts with: the frame (the 144 bytes below the entry's RSP and the
return address), the fault, the GOT slots of `malloc` and `memcpy`. -/
@[expose] def frameRs (m0 : MachineData) : List Region :=
  [(rspOf m0 - BitVec.ofNat 64 144, 152), (reg m0 .rcx, 72), (gotAddr "malloc", 8),
    (gotAddr "memcpy", 8)]

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots and the threads (`RtTail`), its memory what it owned at the entry or what was not data
memory then; the hole as at the entry (`HoleKept`). -/
@[expose] def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧
    (∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) ∧ HoleKept m0 d

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

end

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- A read byte is not outer memory. -/
theorem RoByte.not_out {a : BitVec 64} (h : RoByte E σ0 S m0 a) : ¬Out σ0 S m0 a :=
  fun ho ↦ ho.elim h.2.1 fun hr ↦ h.2.2.1 (Nat.lt_of_lt_of_le hr (by omega))

omit [Host] in
/-- The stack and the return address, by their addresses. -/
theorem scratchRet_iff (h : StackOk m0 S) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have h1 := h.1
  have h2 := h.2.1
  unfold scratchRet
  rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub h1]; omega), rsp_sub h1]
  constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨by omega, by omega⟩

omit [Host] in
/-- The stack below the frame, by its addresses. -/
theorem out_iff (h : StackOk m0 S) (hS : 144 ≤ S) {a : BitVec 64} :
    Out σ0 S m0 a ↔ σ0.own a ∨ ((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 144) := by
  have h1 := h.1
  have h2 := h.2.1
  unfold Out
  rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub h1]; omega), rsp_sub h1]
  constructor <;> rintro (h3 | ⟨h3, h4⟩)
  · exact .inl h3
  · exact .inr ⟨by omega, by omega⟩
  · exact .inl h3
  · exact .inr ⟨by omega, by omega⟩

omit [Host] in
/-- The frame's base. -/
theorem frameBase_toNat (h : StackOk m0 S) (hS : 144 ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 144).toNat = (rspOf m0).toNat - 144 :=
  rsp_sub (by have := h.1; omega)

/-- **A byte of the frame**: data memory, on the stack, none of the runtime's, not outer memory. -/
theorem frame_byte (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {i : Nat} (hi : i < 152) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i)).isSome ∧
      scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i) ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i) ∧
      ¬Out σ0 S m0 (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i) := by
  have hst := hpre.pre.1.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hb := frameBase_toNat hst hS
  have ht : (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 144 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  have hscr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i) := by
    rw [scratchRet_iff hst, ht]; omega
  have hown := hpre.pre.1.2.2.2.1 _ hscr
  refine ⟨?_, hscr, hown, fun ho ↦ ?_⟩
  · have := hst.2.2 (S - 144 + i) (by omega)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 144 + i) =
        rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub h1]; omega), rsp_sub h1, ht]
      omega
    rwa [he] at this
  · rcases (out_iff hst hS).mp ho with ho | ⟨_, ho⟩
    · exact hown ho
    · rw [ht] at ho; omega

/-- **Bytes off the stack are apart from the frame.** -/
theorem frame_apart (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (rspOf m0 - BitVec.ofNat 64 144) 152 b n := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by omega) hn hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h3 h4
  obtain ⟨j, hj, hj'⟩ := addr_of_range h1 h2
  exact hb i hi (hj' ▸ (frame_byte hpre hS hj).2.1)

/-- **A read range is apart from the frame.** -/
theorem frame_apart_ro (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : ∀ i < n, RoByte E σ0 S m0 (b + BitVec.ofNat 64 i)) :
    Apart (rspOf m0 - BitVec.ofNat 64 144) 152 b n :=
  frame_apart hpre hS hn fun i hi ↦ (hb i hi).2.2.1

omit [Host] in
/-- A range off the stack, byte by byte. -/
theorem not_scr_of_apart (h : StackOk m0 S) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) {i : Nat} (hi : i < n) :
    ¬scratchRet m0 S (a + BitVec.ofNat 64 i) := by
  have h1 := h.1
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub h1] at hap
  rw [scratchRet_iff h, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A constant's bytes are read bytes.** -/
theorem ConstArea.roByte {a : BitVec 64} {n : Nat} (hm : Mapped m0.dmem a n)
    (hc : Hints.ConstArea σ0 m0 S a n) (h : StackOk m0 S) (hr : Reads E (InRange a n)) {i : Nat} (hi : i < n) :
    RoByte E σ0 S m0 (a + BitVec.ofNat 64 i) :=
  ⟨hm i hi, hc.2.2 i hi, not_scr_of_apart h hc.1 hc.2.1 hi, fun d ↦ hr d _ (ProverX64V3Clmul.Hints.inRange_off0 hi)⟩

/-- **The fault's bytes are read bytes.** -/
theorem fault_ro (hpre : Pre E rt S σ0 m0) {i : Nat} (hi : i < 72) :
    RoByte E σ0 S m0 (reg m0 .rcx + BitVec.ofNat 64 i) :=
  ConstArea.roByte hpre.pre.2.2.2.2.1 hpre.pre.2.2.2.2.2.1 hpre.pre.1.1 hpre.acc.fault hi

omit [Host] in
/-- The GOT slots `ExecError::new` calls through are the runtime's. -/
theorem syms_sub : syms.Sublist runtimeSyms := by decide

/-- **The GOT slots of `malloc` and `memcpy`**, as the loader's, and their bytes read bytes. -/
theorem got (hE : E.Ok) (hpre : Pre E rt S σ0 m0) :
    GotAt m0 S [] syms ∧ ∀ l ∈ syms, ∀ i < 8, RoByte E σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hga, hown⟩ := hpre.pre.1.gotAt syms_sub (areas := []) fun x hx ↦ by cases hx
  exact ⟨hga, fun l hl i hi ↦ ⟨GotAt.mapped hga hl i hi, hown l hl i hi,
    hpre.pre.1.2.2.2.2.2 l (syms_sub.subset hl) i hi,
    fun d ↦ hE.got d l (syms_sub.subset hl) (by revert l; decide) _ (ProverX64V3Clmul.Hints.inRange_off0 hi)⟩⟩

/-- **The sites' bytes are read bytes.** -/
theorem sites_ro (hpre : Pre E rt S σ0 m0) {q : BitVec 64}
    (hq : sitesFoot m0.dmem (reg m0 .rsi) q) : RoByte E σ0 S m0 q :=
  ⟨SitesAt.foot_mapped hpre.pre.2.2.2.2.2.2.2.1 hq, (hpre.pre.2.2.2.2.2.2.2.2.1 q hq).1,
    (hpre.pre.2.2.2.2.2.2.2.2.1 q hq).2, fun d ↦ hpre.acc.sites d q hq⟩

/-! ## The regions -/

/-- **The frame's regions are well formed**, the frame apart from the others, which are read
only. -/
theorem frameRs_facts (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬Out σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
    ∀ x ∈ (frameRs m0).drop 1, Apart (rspOf m0 - BitVec.ofNat 64 144) 152 x.1 x.2 := by
  have hst := hpre.pre.1.1
  have hb := frameBase_toNat hst hS
  obtain ⟨hga, hgro⟩ := got hE hpre
  have hfa : ∀ i < 72, RoByte E σ0 S m0 (reg m0 .rcx + BitVec.ofNat 64 i) := fun i hi ↦ fault_ro hpre hi
  have hgm : ∀ i < 8, RoByte E σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) :=
    hgro "malloc" (by decide)
  have hgc : ∀ i < 8, RoByte E σ0 S m0 (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
    hgro "memcpy" (by decide)
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hb]; have := hst.1; have := hst.2.1; omega,
        fun i hi ↦ ⟨(frame_byte hpre hS hi).1, (frame_byte hpre hS hi).2.2.2⟩⟩,
      ⟨hpre.pre.2.2.2.2.2.1.1, fun i hi ↦ ⟨(hfa i hi).1, (hfa i hi).not_out⟩⟩,
      ⟨(hga.1 "malloc" (by decide)).2.1, fun i hi ↦ ⟨(hgm i hi).1, (hgm i hi).not_out⟩⟩,
      ⟨(hga.1 "memcpy" (by decide)).2.1, fun i hi ↦ ⟨(hgc i hi).1, (hgc i hi).not_out⟩⟩⟩
  · simp only [frameRs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    exact ⟨frame_apart_ro hpre hS (by omega) hfa, frame_apart_ro hpre hS (by omega) hgm,
      frame_apart_ro hpre hS (by omega) hgc⟩

/-- **An environment over the frame's regions and read-only regions `more`** is well formed: the
frame is region 0, the only writable one, and apart from the others. -/
theorem wf_of (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {env : Env} {more : List Region}
    (he : env.regions = frameRs m0 ++ more) (hro : ∀ r < 4 + more.length, r ≠ 0 → r ∈ env.roRegions)
    (hk : KeptRel (rtRel σ0.own) m0.dmem env.mem0)
    (hmore : ∀ x ∈ more, NoWrap x.1 x.2 ∧ Mapped env.mem0 x.1 x.2 ∧
      Apart (rspOf m0 - BitVec.ofNat 64 144) 152 x.1 x.2) :
    env.WFRo := by
  obtain ⟨hf, hap⟩ := frameRs_facts hE hpre hS
  have hall : ∀ x ∈ env.regions, NoWrap x.1 x.2 ∧ Mapped env.mem0 x.1 x.2 := by
    rw [he]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(hf x hx).1, fun i hi ↦ hk.getRt (fun h ↦ ((hf x hx).2 i hi).2 (.inl h)) ((hf x hx).2 i hi).1⟩
    · exact ⟨(hmore x hx).1, (hmore x hx).2.1⟩
  refine ⟨fun r b n h ↦ (hall _ (List.mem_of_getElem? h)).1, fun r b n h ↦
    (hall _ (List.mem_of_getElem? h)).2, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  have hlt : r < 4 + more.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [he, List.length_append] at this
    simpa [frameRs, Nat.add_comm] using this
  have hr0 : r = 0 := Classical.byContradiction fun hc ↦ hr (hro r hlt hc)
  subst hr0
  rw [he] at h h'
  simp only [frameRs, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hx' : (b', n') ∈ (frameRs m0 ++ more).drop 1 := by
    rcases r' with _ | r'
    · exact absurd rfl hne
    · rw [List.mem_iff_getElem?]
      exact ⟨r', by rw [List.getElem?_drop]; simpa [Nat.add_comm] using h'⟩
  have hx'' : (b', n') ∈ (frameRs m0).drop 1 ∨ (b', n') ∈ more := by
    rw [show (frameRs m0 ++ more).drop 1 = (frameRs m0).drop 1 ++ more from rfl] at hx'
    exact List.mem_append.mp hx'
  rcases hx'' with hx'' | hx''
  · exact hap _ hx''
  · exact (hmore _ hx'').2.2

omit [Host] in
/-- Two ranges apart, the other way round. -/
theorem apart_comm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at *; omega

/-- **A new read-only region at an edge**, the last of `B`'s, whose bytes the function reads:
data memory in `d`, not wrapping, apart from the frame (the only writable region), not outer
memory. -/
theorem fresh_ro (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} {pre : List Region} {b : BitVec 64} {n : Nat}
    (hreg : B.regions g' = frameRs m0 ++ pre ++ [(b, n)])
    (hro : ∀ r < 5 + pre.length, r ≠ 0 → r ∈ B.ro) (hborn : B.born = [])
    (hmap : Mapped d.dmem b n) (hnw : NoWrap b n) (hn : 0 < n)
    (hb : ∀ i < n, RoByte E σ0 S m0 (b + BitVec.ofNat 64 i)) :
    Fresh2 m0 d (Out σ0 S m0) B g' (4 + pre.length) := by
  have h4 : (frameRs m0).length = 4 := rfl
  have hlen : (B.regions g').length = 4 + pre.length + 1 := by
    rw [hreg]; simp only [List.length_append, h4, List.length_singleton]
  intro r hr b' n' hb'
  have hr' : r = 4 + pre.length := by
    have := (List.getElem?_eq_some_iff.mp hb').1
    omega
  subst hr'
  have hlast : (B.regions g')[4 + pre.length]? = some (b, n) := by
    rw [hreg, List.getElem?_append_right (by simp only [List.length_append, h4]; omega)]
    simp only [List.length_append, h4, Nat.sub_self, List.getElem?_cons_zero]
  rw [hlast, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨hmap, hnw, fun r2 b2 n2 hne h2 hro2 ↦ ?_, fun _ i hi ↦ (hb i hi).not_out,
    fun h ↦ by rw [hborn] at h; cases h⟩
  have hr2 : r2 = 0 := by
    rcases hro2 with h | h
    · exact absurd (hro _ (by omega) (by omega)) h
    · have := (List.getElem?_eq_some_iff.mp h2).1
      exact Classical.byContradiction fun hc ↦ h (hro r2 (by omega) hc)
  subst hr2
  rw [hreg] at h2
  simp only [frameRs, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact apart_comm (frame_apart_ro hpre hS hn hb)

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz (gotLabs syms)

/-- The entry's ghost of `malloc`'s slot. -/
theorem g0_18 (m0 : MachineData) : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl

/-- The entry's ghost of `memcpy`'s slot. -/
theorem g0_19 (m0 : MachineData) : g0 m0 19 = gotAddr "memcpy" := by
  unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 152), (g0 m0 2, 72), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 := g0_18 m0
  have h19 := g0_19 m0
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 144 := by
    unfold g0 entryG; rw [dite_eq_right (by decide)]; rfl
  have h2 : g0 m0 2 = reg m0 .rcx := by
    unfold g0 entryG; rw [dite_eq_right (by decide)]; exact fixedG_reg m0 fsz .rcx
  rw [h17, h2, h18, h19]
  rfl

end

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A walk's writes into the frame's first `152` bytes are on the stack. -/
theorem inLim_frame {env : Env} (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 152) {a : BitVec 64}
    (ha : InLim env lim a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hst := hpre.pre.1.1
  have hb0 := frameBase_toNat hst hS
  rw [scratchRet_iff hst]
  have := hst.1
  omega

/-- **Before any call**: the direction flag clear, the runtime's invariant and GOT slots at the
entry's state, the hole as at the entry `m0` (`HoleKept`). -/
@[expose] def P0 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ0 d.dmem ∧ GotSlots σ0 d.dmem ∧ HoleKept m0 d

omit [Host] in
/-- **The hole across a write** to bytes that were data memory at the entry `m0` or before the
write. -/
theorem holeKept_step {m0 d d' : MachineData} {W : BitVec 64 → Prop} (h : HoleKept m0 d)
    (hso : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → (m0.dmem.get? a).isSome ∨ (d.dmem.get? a).isSome) : HoleKept m0 d' :=
  fun p hp hn ↦ by
    have hd := h p hp hn
    rw [hso p fun hw ↦ by
      rcases hW p hw with h' | h'
      · rw [Option.isNone_iff_eq_none.mp hn] at h'; cases h'
      · rw [Option.isNone_iff_eq_none.mp hd] at h'; cases h']
    exact hd

/-- **`P0` across a walk** that writes only into the frame. -/
theorem P0.step {env : Env} {S' : SState} {d d' : MachineData} {g g' : Nat → BitVec 64}
    (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) (hP : P0 rt σ0 m0 g d)
    (hm : Match env S' d') (hwf : env.WFRo) (henv : env.mem0 = d.dmem) (hdf : env.df = d.df)
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 152) : P0 rt σ0 m0 g' d' := by
  have hso := hm.sameOutside_within hwf hw
  rw [henv] at hso
  refine ⟨hm.df.trans (hdf.trans hP.1), rt.inv_frame σ0 _ _ hP.2.1 fun a ha ↦
    hso a fun h ↦ hpre.pre.1.2.2.2.1 a (inLim_frame hpre hS h0 hlim h) ha,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hP.2.2.1 hso fun l hl i hi h ↦
      hpre.pre.1.2.2.2.2.2 l hl i hi (inLim_frame hpre hS h0 hlim h),
    holeKept_step hP.2.2.2 hso fun a h ↦
      .inl (hpre.pre.1.1.2.2.isSome_of_inRange (inLim_frame hpre hS h0 hlim h))⟩

end

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The run's bytes -/

/-- **A cut's own regions `more`** (from region 4 on), the cut's read-only regions `ro`, are the run's bytes in `d`. -/
@[expose] def MoreIn (E : RunCfg) (d : DataMem) (ro : List Nat) (more : List Region) : Prop :=
  ∀ (j : Nat) (x : Region), more[j]? = some x → ∀ i < x.2, E.Rd d (x.1 + BitVec.ofNat 64 i) ∧
    (4 + j ∉ ro → E.Wr d (x.1 + BitVec.ofNat 64 i))

omit [Host] in
theorem more0 {d : DataMem} {ro : List Nat} : MoreIn E d ro [] := fun _ _ h ↦ by simp at h

omit [Host] in
/-- One read-only region. -/
theorem more1 {d : DataMem} {ro : List Nat} {b : BitVec 64} {n : Nat} (h4 : 4 ∈ ro)
    (h : ∀ i < n, RoByte E σ0 S m0 (b + BitVec.ofNat 64 i)) : MoreIn E d ro [(b, n)] := fun j x hx i hi ↦ by
  match j, hx with
  | 0, hx => cases hx; exact ⟨(h i hi).2.2.2 d, fun hn ↦ absurd h4 hn⟩

omit [Host] in
/-- Two. -/
theorem more2 {d : DataMem} {ro : List Nat} {b b' : BitVec 64} {n n' : Nat} (h4 : 4 ∈ ro) (h5 : 5 ∈ ro)
    (h : ∀ i < n, RoByte E σ0 S m0 (b + BitVec.ofNat 64 i)) (h' : ∀ i < n', RoByte E σ0 S m0 (b' + BitVec.ofNat 64 i)) :
    MoreIn E d ro [(b, n), (b', n')] := fun j x hx i hi ↦ by
  match j, hx with
  | 0, hx => cases hx; exact ⟨(h i hi).2.2.2 d, fun hn ↦ absurd h4 hn⟩
  | 1, hx => cases hx; exact ⟨(h' i hi).2.2.2 d, fun hn ↦ absurd h5 hn⟩

/-- **A cut's regions are the run's bytes**: the frame on its stack, the fault, the GOT slots, and the cut's own. -/
theorem cut_in (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {c : Cut} {g : Nat → BitVec 64} {more : List Region}
    (hreg : c.regions g = frameRs m0 ++ more) (h1 : 1 ∈ c.ro) (h2 : 2 ∈ c.ro) (h3 : 3 ∈ c.ro) (d : DataMem)
    (hmore : MoreIn E d c.ro more) : c.In (E.Rd d) (E.Wr d) g := by
  intro r b n hb i hi
  rw [hreg] at hb
  match r, hb with
  | 0, hb =>
    cases hb
    have := hE.stk d _ (hpre.acc.stk _ (frame_byte hpre hS hi).2.1)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1, hb => cases hb; exact ⟨(fault_ro hpre hi).2.2.2 d, fun hn ↦ absurd h1 hn⟩
  | 2, hb => cases hb; exact ⟨((got hE hpre).2 "malloc" (by decide) i hi).2.2.2 d, fun hn ↦ absurd h2 hn⟩
  | 3, hb => cases hb; exact ⟨((got hE hpre).2 "memcpy" (by decide) i hi).2.2.2 d, fun hn ↦ absurd h3 hn⟩
  | r + 4, hb => rw [show r + 4 = 4 + r by omega]; exact hmore r _ hb i hi

/-- **The entry.** -/
theorem entry_at {k : Nat} (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) :
    At2 k m0 fsz (Out σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  have he : ((Cut2.entry fsz [(2, 72)] (gotLabs syms) (gotWords 1 syms) 0 [1, 2, 3]).envAt k
      (entryG m0 fsz (gotLabs syms)) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨hf, -⟩ := frameRs_facts hE hpre hS
  have hga := (got hE hpre).1
  refine At2.toRel (At2.entry2 (rest := [(2, 72)]) (labs := gotLabs syms) (lw := gotWords 1 syms) (ret := 0)
    (ro := [1, 2, 3])
    (wf_of hE hpre hS (more := []) (by rw [he, List.append_nil]) (fun r hr _ ↦ by
      show r ∈ [1, 2, 3]
      simp only [List.length_nil, Nat.add_zero] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega) (Kept.refl _).toRel
      (fun x hx ↦ by cases hx))
    (fun w hw i hi ↦ ?_)
    (fun r b n hr i hi ↦ by
      rw [show (Cut2.entry fsz [(2, 72)] (gotLabs syms) (gotWords 1 syms) 0 [1, 2, 3]).regions
        (entryG m0 fsz (gotLabs syms)) = frameRs m0 from entry_regions m0] at hr
      exact ((hf _ (List.mem_of_getElem? hr)).2 i hi).2)
    hpre.pre.2.1)
  simp only [gotWords, List.mem_mapIdx] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj' : j < (gotLabs syms).length := by simpa [gotLabs] using hj
  have hb := entry_label_base (fsz := fsz) (rest := [(2, 72)]) (labs := gotLabs syms)
    (lw := gotWords 1 syms) (ret := 0) (ro := [1, 2, 3]) (bd := []) (m0 := m0) (k := k) hj'
  show m0.dmem.get? (((Cut2.entry fsz [(2, 72)] (gotLabs syms) (gotWords 1 syms) 0
    [1, 2, 3]).envAt k (entryG m0 fsz (gotLabs syms)) m0).base (1 + [(2, 72)].length + j) +
    BitVec.ofNat 64 (0 + i)) = _
  rw [hb]
  simp only [Nat.zero_add, gotLabs, List.getElem_map]
  exact hga.byte (List.getElem_mem hj) (by simpa using hi)

/-- **The GOT slots' ghosts** at a cut inside the function: their labels' addresses. -/
theorem mk_slots {k : Nat} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {i : Nat} {more : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} {ret : Nat}
    {ro : List Nat} {r14 : Sym}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H (mk i more regs words al ret ro r14) P g st rel) :
    g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" := by
  have h18 := hA.m.labels (gotLabel "malloc") 2 rfl
  have h19 := hA.m.labels (gotLabel "memcpy") 3 rfl
  have hb2 : ((mk i more regs words al ret ro r14).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mk i more regs words al ret ro r14).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mk i more regs words al ret ro r14).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mk i more regs words al ret ro r14).envAt k g st.data) (b := g 19) (n := 8) rfl
  exact ⟨hb2 ▸ h18, hb3 ▸ h19⟩

/-- **The regions of a cut inside the function** are `frameRs`, then its own: the frame and the
fault at the ghosts the entry fixed, the slots at their labels. -/
theorem mk_regions {k : Nat} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {i : Nat} {more : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} {ret : Nat}
    {ro : List Nat} {r14 : Sym}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H (mk i more regs words al ret ro r14) P g st rel) :
    (mk i more regs words al ret ro r14).regions g = frameRs m0 ++ more.map fun q ↦ (g q.1, q.2) := by
  obtain ⟨h18, h19⟩ := mk_slots hA
  show [(g 17, 152), (g 2, 72), (g 18, 8), (g 19, 8)] ++ more.map _ = _
  rw [hA.fixed.base_eq, show g 2 = reg m0 .rcx from hA.fixed.regs .rcx, h18, h19]
  rfl

end

end

end ProverX64V3Clmul.Execute.ErrNew
