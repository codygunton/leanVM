module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Repr
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Cuts
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# `Program::new`'s failures (P9): the facts

- `OutE`: the failure paths' outer memory once `drop_glue::<CompiledProgram>` may have run: `Out` and
  the compiled program's blocks `cbl`, which the drop gives back. `err_widen` moves `err`'s state to
  it: every base region is apart from `cbl` (`base_region`).
- `RtE`: the runtime on the failure paths, the function holding the blocks `nb` and the compiled
  program dropped or not; `RtIn.toE` from `RtIn`, `RtE.drop` and `RtE.free` across the calls.
- The memory the calls keep (`objs_kept`, `safe_out_fp`), a callee's runtime precondition
  (`rtPre_of`, `dropPre_of`), a call's effect at a base cut (`callEff_base`), the return's frame
  (`frame_base`, `frame_call`), the slot's two words (`fields_of`) and the error branch of
  `ProgramNewPostTab` (`post_of`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Err

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop} {rel : Option (BitVec 64 → Prop)}

/-! ## The definitions -/

/-- The failure paths' outer memory: `Out` and the compiled program's blocks `cbl`. -/
def OutE (σ0 : RtState) (S : Nat) (m0 : MachineData) (cbl : List HeapBlock) (a : BitVec 64) :
    Prop :=
  Out σ0 S m0 a ∨ InRegions cbl a

/-- What the failure paths may release: the runtime's memory at the entry and the compiled program's blocks `cbl`,
which its drop gives to `free`. -/
def RlsE (σ0 : RtState) (cbl : List HeapBlock) (a : BitVec 64) : Prop := σ0.own a ∨ InRegions cbl a

/-- What a run up to the drop keeps, as the failure paths state it. -/
theorem keptE {σ0 : RtState} {cbl : List HeapBlock} {d d' : DataMem} (h : KeptRel (rtRel σ0.own) d d') :
    KeptRel (rtRel (RlsE σ0 cbl)) d d' := h.mono_rt fun _ h => .inl h

/-- What is not data memory on a failure path: the runtime's at the entry, no data memory then or `cbl`'s. -/
theorem unmE {σ0 : RtState} {cbl : List HeapBlock} {m0 : MachineData} {d : DataMem}
    (h : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d) {a : BitVec 64} (hn : (d.get? a).isNone) :
    σ0.own a ∨ Unm m0 a ∨ InRegions cbl a :=
  (h.isNoneRt hn).elim (fun h => h.imp_right .inr) fun h => .inr (.inl h)

/-- What the runtime owns on a failure path may be released or was no data memory at the entry. -/
theorem relE {σ0 : RtState} {cbl : List HeapBlock} {m0 : MachineData} {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) : RlsE σ0 cbl a ∨ Unm m0 a :=
  h.elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h)

section
variable [Kraken.Labels]

/-- The hole as at the entry `m0`, in data memory `d`: `HoleKept m0` on `d`. -/
def HoleIn (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone

/-- **The runtime on the failure paths** at `σ` in `d`, the function holding the blocks `nb`, the
compiled program's blocks `cbl` given back iff `dr`: its invariant, the live blocks apart and mapped,
its GOT slots, the threads those of the entry; what it owns its own at the entry, not data memory then or `cbl`'s; `TABLES` (its
buffers its own at the entry or new, `TabFrom`); every other block live at the entry live; the
blocks live now and not then among `nb` or `TABLES`' buffers, handed out since the entry
(`NewFrom`); `nb` handed out since the entry (`Owned`), none of them `TABLES`' buffers; the hole
as at the entry (`HoleIn`). -/
def RtE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cbl : List HeapBlock) (dr : Bool)
    (nb : List HeapBlock) (σ : RtState) (d : DataMem) : Prop :=
  rt.Inv σ d ∧ LiveApart σ d ∧ (GotSlots σ d ∧ SameThreads σ0 σ) ∧
    (∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) ∧ GPowTablesAt σ d ∧ TabFrom False σ0 m0 d ∧
    (∀ b ∈ σ0.live, b ∉ cbl → b ∈ σ.live) ∧ (∀ b ∈ cbl, (b ∈ σ.live ↔ dr = false)) ∧
    NewLiveIn σ0 σ d nb ∧ Owned σ0 m0 σ nb ∧ NewFrom σ0 m0 σ ∧ (∀ b ∈ nb, b ∉ gPowBlocks d) ∧
    HoleIn m0 d

/-- **After the drop** (`errD`): `Program::new` fails; the compiled program given back, the
function holding the stacked buffer (capacity ghost `36`, buffer `31`). -/
def PErrD (rt : Runtime) (r : Run) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ e, programNewE r.prog = .error e) ∧ d.df = false ∧
    ∃ σ, RtE rt r.σ0 r.m0 r.cbl true (vecBlock 8 (g 36).toNat (g 31).toNat) σ d.dmem

/-- **After `free`** (`errF`): `Program::new` fails; the function holding no block, the compiled
program not given back yet. -/
def PErrF (rt : Runtime) (r : Run) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ e, programNewE r.prog = .error e) ∧ d.df = false ∧ ∃ σ, RtE rt r.σ0 r.m0 r.cbl false [] σ d.dmem

end

/-! ## Ranges -/

/-- A byte in two apart ranges that do not wrap: none. -/
theorem apart_contra {x y a : BitVec 64} {n m : Nat} (hx : NoWrap x n) (hy : NoWrap y m)
    (hap : Apart x n y m) (h1 : InRange x n a) (h2 : InRange y m a) : False := by
  unfold NoWrap at hx hy
  unfold Apart at hap
  rw [inRange_iff hx] at h1
  rw [inRange_iff hy] at h2
  omega

/-- A byte of a range: the base plus an offset below its size. -/
theorem inRange_self {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- Live blocks with positive sizes, pairwise apart, are distinct. -/
theorem live_nodup [Kraken.Labels] {σ : RtState} {d : DataMem} (h : LiveApart σ d) :
    σ.live.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab he => ?_) h.2.1
  subst he
  have := (h.2.2 a ha).2.2.2.2.1
  unfold Apart at hab
  omega

/-- A byte of a live block is in no other live block. -/
theorem live_other [Kraken.Labels] {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b c : HeapBlock}
    (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) {i : Nat} (hi : i < b.2) :
    ¬InRange c.1 c.2 (b.1 + BitVec.ofNat 64 i) := fun hin =>
  apart_contra (h.2.2 b hb).2.1 (h.2.2 c hc).2.1 (pairwise_apart h.2.1 hb hc hne)
    (inRange_self (h.2.2 b hb).2.1 hi) hin

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A byte of `cbl`'s is off the call's stack, the runtime's at the entry and data memory then. -/
theorem cbl_mine' (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : InRegions cbl a) : Mine σ0 S m0 a := by
  obtain ⟨c, hc, hin⟩ := h
  obtain ⟨-, hnw, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 c (List.mem_append_right _ hc)
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.1) (a := a) (n := c.2) hin.1 hin.2
  exact cbl_mine hpre hc hi

/-- A block live at the entry is none the function was handed. -/
theorem not_live0 (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ : RtState}
    {nb : List HeapBlock} (how : Owned σ0 m0 σ nb) {x : HeapBlock} (hx : x ∈ nb) : x ∉ σ0.live :=
  fun h0 => by
    obtain ⟨hpos, -, hby⟩ := how.2 x hx
    have hla := (pre_rt hpre).2.2.1
    rcases hby 0 hpos with h | h
    · exact hla.1 x h0 0 hpos h
    · have := (hla.2.2 x h0).1 0 hpos
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

omit [Host] in
/-- A byte of a block the function was handed: the runtime's at the entry or not data memory. -/
theorem owned_byte {σ : RtState} {nb : List HeapBlock} (how : Owned σ0 m0 σ nb) {x : HeapBlock}
    (hx : x ∈ nb) (hnw : NoWrap x.1 x.2) {a : BitVec 64} (h : InRange x.1 x.2 a) :
    σ0.own a ∨ Unm m0 a := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.1) (a := a) (n := x.2) h.1 h.2
  exact (how.2 x hx).2.2 i hi

/-- `cbl`'s blocks are none of the function's. -/
theorem cbl_not_nb (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ : RtState}
    {nb : List HeapBlock} (how : Owned σ0 m0 σ nb) {x : HeapBlock} (hx : x ∈ nb) : x ∉ cbl :=
  fun hc => not_live0 hpre how hx (hpre.2.2.2.2.2.2.2.2.2.1 x hc)

/-- `cbl`'s blocks are none of `TABLES`' buffers, with `TABLES`' buffers its own at the entry or
new. -/
theorem cbl_not_tab (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {d : DataMem}
    (htf : TabFrom Tb σ0 m0 d) {b : HeapBlock} (hb : b ∈ gPowBlocks d) : b ∉ cbl := fun hc =>
  (htf.2.1 b hb).elim (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hc)
    fun hn => hn (hpre.2.2.2.2.2.2.2.2.2.1 b hc)

/-- **`RtIn` is `RtE`**, the compiled program not given back. -/
theorem RtIn.toE (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {d : MachineData} (h : RtIn Tb rt σ0 m0 nb d) :
    d.df = false ∧ ∃ σ, RtE rt σ0 m0 cbl false nb σ d.dmem := by
  obtain ⟨hdf, σ, ⟨hinv, ⟨hla, hgs⟩, hown⟩, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  refine ⟨hdf, σ, hinv, hla, hgs, fun a ha => (hown a ha).elim .inl fun h => .inr (.inl h), htab,
    htf.weaken False.elim, fun b hb _ => hkl b hb, fun b hb => ?_, hnl, how, hnf, hnt, hhk⟩
  simp only [iff_true]
  exact hkl b (hpre.2.2.2.2.2.2.2.2.2.1 b hb)

/-! ## The callee's stack -/

/-- A callee's stack, its RSP `o` below the entry's, `Sc + o ≤ S`: the function's stack, below
`o` under the entry's RSP. -/
theorem scratch_sub (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {o Sc : Nat}
    (hS : Sc + o ≤ S) {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o)
    {p : BitVec 64} (h : scratchRet d Sc p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - o + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - o := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratchRet at h ⊢
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: the function's stack, below `o` under the entry's RSP. -/
theorem scratch_sub' (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {o Sc : Nat}
    (hS : Sc + o ≤ S) {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o)
    {p : BitVec 64} (h : scratch d Sc p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - o := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - o := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratch at h
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- The scratch stack is the call's stack. -/
theorem scratch_ret (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {p : BitVec 64}
    (h : scratch m0 S p) : scratchRet m0 S p := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch at h
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A callee's runtime precondition**, its RSP `o` below the entry's, `Sc + o ≤ S`: the runtime
at `σ` in `d`, owning what it owned at the entry, what was not data memory then, or `cbl`'s. -/
theorem rtPre_of (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {o Sc : Nat}
    (hS : Sc + o ≤ S) {σ : RtState} {d : MachineData} (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgs : GotSlots σ d.dmem ∧ SameThreads σ0 σ)
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) (hk : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o) : RtPre rt Sc σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - o := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi => ?_⟩, hinv, hla, fun p hp ho => ?_, hgs.1,
    fun l hl i hi hs => (pre_rt hpre).2.2.2.2.2 l hl i hi (scratch_sub hpre hS hrsp hs).1⟩
  · have hs : scratchRet d Sc (rspOf d - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
      have h2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf d).toNat - Sc :=
        toNat_sub_ofNat (by omega)
      unfold scratchRet
      rw [inRange_iff (by rw [h2]; omega), h2, toNat_add_ofNat _ _ (by rw [h2]; omega), h2]
      omega
    have hs0 := (scratch_sub hpre hS hrsp hs).1
    obtain ⟨hm, hno⟩ := stack_ok hpre hs0
    exact hk.getRt (fun h => h.elim hno fun h => (cbl_mine' hpre h).2.2 hs0) hm
  · have hs := (scratch_sub hpre hS hrsp hp).1
    obtain ⟨hm, hno⟩ := stack_ok hpre hs
    rcases hown p ho with h | h | h
    · exact hno h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
    · exact (cbl_mine' hpre h).2.2 hs

/-! ## Memory the calls keep -/

omit [Host] in
/-- **A byte the function only reads, none of `cbl`'s, is outside a callee's footprint**: the
runtime owning what it owned at the entry, what was not data memory then or `cbl`'s, the callee's
stack the function's, its gift among those bytes too. -/
theorem safe_out_fp {σ : RtState}
    {d : MachineData} {Sc : Nat} {G : BitVec 64 → Prop}
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a)
    (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a)
    (hsc : ∀ a, scratch d Sc a → scratchRet m0 S a) (hk : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d.dmem) {a : BitVec 64}
    (ha : Safe σ0 S m0 cbl a) : ¬(σ.own a ∨ scratch d Sc a ∨ G a ∨ (d.dmem.get? a).isNone) := by
  have hno : ¬(σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) := fun h =>
    h.elim ha.1.2.1 fun h => h.elim ha.1.not_unm ha.2
  rintro (h | h | h | h)
  · exact hno (hown a h)
  · exact ha.1.2.2 (hsc a h)
  · exact hno (hG a h)
  · exact hno (unmE hk h)

omit [Host] in
/-- `GPowTablesMem` for a larger set of live blocks. -/
theorem gPowTablesMem_mono [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem}
    (h : GPowTablesMem L d) (hl : ∀ b ∈ gPowBlocks d, L b → L' b) : GPowTablesMem L' d := by
  unfold GPowTablesMem at h ⊢
  obtain ⟨hmap, hnw, hal, hst⟩ := h
  refine ⟨hmap, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hk2⟩
  · exact .inl h3
  · refine .inr ⟨h0, fun j hj => ?_⟩
    obtain ⟨buf, cap, hc, hp, hl', hcap, hlive, hks⟩ := hk2 j hj
    have hmem : (buf, 8 * cap) ∈ gPowBlocks d := by
      have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := h0.2
      have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
      have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
      simp only [gPowBlocks, hw0, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨j, hj, by rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    exact ⟨buf, cap, hc, hp, hl', hcap, hl _ hmem hlive, hks⟩

/-- **`TABLES` across a runtime call** from `d1` to `d2`, the runtime from `σ` to `σ'`, whose gift
`G` misses `TABLES`' bytes and buffers, its callee's stack the function's, `TABLES`' buffers live
after it. -/
theorem tables_step (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ σ' : RtState}
    {d1 d2 : MachineData} {Sc : Nat} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel rt Sc σ σ' G Gr d1 d2)
    (hk0 : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d1.dmem) (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a)
    (htab : GPowTablesAt σ d1.dmem) (hla : LiveApart σ d1.dmem) (hnf : NewFrom σ0 m0 σ)
    (hGt : ∀ i < 56, ¬G (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hGb : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2, ¬G (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ gPowBlocks d1.dmem, b ∈ σ'.live) :
    GPowTablesAt σ' d2.dmem ∧ ∀ i < 56, d2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have hframe := hpost.2.2.2.1
  have ht : ∀ i < 56, d2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => by
    have hs := tables_safe hpre hi
    refine hframe _ ?_
    rintro (h | h | h | h)
    · exact htab.1 i hi h
    · exact hs.1.2.2 (hsc _ h)
    · exact hGt i hi h
    · exact (unmE hk0 h).elim hs.1.2.1 fun h => h.elim hs.1.not_unm hs.2
  have hb : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2,
      d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => by
      have hbl := gPowBlocks_live htab hb
      refine hframe _ ?_
      rintro (h | h | h | h)
      · exact hla.1 b hbl i hi h
      · exact live_off_stack hpre hnf hbl hi (hsc _ h)
      · exact hGb b hb i hi h
      · have := (hla.2.2 b hbl).1 i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have heq := gPowBlocks_frame ht
  refine ⟨⟨fun i hi ho => ?_, gPowTablesMem_mono (gPowTablesMem_frame htab.2 ht hb)
    fun b hb _ => hl b (heq ▸ hb)⟩, ht⟩
  have hs := tables_safe hpre hi
  rcases hpost.2.2.2.2.1 _ ho with h | h | h
  · exact htab.1 i hi h
  · exact (unmE hk0 h).elim hs.1.2.1 fun h => h.elim hs.1.not_unm hs.2
  · exact hGt i hi h

/-- **`RtE` across `drop_glue::<CompiledProgram>`**: `cbl` given back. -/
theorem RtE.drop (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {σ : RtState} {d1 d2 : MachineData} {Sc : Nat} (hE : RtE rt σ0 m0 cbl false nb σ d1.dmem)
    (hk0 : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d1.dmem) (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a)
    (hpost : CompiledDropPost rt Sc σ cbl d1 d2) :
    d2.df = false ∧ ∃ σ', RtE rt σ0 m0 cbl true nb σ' d2.dmem ∧
      RtPostFree rt Sc σ σ' (InRegions cbl) d1 d2 := by
  obtain ⟨hinv, hla, hgs, hown, htab, htf, hkl, hcbl, hnl, how, hnf, hnt, hhk⟩ := hE
  obtain ⟨σ', hdf2, hp, hgone, hkeep, hsub, hhq⟩ := hpost
  have hcl : ∀ b ∈ cbl, b ∈ σ.live := fun b hb => (hcbl b hb).mpr rfl
  -- `TABLES`' buffers are none of `cbl`'s, and apart from them
  have hGb : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2, ¬InRegions cbl (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ⟨c, hc, hin⟩ => live_other hla (gPowBlocks_live htab hb) (hcl c hc)
      (fun he => cbl_not_tab hpre htf hb (he ▸ hc)) hi hin
  obtain ⟨htab', hgT⟩ := tables_step hpre hp hk0 hsc htab hla hnf
    (fun i hi => (tables_safe hpre hi).2) hGb
    fun b hb => hkeep b (gPowBlocks_live htab hb) (cbl_not_tab hpre htf hb)
  have heq := gPowBlocks_frame hgT
  have hnbl : ∀ x ∈ nb, x ∈ σ'.live := fun x hx =>
    hkeep x (how.2 x hx).2.1 (cbl_not_nb hpre how hx)
  refine ⟨hdf2, σ', ⟨hp.2.1, hp.2.2.1, ⟨hp.got, hp.threads.1.trans hgs.2.1, hp.threads.2.trans hgs.2.2⟩, fun a ha => ?_, htab', htf.same hgT,
    fun b hb hnc => hkeep b (hkl b hb hnc) hnc, fun b hb => ⟨fun h => absurd h (hgone b hb), nofun⟩,
    fun b hb hb0 => by rw [heq]; exact hnl b (hsub b hb) hb0,
    ⟨how.1, fun x hx => ⟨(how.2 x hx).1, hnbl x hx, (how.2 x hx).2.2⟩⟩,
    fun b hb hb0 => hnf b (hsub b hb) hb0, by rw [heq]; exact hnt,
    fun p hp hn => hhq p hp (hhk p hp hn)⟩, hp⟩
  rcases hp.2.2.2.2.1 a ha with h | h | h
  · exact hown a h
  · exact unmE hk0 h
  · exact .inr (.inr h)

/-- **`RtE` across `free` of the function's one block `x`**, at RDI. -/
theorem RtE.free (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {dr : Bool}
    {x : HeapBlock} {σ : RtState} {d1 d2 : MachineData} {Sc : Nat}
    (hE : RtE rt σ0 m0 cbl dr [x] σ d1.dmem) (hk0 : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d1.dmem)
    (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a) (hrdi : reg d1 .rdi = x.1)
    (hpost : FreePost rt Sc σ x.2 d1 d2) :
    ∃ σ', RtE rt σ0 m0 cbl dr [] σ' d2.dmem ∧ RtPostFree rt Sc σ σ' (InRange x.1 x.2) d1 d2 := by
  obtain ⟨hinv, hla, hgs, hown, htab, htf, hkl, hcbl, hnl, how, hnf, hnt, hhk⟩ := hE
  have hx := List.mem_singleton_self x
  have hxl : x ∈ σ.live := (how.2 x hx).2.1
  have hxm := hla.2.2 x hxl
  have hx0 : x ∉ σ0.live := not_live0 hpre how hx
  obtain ⟨σ', hpost, hhq⟩ := hpost
  rw [hrdi] at hpost
  rcases hpost with ⟨h0, -⟩ | ⟨-, hp, hlv⟩
  · exact absurd h0 hxm.2.2.1
  have hlv' : σ'.live = σ.live.erase x := hlv
  have hnd := live_nodup hla
  have hmem : ∀ b, b ∈ σ'.live ↔ b ≠ x ∧ b ∈ σ.live := fun b => by
    rw [hlv']; exact hnd.mem_erase_iff
  have hxb : ∀ a, InRange x.1 x.2 a → σ0.own a ∨ Unm m0 a := fun a h => owned_byte how hx hxm.2.1 h
  have hGb : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2, ¬InRange x.1 x.2 (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => live_other hla (gPowBlocks_live htab hb) hxl
      (fun he => hnt x hx (he ▸ hb)) hi
  have hGt : ∀ i < 56, ¬InRange x.1 x.2 (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi h =>
    (hxb _ h).elim (tables_safe hpre hi).1.2.1 (tables_safe hpre hi).1.not_unm
  obtain ⟨htab', hgT⟩ := tables_step hpre hp hk0 hsc htab hla hnf hGt hGb
    fun b hb => (hmem b).mpr ⟨fun he => hnt x hx (he ▸ hb), gPowBlocks_live htab hb⟩
  have heq := gPowBlocks_frame hgT
  refine ⟨σ', ⟨hp.2.1, hp.2.2.1, ⟨hp.got, hp.threads.1.trans hgs.2.1, hp.threads.2.trans hgs.2.2⟩, fun a ha => ?_, htab', htf.same hgT,
    fun b hb hnc => (hmem b).mpr ⟨fun he => hx0 (he ▸ hb), hkl b hb hnc⟩,
    fun b hb => ?_, fun b hb hb0 => ?_, ⟨List.nodup_nil, nofun⟩,
    fun b hb hb0 => hnf b ((hmem b).mp hb).2 hb0, nofun,
    fun p hp hn => hhq p hp (hhk p hp hn)⟩, hp⟩
  · rcases hp.2.2.2.2.1 a ha with h | h | h
    · exact hown a h
    · exact unmE hk0 h
    · exact (hxb a h).elim .inl fun h => .inr (.inl h)
  · rw [← hcbl b hb, hmem]
    exact ⟨fun h => h.2, fun h => ⟨fun he => hx0 (he ▸ hpre.2.2.2.2.2.2.2.2.2.1 b hb), h⟩⟩
  · obtain ⟨hne, hbl⟩ := (hmem b).mp hb
    rcases hnl b hbl hb0 with h | h
    · exact absurd (List.mem_singleton.mp h) hne
    · rw [heq]; exact .inr h

end

/-! ## The base regions -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}
  {k : Nat} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The frame's base, for any outer memory. -/
theorem base17' (hA : At2 k m0 fsz Out' H c P g st rel) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- **A byte of a base region**: of the frame (region `0`, from `fsz` below the entry's RSP to its
return address), or one the function only reads and none of `cbl`'s. -/
theorem base_region (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs.take 11 = baseRs) (hlab : c.labels = labsIdx)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : r < 11) (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) :
    (r = 0 ∧ (rspOf m0).toNat - fsz ≤ (b + BitVec.ofNat 64 i).toNat ∧
      (b + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) ∨ Safe σ0 S m0 cbl (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hrs' : c.rs[r]? = baseRs[r]? := by rw [← hrs, List.getElem?_take_of_lt hr]
  rw [Cut.regions_get, hrs'] at hb
  have hl : ∀ {l : Label} {r j n : Nat}, c.rs[r]? = some (j, n) → labsIdx.lookup l = some r →
      g j = (Kraken.label! l).toBitVec := fun h1 h2 => base_ghost hA h1 (by rw [hlab]; exact h2)
  interval_cases r <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨hbj, rfl⟩ := hb
  · refine .inl ⟨rfl, ?_⟩
    have hb17 : b = rspOf m0 - BitVec.ofNat 64 fsz := hbj.symm.trans (base17' hA)
    subst hb17
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    omega
  · have hbE : b = reg m0 .rdi := hbj.symm.trans (hA.fixed.regs .rdi)
    subst hbE
    exact .inr ⟨res_mine hpre hi, obj_not_cbl hpre (q := (reg m0 .rdi, 216)) (.inl rfl) hi⟩
  · have hbE : b = reg m0 .rsi := hbj.symm.trans (hA.fixed.regs .rsi)
    subst hbE
    exact .inr ⟨cp_mine hpre hi, obj_not_cbl hpre (q := (reg m0 .rsi, 128)) (.inr rfl) hi⟩
  · have hbE : b = gotAddr "calloc" := hbj.symm.trans (hl (r := 3) (j := 18) (n := 8)
      (l := gotLabel "calloc") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr ⟨got_mine hpre (by simp [runtimeSyms]) hi, cbl_got hpre (by simp [runtimeSyms]) hi⟩
  · have hbE : b = gotAddr "malloc" := hbj.symm.trans (hl (r := 4) (j := 19) (n := 8)
      (l := gotLabel "malloc") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr ⟨got_mine hpre (by simp [runtimeSyms]) hi, cbl_got hpre (by simp [runtimeSyms]) hi⟩
  · have hbE : b = gotAddr "free" := hbj.symm.trans (hl (r := 5) (j := 20) (n := 8)
      (l := gotLabel "free") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr ⟨got_mine hpre (by simp [runtimeSyms]) hi, cbl_got hpre (by simp [runtimeSyms]) hi⟩
  · have hbE : b = gotAddr "memcpy" := hbj.symm.trans (hl (r := 6) (j := 21) (n := 8)
      (l := gotLabel "memcpy") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr ⟨got_mine hpre (by simp [runtimeSyms]) hi, cbl_got hpre (by simp [runtimeSyms]) hi⟩
  · have hbE : b = gotAddr "memmove" := hbj.symm.trans (hl (r := 7) (j := 22) (n := 8)
      (l := gotLabel "memmove") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr ⟨got_mine hpre (by simp [runtimeSyms]) hi, cbl_got hpre (by simp [runtimeSyms]) hi⟩
  · have hbE : b = addrOf gPowTablesLabel := hbj.symm.trans (hl (r := 8) (j := 23) (n := 56)
      (l := gPowTablesLabel) (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr (tables_safe hpre hi)
  · have hbE : b = (Kraken.label! (jumpTables[0]'(by decide)).1).toBitVec :=
      hbj.symm.trans (hl (r := 9) (j := 24) (n := 24) (l := ".LJTI188_0") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr (jt_safe hpre (List.getElem_mem _) (by
      have : 4 * (jumpTables[0]'(by decide)).2.length = 24 := rfl
      omega))
  · have hbE : b = (Kraken.label! (jumpTables[1]'(by decide)).1).toBitVec :=
      hbj.symm.trans (hl (r := 10) (j := 25) (n := 24) (l := ".LJTI188_1") (by rw [hrs']; rfl) rfl)
    subst hbE
    exact .inr (jt_safe hpre (List.getElem_mem _) (by
      have : 4 * (jumpTables[1]'(by decide)).2.length = 24 := rfl
      omega))

/-- **A base region's byte**: not the runtime's at the entry, data memory then, none of `cbl`'s,
off a callee's stack below the frame. -/
theorem base_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs.take 11 = baseRs) (hlab : c.labels = labsIdx)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : r < 11) (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) :
    ¬σ0.own (b + BitVec.ofNat 64 i) ∧ ¬Unm m0 (b + BitVec.ofNat 64 i) ∧
      ¬InRegions cbl (b + BitVec.ofNat 64 i) ∧
      ¬(scratchRet m0 S (b + BitVec.ofNat 64 i) ∧
        (b + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - fsz) := by
  rcases base_region hpre hS hA hrs hlab hr hb hi with ⟨-, h1, h2⟩ | h
  · obtain ⟨hm, ho, -⟩ := frame_ok hpre hS h1 h2
    have hfs := frame_stack hpre hS h1 h2
    refine ⟨ho, fun hu => ?_, fun ⟨x, hx, hin⟩ => ?_, fun h => by omega⟩
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hm
      cases hm
    · obtain ⟨hS0, hS1⟩ := stack_facts hpre
      have hxl := hpre.2.2.2.2.2.2.2.2.2.1 x hx
      have hla := (pre_rt hpre).2.2.1
      exact apart_contra (hla.2.2 x hxl).2.1 (by unfold NoWrap; rw [toNat_sub_ofNat hS0]; omega)
        (hpre.2.2.2.1 x hxl) hin hfs
  · exact ⟨h.1.2.1, h.1.not_unm, h.2, fun h' => h.1.2.2 h'.1⟩

/-- **`err`'s state with the outer memory `OutE`**: every region of `err` is apart from `cbl`. -/
theorem err_widen (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) H err P g st (rtRel σ0.own)) :
    At2 k m0 fsz (OutE σ0 S m0 cbl) H err P g st (rtRel (RlsE σ0 cbl)) :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, keptE hA.kept, hA.frame.mono fun _ h => h.imp id fun h => h.imp id
      fun h => h.imp (Or.inl ·) id,
    fun r b n hb hr i hi h => h.elim (hA.outer r b n hb hr i hi) fun h' => by
      have hlt : r < 11 := by
        have := regions_lt (B := err.toCut) (g' := g) hb
        exact this
      exact (base_byte hpre hS hA rfl rfl hlt hb hi).2.2.1 h',
    (fun r hr => by cases hr), hA.p⟩

/-- **A runtime call's effect at a base cut**, its RSP `fsz` below the entry's, `Sc + fsz ≤ S`: its
footprint the runtime's memory at `σ` (among what the function may release, `Rel`, or not data memory at the entry),
the callee's stack, its gift `G`, which it may release (the same, and none of a region's bytes), and what was not data
memory. -/
theorem callEff_base (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Rel : BitVec 64 → Prop} {Sc : Nat}
    (hS : Sc + fsz ≤ S) (hA : At2 k m0 fsz Out' H c P g st (rtRel Rel)) (hrs : c.rs.take 11 = baseRs)
    (hlab : c.labels = labsIdx) (hlen : c.rs.length = 11) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hOut : ∀ a, Out σ0 S m0 a → Out' a)
    {σ σ' : RtState} {G : BitVec 64 → Prop} {d2 : MachineData}
    (hpost : RtPostFree rt Sc σ σ' G st1.data d2)
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a)
    (hown' : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hRel : ∀ a, Rel a → Out' a) (hGo : ∀ a, G a → Rel a ∨ Unm m0 a)
    (hGs : ∀ a, ¬σ0.own a → ¬Unm m0 a → ¬InRegions cbl a → ¬G a)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) Out' m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sc a ∨ G a ∨ (st1.data.dmem.get? a).isNone)
      st1.data d2 (rtRel Rel) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine CallEff.of_rt_free hpost (hA.kept.trans hk1) hown' (fun a h => .inl (hRel a h)) (fun a h => .inl (hOut a (.inr ?_))) hGo
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => ?_
  · obtain ⟨h1, h2⟩ := scratch_sub' hpre hS hrsp h
    unfold scratchRet at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · have hlt : r < 11 := by rw [← hlen]; exact regions_lt (B := c.toCut) (g' := g) hr
    obtain ⟨ho, hu, hc, hsc⟩ := base_byte hpre (by omega) hA hrs hlab hlt hr hi
    rcases h with h | h | h
    · exact (hown _ h).elim ho fun h => h.elim hu hc
    · exact hsc (scratch_sub' hpre hS hrsp h)
    · exact hGs _ ho hu hc h

/-- **A byte of the dirty ranges of a base cut** on the frame (region `0`, at most `fsz` bytes), the
slot (region `1`) or `TABLES` (region `8`): on the stack, in the slot or in `TABLES`. -/
theorem inLim_base (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs.take 11 = baseRs) (hlab : c.labels = labsIdx)
    {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 216)) || (q.1 == 8 && decide (q.2.2 ≤ 56))) = true)
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) l a) :
    scratch m0 S a ∨ InRange (reg m0 .rdi) 216 a ∨ InRange tablesRegion.1 56 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 b sz hb
  have hget : ∀ j, j < 11 → (c.regions g)[j]? = (baseRs[j]?).map fun p => (g p.1, p.2) := fun j hj => by
    rw [Cut.regions_get, ← hrs, List.getElem?_take_of_lt hj]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with (⟨h0, hhi⟩ | ⟨h0, hhi⟩) | ⟨h0, hhi⟩
  · rw [h0, hget 0 (by omega)] at hb'
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17' hA, toNat_sub_ofNat (by omega)] at h1 h2
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · rw [h0, hget 1 (by omega)] at hb'
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [show g Reg64.rdi.idx = reg m0 .rdi from hA.fixed.regs .rdi] at h1 h2 hnw
    refine .inr (.inl ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))
  · rw [h0, hget 8 (by omega)] at hb'
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have e : g 23 = tablesRegion.1 := base_ghost hA (r := 8) (l := gPowTablesLabel)
      (by rw [← List.getElem?_take_of_lt (show 8 < 11 by omega), hrs]; rfl) (by rw [hlab]; rfl)
    rw [e] at h1 h2 hnw
    refine .inr (.inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))

/-- **A byte of the frame's (at most `fsz` bytes) or the slot's ranges** of a base cut: on the stack
or in the slot. -/
theorem inLim_fs (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs.take 11 = baseRs)
    {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 216))) = true)
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) l a) :
    scratch m0 S a ∨ InRange (reg m0 .rdi) 216 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 b sz hb
  have hget : ∀ j, j < 11 → (c.regions g)[j]? = (baseRs[j]?).map fun p => (g p.1, p.2) := fun j hj => by
    rw [Cut.regions_get, ← hrs, List.getElem?_take_of_lt hj]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with ⟨h0, hhi⟩ | ⟨h0, hhi⟩
  · rw [h0, hget 0 (by omega)] at hb'
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨hbj, rfl⟩ := hb'
    have hb17 : b = rspOf m0 - BitVec.ofNat 64 fsz := hbj.symm.trans (base17' hA)
    subst hb17
    rw [toNat_sub_ofNat (by omega)] at h1 h2
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · rw [h0, hget 1 (by omega)] at hb'
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨hbj, rfl⟩ := hb'
    have hbE : b = reg m0 .rdi := hbj.symm.trans (hA.fixed.regs .rdi)
    subst hbE
    exact .inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)

/-- **`RtIn` across a leaf** from a base cut that writes the frame (at most `fsz` bytes) and the
slot. -/
theorem RtIn.leaf (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs.take 11 = baseRs) {nb : List HeapBlock}
    (hrin : RtIn Tb rt σ0 m0 nb st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 216))) = true)
    (hw : writesWithin Sy lim = true) : RtIn Tb rt σ0 m0 nb st1.data := by
  have hR := fun a (h : InLim (c.envAt k g st.data) lim a) => inLim_fs hpre hS hA hrs hl h
  obtain ⟨-, σ, -, htab, -, -, -, hnf, -, htf, -⟩ := id hrin
  refine RtIn.frame hrin (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df
    (fun a h => .inl ?_) (fun l hl' i hi h => ?_) (fun i hi h => ?_) (fun b hb i hi h => ?_)
  · rcases hR a h with h | h
    · obtain ⟨hm0, ho⟩ := stack_ok hpre (scratch_ret hpre h)
      refine ⟨ho, fun hu => ?_⟩
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hm0
      cases hm0
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 216, a = reg m0 .rdi + BitVec.ofNat 64 i := by
        have hnw := (hpre.2.2.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 216) (by simp)).2.1
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at h
        exact addr_of_range h.1 h.2
      have hmi := res_mine hpre hi
      exact ⟨hmi.2.1, hmi.not_unm⟩
  · rcases hR _ h with h | h
    · exact (got_mine hpre hl' hi).2.2 (scratch_ret hpre h)
    · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl' i hi h
  · rcases hR _ h with h | h
    · exact (tables_safe hpre hi).1.2.2 (scratch_ret hpre h)
    · obtain ⟨hown, hmem⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _
        ⟨tablesRegion, List.mem_singleton_self _, inRange_self hmem.2.1 hi⟩
        ⟨(reg m0 .rdi, 216), by simp, h⟩
  · have hbl := gPowBlocks_live htab hb
    rcases hR _ h with h | h
    · exact live_off_stack hpre hnf hbl hi (scratch_ret hpre h)
    · have hnw := (hpre.2.2.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 216) (by simp)).2.1
      obtain ⟨j, hj, he⟩ : ∃ j < 216, b.1 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 j := by
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at h
        exact addr_of_range h.1 h.2
      have hmi := res_mine hpre hj
      rw [← he] at hmi
      rcases htf.2.1 b hb with h0 | h0
      · have hap := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b h0
        have hbnw := (((pre_rt hpre).2.2.1).2.2 b
          (gPowBlocks_live hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 h0)).2.1
        exact apart_contra hbnw hnw hap (inRange_self hbnw hi) h
      · exact (hnf b hbl h0 i hi).elim hmi.2.1 hmi.not_unm

/-- RSP at a call leaf (RSP `ptr 0 0`): `fsz` below the entry's. -/
theorem rsp_call (hA : At2 k m0 fsz Out' H c P g st rel) (hrs0 : c.rs[0]? = some (17, fsz + 8))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ h]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (b := g 17) (n := fsz + 8) (by show (c.regions g)[0]? = _; rw [Cut.regions_get, hrs0]; rfl),
    base17' hA]
  exact BitVec.add_zero _

/-- RDI the compiled program (`ptr 2 0`). -/
theorem rdi_cp (hA : At2 k m0 fsz Out' H c P g st rel) (hrs2 : c.rs[2]? = some (4, 128))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (h : Sy.reg .rdi = some (.ptr 2 0)) : reg st1.data .rdi = reg m0 .rsi := by
  rw [show reg st1.data .rdi = _ from hm.regs .rdi _ h]
  show (c.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (b := g 4) (n := 128) (by show (c.regions g)[2]? = _; rw [Cut.regions_get, hrs2]; rfl),
]
  exact (BitVec.add_zero _).trans (hA.fixed.regs .rsi)

/-- A leaf that writes nothing keeps memory. -/
theorem dmem_eq {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) (hwf : env.WFRo)
    (hw : writesWithin Sy [] = true) : d.dmem = env.mem0 := by
  apply Std.ExtHashMap.ext_getElem?
  intro a
  have := (hm.sameOutside_within hwf hw) a (fun ⟨_, hq, _⟩ => by cases hq)
  simpa only [Std.ExtHashMap.get?_eq_getElem?] using this

/-- A byte of the compiled program or of `cbl`: the function's to read, in neither the slot nor
`TABLES`. -/
theorem obj_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {q : HeapBlock}
    (hq : q ∈ (reg m0 .rsi, 128) :: cbl) {i : Nat} (hi : i < q.2) :
    Mine σ0 S m0 (q.1 + BitVec.ofNat 64 i) ∧ ¬InRange (reg m0 .rdi) 216 (q.1 + BitVec.ofNat 64 i) ∧
      ¬InRange tablesRegion.1 56 (q.1 + BitVec.ofNat 64 i) := by
  have hobj : q ∈ [(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl := by
    rcases List.mem_cons.mp hq with h | h
    · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ h
  have hdis : ProverAsm.Statement.TranscriptTier.Disjoint ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hin : InRange q.1 q.2 (q.1 + BitVec.ofNat 64 i) := inRange_self (hdis.1 q hobj) hi
  have hap : Apart (reg m0 .rdi) 216 q.1 q.2 := by
    have hpw := hdis.2
    rw [List.cons_append, List.pairwise_cons] at hpw
    exact hpw.1 q (by
      rcases List.mem_cons.mp hq with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h)
  have hta : RegionsApart [tablesRegion] ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  exact ⟨obj_mine hpre hobj hi,
    fun h => apart_contra (hdis.1 _ (List.mem_cons_self ..)) (hdis.1 q hobj) hap h hin,
    fun h => hta _ ⟨tablesRegion, List.mem_singleton_self _, h⟩ ⟨q, hobj, hin⟩⟩

/-- **A byte the function only reads, in neither the slot nor `TABLES`, is as at the entry** after a
leaf from a base cut whose dirty ranges and the leaf's writes `lim` are the frame's, the slot's and
`TABLES`'. -/
theorem leaf_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs : c.rs.take 11 = baseRs)
    (hlab : c.labels = labsIdx)
    (hd : (c.dirty ++ lim).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
      (q.1 == 1 && decide (q.2.2 ≤ 216)) || (q.1 == 8 && decide (q.2.2 ≤ 56))) = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy lim = true) {a : BitVec 64} (hmine : Mine σ0 S m0 a)
    (hres : ¬InRange (reg m0 .rdi) 216 a) (htab : ¬InRange tablesRegion.1 56 a) :
    st1.data.dmem.get? a = m0.dmem.get? a := by
  have hcase : ∀ {d : MachineData}, ¬InLim (c.envAt k g d) (c.dirty ++ lim) a := fun h => by
    rcases inLim_base hpre hS hA hrs hlab hd h with h | h | h
    · exact hmine.2.2 (scratch_ret hpre h)
    · exact hres h
    · exact htab h
  have e1 : st1.data.dmem.get? a = st.data.dmem.get? a :=
    hm.sameOutside_within hA.wf hw _ fun h => hcase (d := st.data) (inLim_append.mpr (.inr h))
  rw [e1]
  refine hA.frame _ ?_
  rintro (h | h | h | h)
  · exact hcase (inLim_append.mpr (.inl h))
  · exact h.elim hmine.2.1 hmine.not_unm
  · exact hmine.not_out hpre h
  · exact hmine.not_unm h

/-- **The compiled program's bytes and `cbl`'s are as at the entry** after such a leaf. -/
theorem objs_kept (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs : c.rs.take 11 = baseRs)
    (hlab : c.labels = labsIdx)
    (hd : (c.dirty ++ lim).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
      (q.1 == 1 && decide (q.2.2 ≤ 216)) || (q.1 == 8 && decide (q.2.2 ≤ 56))) = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy lim = true) :
    ∀ q ∈ (reg m0 .rsi, 128) :: cbl, ∀ i < q.2,
      st1.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
  fun _ hq _ hi =>
    have h := obj_byte hpre hq hi
    leaf_byte hpre hS hA hrs hlab hd hm hw h.1 h.2.1 h.2.2

/-- **The bytes of `drop_glue::<CompiledProgram>`'s jump table are as at the entry** after such a
leaf. -/
theorem dropJt_kept (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs : c.rs.take 11 = baseRs)
    (hlab : c.labels = labsIdx)
    (hd : (c.dirty ++ lim).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
      (q.1 == 1 && decide (q.2.2 ≤ 216)) || (q.1 == 8 && decide (q.2.2 ≤ 56))) = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy lim = true) :
    ∀ i < 4 * compiledDropJt.2.length,
      st1.data.dmem.get? ((Kraken.label! compiledDropJt.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! compiledDropJt.1).toBitVec + BitVec.ofNat 64 i) := by
  intro i hi
  have hj := (pre_dropJt hpre).1
  obtain ⟨-, -, hap, -, -⟩ := id hj
  exact leaf_byte hpre hS hA hrs hlab hd hm hw (jtOk_safe hpre hj hi).1
    (fun h => not_inRegions_of hap hi ⟨(reg m0 .rdi, 216), by simp, h⟩)
    fun h => not_inRegions_of hap hi ⟨tablesRegion, List.mem_cons_self .., h⟩

/-- **`drop_glue::<CompiledProgram>`'s precondition**, its RSP `o` below the entry's, `Sc + o ≤ S`:
RDI the compiled program, its bytes, `cbl`'s and the drop's jump table's as at the entry, `cbl` live
and none of the runtime's. -/
theorem dropPre_of (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {o Sc : Nat}
    (hS : Sc + o ≤ S) {σ : RtState} {d : MachineData} (hrt : RtPre rt Sc σ d) (hdf : d.df = false)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o) (ho : o % 16 = 0)
    (hrdi : reg d .rdi = reg m0 .rsi)
    (hb : ∀ q ∈ (reg m0 .rsi, 128) :: cbl, ∀ i < q.2,
      d.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i))
    (hj : ∀ i < 4 * compiledDropJt.2.length,
      d.dmem.get? ((Kraken.label! compiledDropJt.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! compiledDropJt.1).toBitVec + BitVec.ofNat 64 i))
    (hlive : ∀ b ∈ cbl, b ∈ σ.live)
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) :
    CompiledDropPre rt Sc σ cbs prog hints cbl d := by
  obtain ⟨-, -, -, -, hlen, hcp, hcb, hca, hnd, -, hco, hdis, -, hgcp, -⟩ := id hpre
  have hr : restrict d.dmem cbl = restrict m0.dmem cbl := restrict_congr fun b hb' i hi =>
    hb b (List.mem_cons_of_mem _ hb') i hi
  have hobj : ∀ q ∈ (reg m0 .rsi, 128) :: cbl, q ∈ [(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl :=
    fun q hq => by
      rcases List.mem_cons.mp hq with rfl | h
      · simp
      · exact List.mem_append_right _ h
  refine ⟨hrt, .of_sub hpre.2.2.1 hrsp ho hdf, hlen, ?_, by rw [hr]; exact hcb, by rw [hr]; exact hca, hnd, hlive, ?_, ?_,
    by rw [hrdi]; exact hgcp, ?_, ?_⟩
  · intro i hi
    rw [hrdi, hb (reg m0 .rsi, 128) (by simp) i (by rw [hlen] at hi; exact hi)]
    exact hcp i hi
  · rw [hrdi]
    intro q hq
    obtain ⟨hmap, hnw, hno⟩ := hco q (hobj q hq)
    refine ⟨fun i hi => by rw [hb q hq i hi]; exact hmap i hi, hnw, fun i hi => ⟨fun ho => ?_, fun hs => ?_⟩⟩
    · rcases List.mem_cons.mp hq with rfl | hc
      · rcases hown _ ho with h | h | h
        · exact (hno i hi).1 h
        · have := hmap i hi
          unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
        · exact obj_not_cbl hpre (q := (reg m0 .rsi, 128)) (.inr rfl) hi h
      · exact (hrt.2.2.1).1 q (hlive q hc) i hi ho
    · exact (hno i hi).2 (scratch_sub hpre hS hrsp hs).1
  · rw [hrdi]
    exact ⟨fun q hq => hdis.1 q (hobj q hq), by
      have := hdis.2
      simp only [List.cons_append, List.nil_append] at this
      exact this.of_cons⟩
  · -- the drop's jump table, as at the entry
    obtain ⟨hjt, hjg⟩ := pre_dropJt hpre
    obtain ⟨⟨hjnw, hjst⟩, hjm, hjap, hjo, hje⟩ := id hjt
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    rw [hrdi]
    refine ⟨⟨⟨hjnw, ?_⟩, fun i hi => by rw [hj i hi]; exact hjm i hi, fun p hp ⟨q, hq, hin⟩ =>
      hjap p hp ⟨q, List.mem_cons_of_mem _ (hobj q hq), hin⟩, fun i hi ho => ?_, fun j h => ?_⟩, hjg⟩
    · unfold Apart at hjst ⊢
      rw [hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega),
        toNat_sub_ofNat (by omega)]
      rw [toNat_sub_ofNat hS0] at hjst
      omega
    · rcases hown _ ho with h | h | h
      · exact hjo i hi h
      · exact (jtOk_safe hpre hjt hi).1.not_unm h
      · exact (jtOk_safe hpre hjt hi).2 h
    · obtain ⟨v, hv, he⟩ := hje j h
      refine ⟨v, fun i hi => ?_, he⟩
      have hi4 : i < 4 := by simpa using hi
      rw [ProverAsm.Model.End.Repr.addr_add, hj _ (by omega), ← ProverAsm.Model.End.Repr.addr_add]
      exact hv i hi
  · -- the hint map's table, as at the entry
    have htok := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hrdi]
    refine (hints_congr (B := cbl) (fun q hq i hi => hb q (List.mem_cons_of_mem _ hq) i hi) ?_ (fun j hj => ?_) htok).2
    · rw [(ProverX64V3Clmul.Shim.Drop.Compiled.compiled_layout hlen hcp hcb hca).1]
      exact List.subset_append_right _ _
    · refine wordOf_congr fun i hi => ?_
      rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
      exact hb (reg m0 .rsi, 128) (by simp) (72 + (8 * j + i)) (by omega)

/-! ## The return -/

/-- What `ProgramNewPostTab`'s failure lets the function change: the runtime's memory at the entry,
the stack, the slot, `TABLES`, `cbl` and what was not data memory. -/
def PostR (σ0 : RtState) (S : Nat) (m0 : MachineData) (cbl : List HeapBlock) (p : BitVec 64) :
    Prop :=
  σ0.own p ∨ scratch m0 S p ∨ (InRange (reg m0 .rdi) 216 p ∨ InRange tablesRegion.1 56 p ∨
    InRegions cbl p) ∨ (m0.dmem.get? p).isNone

/-- **The function's frame at its end** from a base cut, its dirty ranges and the leaf's the
frame's, the slot's and `TABLES`'. -/
theorem frame_base (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz Out' (Hp σ0 m0) c P g st rel) (hrs : c.rs.take 11 = baseRs)
    (hlab : c.labels = labsIdx) {lim : List (Nat × Nat × Nat)}
    (hd : (c.dirty ++ lim).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
      (q.1 == 1 && decide (q.2.2 ≤ 216)) || (q.1 == 8 && decide (q.2.2 ≤ 56))) = true)
    (hO : ∀ a, Out' a → OutE σ0 S m0 cbl a) {d : MachineData}
    (hso : SameOutside m0.dmem d.dmem
      (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨ Hp σ0 m0 g q ∨ Out' q ∨ Unm m0 q)) :
    SameOutside m0.dmem d.dmem (PostR σ0 S m0 cbl) :=
  hso.mono fun a h => by
    unfold PostR
    rcases h with h | h | h | h
    · rcases inLim_base hpre hS hA hrs hlab hd h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr (.inl h))))
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · rcases hO a h with h | h
      · exact (out_scratch hpre h).elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr (.inl (.inr (.inr h))))
    · exact .inr (.inr (.inr h))

/-- **The frame across a tail-called runtime function**, at the entry's RSP, `Sc ≤ S`: its
footprint among what the failure may change. -/
theorem frame_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat} (hS : Sc ≤ S)
    {d d' : MachineData} (hso : SameOutside m0.dmem d.dmem (PostR σ0 S m0 cbl))
    (hk : KeptRel (rtRel (RlsE σ0 cbl)) m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0) {σ σ' : RtState} {G Gr : BitVec 64 → Prop}
    (hpost : RtPostRel rt Sc σ σ' G Gr d d')
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a)
    (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) :
    SameOutside m0.dmem d'.dmem (PostR σ0 S m0 cbl) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hb : ∀ a, σ0.own a ∨ Unm m0 a ∨ InRegions cbl a → PostR σ0 S m0 cbl a := fun a h => by
    unfold PostR
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (.inr (.inr h))))
  refine (hso.trans hpost.2.2.2.1).mono fun a h => ?_
  rcases h with h | h | h | h | h
  · exact h
  · exact hb a (hown a h)
  · unfold PostR
    refine .inr (.inl ?_)
    unfold scratch at h ⊢
    rw [hrsp] at h
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · exact hb a (hG a h)
  · exact hb a (unmE hk h)

omit [Host] in
/-- A word written byte by byte. -/
theorem wordAt_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : WordAt d a 8 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi => by
    rw [h i hi]
    unfold byteOf
    rw [Nat.pow_mul]

/-- **The slot's two words** at a cut that knows them (`resW`), in a state whose slot's first 16
bytes are the cut's. -/
theorem fields_of (hA : At2 k m0 fsz Out' H c P g st rel) (hrs : c.rs[1]? = some (5, 216))
    (hw : ∀ w ∈ resW, w ∈ c.words) {d : MachineData}
    (he : ∀ i < 16, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)) :
    fieldOf d.dmem (reg m0 .rdi) 0 = 2 ^ 64 - 1 ∧ fieldOf d.dmem (reg m0 .rdi) 1 = bytecodeShape := by
  have hb1 : (c.envAt k g st.data).base 1 = reg m0 .rdi := by
    rw [Env.base_eq (b := g 5) (n := 216) (by show (c.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl)]
    exact hA.fixed.regs .rdi
  have hk : ∀ w ∈ resW, ∀ i < 8, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 w.off + BitVec.ofNat 64 i) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := fun w hw' i hi => by
    have hwn : w.n = 8 ∧ w.r = 1 ∧ w.off + 8 ≤ 16 := by
      simp only [resW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, he (w.off + i) (by omega)]
    have := hA.m.known w (hw w hw') i (by omega)
    rw [hwn.2.1, hb1] at this
    exact this
  have h0 := wordAt_bytes (x := BitVec.ofNat 64 18446744073709551615)
    (d := d.dmem) (a := reg m0 .rdi + BitVec.ofNat 64 0) (hk ⟨1, 0, 8, .lit 18446744073709551615⟩ (by simp [resW]))
  have h1 := wordAt_bytes (x := BitVec.ofNat 64 24)
    (d := d.dmem) (a := reg m0 .rdi + BitVec.ofNat 64 8) (hk ⟨1, 8, 8, .lit 24⟩ (by simp [resW]))
  refine ⟨?_, ?_⟩
  · show wordOf d.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 8 = _
    rw [h0.2]
    rfl
  · show wordOf d.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 = _
    rw [h1.2]
    rfl

/-- **`ProgramNewPostTab`'s failure**, at the return `d`: the runtime at `σ'` with the compiled program
given back and no block the function's; memory changed only where the failure may change it; the
slot's two words. -/
theorem post_of
    (herr : ∃ e, programNewE prog = .error e) {d : MachineData} {σ' : RtState}
    (hE : RtE rt σ0 m0 cbl true [] σ' d.dmem) (hdf : d.df = false) (hsv : SavedRel (rtRel (RlsE σ0 cbl)) m0 d)
    (hso : SameOutside m0.dmem d.dmem (PostR σ0 S m0 cbl))
    (hf : fieldOf d.dmem (reg m0 .rdi) 0 = 2 ^ 64 - 1 ∧ fieldOf d.dmem (reg m0 .rdi) 1 = bytecodeShape) :
    ProgramNewPostTab rt S σ0 cbs prog cbl m0 d := by
  obtain ⟨e, he⟩ := herr
  obtain ⟨hinv, hla, hgs, hown, htab, htf, hkl, hcbl, hnl, -, hnf, -, hhk⟩ := hE
  have hown' : ∀ p, σ'.own p → σ0.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions cbl p := hown
  refine ⟨⟨σ', hdf, htab, htf.2.2, htf.2.1, hnf, ?_⟩, hhk⟩
  rw [he]
  refine ⟨⟨rtPostFree_saved hsv fun _ h => h, hinv, hla, hso.mono fun p h => ?_, fun p hp => ?_, hgs⟩, hown', hf.1, hf.2,
    fun b hb h => by simpa using (hcbl b hb).mp h, hkl, hnl⟩
  · rcases h with h | h | (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (.inl h))))
    · exact .inr (.inr (.inl (.inl (.inr (.inr h)))))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
  · rcases hown' p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

end

/-! ## The model -/

/-- `encodeAll` fails on a program one of whose instructions `encode` rejects. -/
theorem encodeAll_error {l : List Op} (h : ∃ op ∈ l, ProverAsm.Model.Shim.encode op = none)
    (s : List Bool) : ∃ e, (ProverAsm.Model.Shim.encodeAll l).run s = .error e := by
  induction l generalizing s with
  | nil => obtain ⟨_, h, _⟩ := h; cases h
  | cons op l ih =>
    simp only [ProverAsm.Model.Shim.encodeAll, List.mapM_cons] at ih ⊢
    cases hop : ProverAsm.Model.Shim.encode op with
    | none => exact ⟨_, by simp [ProverAsm.Model.Shim.fail]; rfl⟩
    | some t =>
      obtain ⟨o, ho, hn⟩ := h
      rcases List.mem_cons.mp ho with rfl | ho
      · rw [hn] at hop; cases hop
      · obtain ⟨e, he⟩ := ih ⟨o, ho, hn⟩ s
        exact ⟨e, by simp [he]⟩

/-- **`Program::new` fails** on a program one of whose instructions `encode` rejects. -/
theorem programNewE_error {prog : List Op} (h : ∃ op ∈ prog, ProverAsm.Model.Shim.encode op = none) :
    ∃ e, programNewE prog = .error e := by
  obtain ⟨e, he⟩ := encodeAll_error h []
  refine ⟨e, ?_⟩
  unfold programNewE ProverAsm.Model.Shim.programNew
  rw [StateT.run'_eq, StateT.run_bind, he]
  rfl

end

end ProverX64V3Clmul.Shim.ProgramNew.Err
