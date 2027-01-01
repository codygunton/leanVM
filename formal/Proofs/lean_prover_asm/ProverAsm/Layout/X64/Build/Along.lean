module

public import ProverAsm.Layout.X64.Build.Start
public import ProverAsm.Layout.X64.Build.Entry
public import ProverAsm.Commit.X64.Keep.Call
public import Elf.X64.Sym.Cfg.Rt

/-!
# The build along its code before the first change of the pool

- `Along`: the runtime at `σ` in `d`, from the start's `σ0` in `m0`: it owns only what it owned or what was not data
  memory; all live
  blocks stay, and the new ones come from that memory; the hole is left alone; and each byte of data memory that is
  none of the runtime's, of the stack, of the frame and `IN_TASK`'s has its value.
  The pool, its threads and the read-only data are among these bytes, so `Along` says that they are as at the start.
- `Along.write`, `Along.call`: across code that writes in the frame, in `IN_TASK` or in a block handed out along the
  fragment, and
  across a call into the runtime.
- `keptRegions`: the regions of the cuts (S1's, `.LCPI325_0` and `.LCPI325_1`). All else is the cuts' outer memory
  (`OutA`), so a cut's frame speaks of
  its regions only. What the fragment writes elsewhere is in the cuts' facts.
- `AtB`: a cut of the fragment; what is `Loose` at the start may be unmapped.
- `callEffA`: a call into the runtime as a `CallEff`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime along the fragment** at `σ` in `d`, `IN_TASK` at `it`. -/
structure Along (rt : Runtime) (S : Nat) (σ0 : RtState) (it : BitVec 64) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop where
  rt : RtAt rt σ d.dmem
  own : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q
  live : ∀ b ∈ σ0.live, b ∈ σ.live
  new : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q
  threads : SameThreads σ0 σ
  hole : HoleKept m0 d
  kept : KeptOff σ0.own m0.dmem d.dmem
  fixed : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
      ¬ InRange it 1 q →
    d.dmem.get? q = m0.dmem.get? q

/-- The regions of the cuts at the start: S1's, `.LCPI325_0` and `.LCPI325_1`. -/
def keptRegions (it : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildRegions it m0 ++ [(addrOf ".LCPI325_0", 16), (addrOf ".LCPI325_1", 16)]

/-- The cuts' outer memory: all but their regions. -/
def OutA (it : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop := ¬ InRegions (keptRegions it m0) p

/-- What the fragment may leave unmapped, and what its runtime may own later. -/
abbrev LooseA (σ0 : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m0 : MachineData) : BitVec 64 → Prop :=
  Loose σ0 T sc.lines a.taken m0.dmem

end

/-- **At a cut `A` of the fragment.** -/
abbrev AtB [Host] (k : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (it : BitVec 64)
    (m0 : MachineData) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 8 (OutA it m0) (fun _ _ ↦ False) A P g st (rtRel (LooseA σ0 T sc a m0))

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb it : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 d d1 d2 : MachineData}

omit [Kraken.Labels] in
theorem unm_none {q : BitVec 64} (h : Unm m0 q) (hs : (m0.dmem.get? q).isSome) : False := by
  unfold Unm at h
  rw [Option.isNone_iff_eq_none.mp h] at hs
  cases hs

/-- What is not data memory along the fragment was the runtime's at the start or was not data memory then. -/
theorem Along.none (h : Along rt S σ0 it m0 σ d) {q : BitVec 64} (hn : (d.dmem.get? q).isNone) : σ0.own q ∨ Unm m0 q :=
    by
  by_cases ho : σ0.own q
  · exact .inl ho
  refine .inr ?_
  unfold Unm
  cases hs : m0.dmem.get? q with
  | none => rfl
  | some v =>
    have := h.kept q ho (by rw [hs]; rfl)
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **The start.** -/
theorem Along.start (h : RtPre rt S σ0 m0) : Along rt S σ0 it m0 σ0 m0 :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩, fun _ h ↦ .inl h, fun _ h ↦ h, fun _ h hn ↦ absurd h hn, ⟨rfl, rfl⟩, fun _ _ h ↦ h,
    fun _ _ h ↦ h, fun _ _ _ _ _ _ ↦ rfl⟩

/-- **Across writes** in `W`: data memory, none of the runtime's bytes and no GOT slot's, and each in the frame, in
`IN_TASK`, the runtime's at the
start or not data memory then. -/
theorem Along.write (h : Along rt S σ0 it m0 σ d) (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome ∧
      (Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ σ0.own q ∨ Unm m0 q)) : Along rt S σ0 it m0 σ d1 where
  rt := ProverX64V3Clmul.Runtime.RtAt.of_same h.rt hk hs (fun q hq ↦ (hW q hq).1) fun l hl i hi hq ↦
    (hW _ hq).2.1 l hl i hi (by unfold InRange; simp)
  own := h.own
  live := h.live
  new := h.new
  threads := h.threads
  hole q hq hn := by
    have h1 := h.hole q hq hn
    rw [hs q fun hw ↦ ?_]
    · exact h1
    · have := (hW q hw).2.2.1
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this
  kept q hn hm := hk q (h.kept q hn hm)
  fixed q hm hn hsc hf hi := by
    rw [hs q fun hw ↦ ?_]
    · exact h.fixed q hm hn hsc hf hi
    · rcases (hW q hw).2.2.2 with h1 | h1 | h1 | h1
      · exact hf h1
      · exact hi h1
      · exact hn h1
      · exact unm_none h1 hm

/-- **Across a call into the runtime** that is given nothing, entered at the frame's base with `Sr + 8 ≤ S` bytes. -/
theorem Along.call (h : Along rt S σ0 it m0 σ d1) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    (hpost : RtPost rt Sr σ σ' (fun _ ↦ False) d1 d2) (hl : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hn : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone)
        (hh : HoleKept d1 d2) :
    Along rt S σ0 it m0 σ' d2 := by
  obtain ⟨⟨-, hk⟩, hinv, hla, hso, how, hgs, hth⟩ := hpost
  refine ⟨⟨hinv, hla, hgs⟩, fun q hq ↦ ?_, fun b hb ↦ hl b (h.live b hb), fun b hb hb0 q hq ↦ ?_,
    ⟨hth.1.trans h.threads.1, hth.2.trans h.threads.2⟩, fun q h1 h2 ↦ hh q h1 (h.hole q h1 h2), fun q hn hm ↦ ?_,
        fun q hm hn hsc hf hi ↦ ?_⟩
  · rcases how q hq with h1 | h1 | h1
    · exact h.own q h1
    · exact h.none h1
    · exact h1.elim
  · by_cases hb1 : b ∈ σ.live
    · exact h.new b hb1 hb0 q hq
    · exact (hn b hb hb1 q hq).elim (h.own q) h.none
  · refine hk q (fun hx ↦ ?_) (h.kept q hn hm)
    rcases hx with hx | hx
    · exact (h.own q hx).elim hn fun hu ↦ unm_none hu hm
    · exact hx
  · rw [hso q fun hx ↦ ?_]
    · exact h.fixed q hm hn hsc hf hi
    · rcases hx with h1 | h1 | h1 | h1
      · exact (h.own q h1).elim hn fun hu ↦ unm_none hu hm
      · refine hsc (Fragment.callee_scratchRet hstk hSr hrsp ?_)
        unfold scratch at h1
        unfold scratchRet
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      · exact h1
      · exact (h.none h1).elim hn fun hu ↦ unm_none hu hm

/-! ## The regions of the cuts -/

/-- A byte of `labR`'s regions past its three statics is of the vtables and tables the fragment keeps. -/
theorem lab_fixed {x : Label × Nat × Nat} (hx : x ∈ labR.drop 3) {q : BitVec 64}
    (hq : InRange (addrOf x.1) x.2.2 q) :
    InRegions (vtableRegions buildVtables ++ buildRod) q := by
  have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
      InRange (addrOf l) 56 q → InRegions (vtableRegions buildVtables ++ buildRod) q :=
    fun l hl hin => ⟨(addrOf l, 56), List.mem_append_left _ (List.mem_map_of_mem
      (f := fun v : Label × Nat => (addrOf v.1, v.2))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))), hin⟩
  simp only [labR, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `GLOBAL_COLUMN_BASES`: one of the tables
    have hts : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
        buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
          tableFillTables ++ keccakPaddingTables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
    refine ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
      (f := fun t : Label × List UInt8 => ((Kraken.label! t.1).toBitVec, t.2.length)) hts)), ?_⟩
    dsimp only
    rw [hlen]
    exact hq
  all_goals exact vt _ (by simp) hq

/-- **A byte of `labR`'s regions** is one of the statics a dispatch reads (`TOPOLOGY`'s 20 bytes, `POOL`'s 12,
`GLOBAL_PANIC_COUNT`) or of the vtables and tables the fragment keeps. -/
theorem lab_in {x : Label × Nat × Nat} (hx : x ∈ labR) {q : BitVec 64}
    (hq : InRange (addrOf x.1) x.2.2 q) :
    (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) ∨
    InRegions (vtableRegions buildVtables ++ buildRod) q := by
  rcases List.mem_cons.1 (show x ∈ (topologyLabel, 80, 20) :: (poolLabel, 81, 12) :: (globalPanicCountLabel, 82, 8) ::
      labR.drop 3 from hx) with rfl | hx
  · exact .inl (.inl hq)
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inl (.inr (.inl hq))
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inl (.inr (.inr hq))
  exact .inr (lab_fixed hx hq)

/-- `.LCPI325_0`'s bytes are among `buildRod`'s. -/
theorem lcpi_rod {q : BitVec 64} (h : InRange (addrOf ".LCPI325_0") 16 q) :
    InRegions (vtableRegions buildVtables ++ buildRod) q := by
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
    ((Kraken.label! t.1).toBitVec, t.2.length)) hts)), h⟩

/-- `.LCPI325_1`'s 16 bytes are among `buildRod`'s. -/
theorem lcpi1_rod : (addrOf ".LCPI325_1", 16) ∈ buildRod :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 => ((Kraken.label! t.1).toBitVec,
      t.2.length))
    (a := (".LCPI325_1", LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))

/-- `BuildPre`'s tables. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreCore.tables (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) :
    ProverAsm.Statement.TablesAt m0 S
        (buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
      tableFillTables ++ keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `BuildPreAt.tables` from `BuildPreCore` (`BuildPreCore.tables`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.tables (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) :
    ProverAsm.Statement.TablesAt m0 S
        (buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
      tableFillTables ++ keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables) :=
  ProverAsm.Contract.Layout.BuildPreCore.tables (h := h.core)

/-- **`.LCPI325_1`'s 16 bytes** are a `LabOk` region. -/
theorem lcpi1_okCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) :
    LabOk σ0 S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf ".LCPI325_1") 16 :=
  lab_rodCore h hS (List.mem_append_right _ lcpi1_rod)
    (h.tables _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))).2.1

/-- `lcpi1_ok` from `BuildPreCore` (`lcpi1_okCore`). -/
theorem lcpi1_ok (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) :
    LabOk σ0 S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf ".LCPI325_1") 16 :=
  lcpi1_okCore (h := h.core) (hS := hS)

/-- The constants of the cuts are among `buildRod`'s. -/
theorem lcpi_back {r : BitVec 64 × Nat} (hr : r ∈ [(addrOf ".LCPI325_0", 16), (addrOf ".LCPI325_1", 16)])
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    InRegions (vtableRegions buildVtables ++ buildRod) q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact lcpi_rod hq
  · exact ⟨_, List.mem_append_right _ lcpi1_rod, hq⟩

theorem mem_back {q : BitVec 64} (h : InRegions (vtableRegions buildVtables ++ buildRod) q) :
    ∃ r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod, InRange r.1 r.2 q :=
        by
  obtain ⟨r, hr, hin⟩ := h
  exact ⟨r, (List.mem_append.1 hr).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h))
      (List.mem_append_right _), hin⟩

/-- **The cuts' regions at the start** are none of the runtime's, data memory, and above the stack that the fragment's
callees use. -/
theorem keep_offCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    ¬ σ0.own q ∧ (m0.dmem.get? q).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q := by
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  · exact b_offCore h hS ⟨r, hr, hin⟩
  · have hl : LabOk σ0 S (tb + addrOf inTaskDtpoffLabel) m0 r.1 r.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact lcpi0_okCore h hS
      · exact lcpi1_okCore h hS
    obtain ⟨-, hm, -, ho⟩ := hl
    obtain ⟨i, hi, rfl⟩ := inRange_eq hin
    exact ⟨(ho i hi).1, hm i hi, fun hb ↦ (ho i hi).2 (inRange_mono hb (by omega))⟩

/-- `keep_off` from `BuildPreCore` (`keep_offCore`). -/
theorem keep_off (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    ¬ σ0.own q ∧ (m0.dmem.get? q).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q :=
  keep_offCore (h := h.core) (hS := hS) (hq := hq)

/-- **The cuts' regions hold no byte that the runtime may get**: they are off the workers' lines and the blocks that
the fragment frees. -/
theorem keep_looseCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : ¬ LooseA σ0 T sc a m0 q := by
  obtain ⟨ho, hs, -⟩ := keep_offCore h hS hq
  have hF := h.frame
  have hrt := h.rtPre
  -- the lines are scratch regions, and live blocks when they are not empty
  have line : ∀ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → InRegions (sc.regions T) q :=
      fun i hi hin ↦
    ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
  have lineL : ∀ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → lineBlock
      (sc.lines i) ∈ σ0.live := fun i hi hin ↦
    (h.2.2.2.2.1.tls i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by
      unfold InRange lineBlock at hin
      simp only [h0, Nat.mul_zero, Nat.not_lt_zero] at hin)
  have tak : ∀ b ∈ a.taken, b ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) := fun b hb ↦ List.mem_append_left _
          (List.mem_append_right _ hb)
  suffices H : ¬ (∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) ∧ ¬ InRegions a.taken q by
    rintro ((h1 | h1 | h1) | h1)
    · exact ho h1
    · rw [Option.isNone_iff_eq_none.mp h1] at hs; cases hs
    · exact H.1 h1
    · exact H.2 h1
  have back : InRegions (vtableRegions buildVtables ++ buildRod) q →
      ¬ (∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) ∧ ¬ InRegions a.taken q :=
          fun hb ↦ by
    obtain ⟨r, hr, hin⟩ := mem_back hb
    exact ⟨fun ⟨i, hi, hl⟩ ↦ back_scratchCore h hr hin (line i hi hl), back_takenCore h hr hin⟩
  have rd : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] →
      InRange r.1 r.2 q →
      ¬ (∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) ∧ ¬ InRegions a.taken q := by
    intro r hr hin
    refine ⟨fun ⟨i, hi, hl⟩ ↦ h.scratchPre q (line i hi hl) ⟨r, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hr)), hin⟩,
      fun ⟨b, hb, hb'⟩ ↦ ?_⟩
    have hp := (List.pairwise_append.1 (List.pairwise_append.1 h.front_pw).1).2.2 r hr b hb
    exact Fragment.not_apart (h.read hr).1.1 (h.entry (List.mem_append_left _ (tak b hb))).1.1 hin hb' hp
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q →
      ¬ (∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) ∧ ¬ InRegions a.taken q := by
    intro l hl hin
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact ⟨fun ⟨i, hi, hx⟩ ↦ hrt.2.2.2.2.1.2.1 _ (lineL i hi hx) l hl j hj hx,
      fun ⟨b, hb, hx⟩ ↦ (h.entry (List.mem_append_left _ (tak b hb))).2.2 l hl j hj hx⟩
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  swap
  · exact back (lcpi_back hr hin)
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · have hfr : Fragment.InFrag m0 2888 q := hin
    refine ⟨fun ⟨i, hi, hl⟩ ↦ (hF.byte hfr).2 (line i hi hl), fun ⟨b, hb, hb'⟩ ↦ ?_⟩
    refine (region_offCore h (List.mem_append_left _ (tak b hb)) hb').1 ((entry_scratchCore h).2 ?_)
    rw [hF.inFrag_iff] at hfr
    omega
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rd (List.mem_append_right _ List.mem_cons_self) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · rcases lab_in hx hin with hs | hb
    · have := (hF.sharedApart.2.2.2.1 q (.inl (.inr (hs.imp_right fun hs ↦ hs.imp_right .inr)))).2.2.2
      exact ⟨fun ⟨i, hi, hl⟩ ↦ this ((fun ⟨r, hr, hin⟩ ↦ ⟨r, List.mem_append_left _ hr, hin⟩ : InRegions
          (sc.regions T) q → _) (line i hi hl)),
        fun ⟨b, hb, hb'⟩ ↦ this ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (by
          simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hb))))))), hb'⟩⟩
    · exact back hb
  · exact rd (by simp [buildReads]) hin

/-- `keep_loose` from `BuildPreCore` (`keep_looseCore`). -/
theorem keep_loose (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : ¬ LooseA σ0 T sc a m0 q :=
  keep_looseCore (h := h.core) (hS := hS) (hq := hq)

/-- What the runtime may get is outer memory. -/
theorem outA_looseCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : LooseA σ0 T sc a m0 q) : OutA (tb + addrOf inTaskDtpoffLabel) m0 q := fun hk ↦ keep_looseCore h hS hk hq

/-- `outA_loose` from `BuildPreCore` (`outA_looseCore`). -/
theorem outA_loose (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : LooseA σ0 T sc a m0 q) : OutA (tb + addrOf inTaskDtpoffLabel) m0 q :=
  outA_looseCore (h := h.core) (hS := hS) (hq := hq)

omit [Kraken.Labels] in
theorem loose_own {q : BitVec 64} (h : σ0.own q ∨ Unm m0 q) : LooseA σ0 T sc a m0 q :=
  .inl (h.imp_right .inl)

/-- A byte of a block handed out along the fragment is outer memory. -/
theorem freshK_out (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {b : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 b d)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : OutA (tb + addrOf inTaskDtpoffLabel) m0 q := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  exact outA_loose h hS (loose_own (hf.2.2.2.2 i hi))

omit [Kraken.Labels] in
/-- A handed-out block across a step that keeps it live and its bytes data memory. -/
theorem freshK_step {b : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 b d) (hl : b ∈ σ'.live) (hm : Mapped d1.dmem b.1 b.2) :
    FreshK σ0 σ' m0 b d1 := ⟨hl, hf.2.1, hm, hf.2.2.2⟩

/-- **A block an allocator handed out along the fragment.** -/
theorem freshK_handed (hla : LiveApart σ0 m0.dmem) (h : Along rt S σ0 it m0 σ d1) {p : BitVec 64} {n : Nat}
    (hH : Handed Sr σ σ' (fun _ ↦ False) d1 d2 p n) (hl : (p, n) ∈ σ'.live) (hn : 0 < n) : FreshK σ0 σ' m0 (p, n) d2 :=
        by
  have hby : ∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ Unm m0 (p + BitVec.ofNat 64 i) := fun i hi ↦ by
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact h.own _ h1
    · exact h.none h1
    · exact h1.elim
  refine ⟨hl, fun h0 ↦ ?_, hH.1, hH.2.1, hby⟩
  rcases hby 0 hn with h1 | h1
  · exact hla.1 _ h0 0 hn h1
  · exact unm_none h1 ((hla.2.2 _ h0).1 0 hn)

end

/-! ## At a cut -/

section
variable [Host] {k : Nat} {rt rt₀ : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **The frame's aligned slots at the cut `B` after an edge** from a cut of the fragment, `B`'s region 0 the frame
and its facts `frameAligned`, the ghost 17 kept. -/
theorem aligned_atCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {B : Cut2} (hrs : B.rs[0]? = some (17,
        2896)) (hb : B.bounds = frameAligned)
    {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  rw [hb]
  refine frameAligned_ok h.frame.1 h.frame.2.1 h.2.1 ?_
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hrs, Option.map_some, h17, Fragment.base17 hA]

/-- `aligned_at` from `BuildPreCore` (`aligned_atCore`). -/
theorem aligned_at (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {B : Cut2} (hrs : B.rs[0]? = some (17,
        2896)) (hb : B.bounds = frameAligned)
    {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 :=
  aligned_atCore (h := h.core) (hA := hA) (hrs := hrs) (hb := hb) (h17 := h17) (d := d)

omit [Host] in
/-- A call leaf's check bounds its writes. -/
theorem writes_of_callOk2 {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {B : Cut2} {p : Nat} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S' lim clim cp = true) : writesWithin S' lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- A frame byte may be written along the fragment. -/
theorem Along.inFragCore {it : BitVec 64} {d : MachineData}
    (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hr : Along rt S σ0 it m0 σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) : ¬ σ.own q ∧ GotApart q 1 ∧
        (d.dmem.get? q).isSome := by
  have hF := h.frame
  exact ⟨hF.not_own h.rtPre.1 hS (X := fun _ ↦ False) (fun _ h ↦ h.elim) (fun p h ↦
      (hr.own p h).elim .inl fun u ↦ .inr (.inl u)) hq,
    fun l hl i hi hin ↦ hF.gotApart l hl i hi (BarFix.one hin ▸ hq), hr.kept q (hF.byte hq).1
        (hF.isSome h.rtPre.1 hS hq)⟩

/-- `Along.inFrag` from `BuildPreCore` (`Along.inFragCore`). -/
theorem Along.inFrag {it : BitVec 64} {d : MachineData} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc
    a m0) (hS : 8 ≤ S)
    (hr : Along rt S σ0 it m0 σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) : ¬ σ.own q ∧ GotApart q 1 ∧
        (d.dmem.get? q).isSome :=
  Along.inFragCore h.core hS hr hq

/-- **A walk that writes only frame bytes.** -/
theorem Along.walkCore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data :=
  hr.write (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun q hq ↦ by
    have hf := Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) h.frame.noWrap hlim hq
    exact ⟨(hr.inFragCore h hS hf).1, (hr.inFragCore h hS hf).2.1, (hr.inFragCore h hS hf).2.2, .inl hf⟩

/-- `Along.walk` from `BuildPreCore` (`Along.walkCore`). -/
theorem Along.walk (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data :=
  Along.walkCore (h := h.core) (hS := hS) (hA := hA) (hrs := hrs) (hr := hr) (hm := hm) (hlim := hlim) (hw := hw)

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem Along.pre {it : BitVec 64} {d : MachineData} (hr : Along rt S σ0 it m0 σ d) (hrt : RtPre rt S σ0 m0)
    (hSr : Sr + 8 ≤ S)
    (hd : rspOf d = Fragment.fragBase m0) : RtPre rt Sr σ d :=
  Fragment.callee_rtPre_rt hrt hSr hd (KeptOff.rel hr.kept) hr.rt.1 hr.rt.2.1 hr.rt.2.2 hr.own

/-- **A call into the runtime** given nothing, entered at the frame's base with `Sr + 8 ≤ S` bytes, every byte of the
cut's regions one of the
start's (`keptRegions`): its `RtPost` as a `CallEff`. -/
theorem callEffACore (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' (fun _ ↦ False) st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List
        (Nat × Nat × Nat)} :
    CallEff (A.envAt k g st.data) (OutA (tb + addrOf inTaskDtpoffLabel) m0) m0 B g' p clim
      (fun q ↦ σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel
          (LooseA σ0 T sc a m0)) := by
  have hS8 : 8 ≤ S := by omega
  have hsc : ∀ q, scratch st1.data Sr q → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q := fun q hq ↦
    (Fragment.callee_scratch h.rtPre.1 hSr hrsp hq).1
  refine CallEff.of_rt_in hpost ((KeptOff.rel hr.kept).mono_rt fun q hq ↦ loose_own (.inl hq)) (fun q hq ↦ .inl
      (loose_own (hr.own q hq)))
    (fun q hq ↦ .inl (outA_looseCore h hS8 hq)) (fun q hq ↦ .inl fun hk ↦ (keep_offCore h hS8 hk).2.2 (hsc q hq))
        (fun _ h ↦ h.elim)
    (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)) fun r b n hb i hi ↦ ?_
  have hk := keep_offCore h hS8 (hreg r b n hb i hi)
  exact fun hx ↦ hx.elim (fun ho ↦ (hr.own _ ho).elim hk.1 fun hu ↦ unm_none hu hk.2.1) fun hs ↦ hk.2.2 (hsc _ hs)

/-- `callEffA` from `BuildPreCore` (`callEffACore`). -/
theorem callEffA (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' (fun _ ↦ False) st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List
        (Nat × Nat × Nat)} :
    CallEff (A.envAt k g st.data) (OutA (tb + addrOf inTaskDtpoffLabel) m0) m0 B g' p clim
      (fun q ↦ σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel
          (LooseA σ0 T sc a m0)) :=
  callEffACore (h := h.core) (hSr := hSr) (hA := hA) (hreg := hreg) (hm := hm) (hrsp := hrsp) (hr := hr) (hpost := hpost)

omit [Host] in
/-- A region of `labR` at its label is one of the start's. -/
theorem lab_mem [Kraken.Labels] {it : BitVec 64} {m : MachineData} {q : Label × Nat × Nat} (hq : q ∈ labR) :
    ((Kraken.Labels.label! q.1).toBitVec, q.2.2) ∈ buildRegions it m :=
  List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun q : Label × Nat × Nat => (addrOf q.1, q.2.2)) hq))

/-- **S1's regions**, the first 19 of a cut's, over the start's ghosts 18, 19 and 56 and `labR`'s labels, are regions
of
the start. -/
theorem s1_region_mem {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {rest : List (Nat × Nat)}
    (hrs : A.rs = rs1 ++ rest) (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel) {r : Nat}
    (hr19 : r < 19) {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) :
    (b, n) ∈ buildRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
  have hb := ProverAsm.Commit.X64.Keep.base_of_get hr
  have hr' := hr
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] at hr'
  match r, hr' with
  | 0, hr' =>
    cases hr'
    rw [← hb, ProverAsm.Commit.X64.Keep.base0 hA (by rw [hrs]; rfl)]
    exact List.mem_cons_self
  | 1, hr' =>
    cases hr'
    rw [hg.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | 2, hr' =>
    cases hr'
    rw [hg.2.1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | 3, hr' =>
    cases hr'
    rw [← hb, hA.m.labels (gotLabel "malloc") 3 (by show A.labels.lookup (gotLabel "malloc") = some 3; rw [hl]; rfl)]
    simp [buildRegions, gotAddr]
  | 4, hr' =>
    cases hr'
    rw [hg.2.2]
    simp [buildRegions]
  | 5, hr' =>
    cases hr'
    rw [← hb, hA.m.labels (gotLabel "free") 5 (by show A.labels.lookup (gotLabel "free") = some 5; rw [hl]; rfl)]
    simp [buildRegions, gotAddr, gotS1]
  | 6, hr' =>
    cases hr'
    rw [← hb, hA.m.labels (gotLabel "syscall") 6
      (by show A.labels.lookup (gotLabel "syscall") = some 6; rw [hl]; rfl)]
    simp [buildRegions, gotAddr, gotS1]
  | 7, hr' =>
    cases hr'
    rw [← hb, hA.m.labels (gotLabel "memset") 7
      (by show A.labels.lookup (gotLabel "memset") = some 7; rw [hl]; rfl)]
    simp [buildRegions, gotAddr, gotS1]
  | 8, hr' =>
    cases hr'
    rw [← hb, hA.m.labels (gotLabel "memcpy") 8
      (by show A.labels.lookup (gotLabel "memcpy") = some 8; rw [hl]; rfl)]
    simp [buildRegions, gotAddr, gotS1]
  | 9, hr' =>
    cases hr'
    rw [← hb, hA.m.labels topologyLabel 9 (by show A.labels.lookup topologyLabel = some 9; rw [hl]; rfl)]
    exact lab_mem (q := (topologyLabel, 80, 20)) (by decide)
  | 10, hr' =>
    cases hr'
    rw [← hb, hA.m.labels poolLabel 10 (by show A.labels.lookup poolLabel = some 10; rw [hl]; rfl)]
    exact lab_mem (q := (poolLabel, 81, 12)) (by decide)
  | 11, hr' =>
    cases hr'
    rw [← hb, hA.m.labels globalPanicCountLabel 11
      (by show A.labels.lookup globalPanicCountLabel = some 11; rw [hl]; rfl)]
    exact lab_mem (q := (globalPanicCountLabel, 82, 8)) (by decide)
  | 12, hr' =>
    cases hr'
    rw [← hb, hA.m.labels globalColumnBasesLabel 12
      (by show A.labels.lookup globalColumnBasesLabel = some 12; rw [hl]; rfl)]
    exact lab_mem (q := (globalColumnBasesLabel, 76, 48)) (by decide)
  | 13, hr' =>
    cases hr'
    rw [← hb, hA.m.labels arithVtableLabel 13 (by show A.labels.lookup arithVtableLabel = some 13; rw [hl]; rfl)]
    exact lab_mem (q := (arithVtableLabel, 71, 56)) (by decide)
  | 14, hr' =>
    cases hr'
    rw [← hb, hA.m.labels setVtableLabel 14 (by show A.labels.lookup setVtableLabel = some 14; rw [hl]; rfl)]
    exact lab_mem (q := (setVtableLabel, 72, 56)) (by decide)
  | 15, hr' =>
    cases hr'
    rw [← hb, hA.m.labels derefVtableLabel 15 (by show A.labels.lookup derefVtableLabel = some 15; rw [hl]; rfl)]
    exact lab_mem (q := (derefVtableLabel, 73, 56)) (by decide)
  | 16, hr' =>
    cases hr'
    rw [← hb, hA.m.labels jumpVtableLabel 16 (by show A.labels.lookup jumpVtableLabel = some 16; rw [hl]; rfl)]
    exact lab_mem (q := (jumpVtableLabel, 74, 56)) (by decide)
  | 17, hr' =>
    cases hr'
    rw [← hb, hA.m.labels keccakVtableLabel 17 (by show A.labels.lookup keccakVtableLabel = some 17; rw [hl]; rfl)]
    exact lab_mem (q := (keccakVtableLabel, 75, 56)) (by decide)
  | 18, hr' =>
    cases hr'
    rw [hA.fixed.regs .r12]
    exact List.mem_append_right _ List.mem_cons_self
  | _ + 19, _ => omega

/-- **A byte of S1's regions** (the frame, `buildReads`, the GOT slots, `IN_TASK`'s byte, over the start's ghosts
17 to 20 and 56 and R12's, `labR`'s at their labels), the first 19 of a cut's, is one of the start's. -/
theorem s1_regionOf {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) {rest : List (Nat × Nat)}
    (hrs : A.rs = rs1 ++ rest)
    (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
        g 56 = tb + addrOf inTaskDtpoffLabel) {r : Nat}
    (hr19 : r < 19) {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) :=
  ⟨(b, n), s1_region_mem hA hrs hl hg hr19 hr, ProverAsm.Commit.X64.inRange_add b hi⟩

/-- **A byte of S1's cuts' regions** is one of the start's. -/
theorem s1_region {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs = rs1)
    (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  have hr19 : r < 19 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    rwa [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions, List.length_map, hrs] at this
  obtain ⟨x, hx, hin⟩ := s1_regionOf (rest := []) hA (by rw [hrs, List.append_nil]) hl hg hr19 hr hi
  exact ⟨x, List.mem_append_left _ hx, hin⟩

end

end

end ProverAsm.Layout.X64.Build
