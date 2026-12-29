module

public import ProverAsm.Layout.X64.Build.S2BKit
public import ProverAsm.Commit.X64.Absorb.ASink

/-!
# `split_stack` (S2): the data that no code of the build writes

`Quiet q`: a byte of data memory at the start that neither the fragment's code, nor the runtime, nor a dispatch
writes. So it has its value at each later point (`Quiet.same`), a cut's read-only region of such bytes is `Fresh2`
(`fresh2_quiet`), and no block handed out holds it.

`split_stack` reads two such ranges: the layout's placements (the buffer of its `Vec` at `72`) from `c839` on, long
after the fragment has written its frame (`BuildPre` makes that buffer inputs off the frame, `PlByte`), and the
constants of `buildRod` (`quiet_rod`). The outer memory of the cuts of the placements is without the first (`OutP`):
`AtP.toQ` and `AtQ.toP` go to it and back.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees (OptPlacementAt)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Statement (tableRegions vtableRegions tlsIndexRegions)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σs σ : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 d : MachineData}

/-- **A byte that no code of the build writes**, `IN_TASK` at `it`. -/
structure Quiet (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (it : BitVec 64)
    (m0 : MachineData) (q : BitVec 64) :
    Prop where
  some : (m0.dmem.get? q).isSome
  own : ¬ σs.own q
  stack : ¬ scratchRet m0 S q
  frame : ¬ Fragment.InFrag m0 2888 q
  task : ¬ InRange it 1 q
  dispatch : ¬ DispatchMem S σs pool wp T sc m0 q

/-- **It has its value at each later point.** -/
theorem Quiet.same {it q : BitVec 64} (hq : Quiet S σs T pool wp sc it m0 q) (P : PastAt cold rt S σs T pool wp cell sc
    a it m0 σ d) :
    d.dmem.get? q = m0.dmem.get? q := P.same q fun h => h.elim hq.dispatch fun h => h.elim hq.frame hq.task

omit [Kraken.Labels] in
theorem src_quiet {q : BitVec 64} (hs : σs.own q ∨ Unm m0 q) (h1 : ¬ σs.own q) (h2 : (m0.dmem.get? q).isSome) : False :=
  hs.elim h1 fun hu => unm_none hu h2

theorem Quiet.notOwn {it q : BitVec 64} (hq : Quiet S σs T pool wp sc it m0 q) (P : PastAt cold rt S σs T pool wp cell
    sc a it m0 σ d) :
    ¬ σ.own q := fun ho => src_quiet (P.own q ho) hq.own hq.some

/-- No block handed out along the fragment holds it. -/
theorem Quiet.notFresh {it q : BitVec 64} (hq : Quiet S σs T pool wp sc it m0 q) {x : BitVec 64 × Nat}
    (hf : FreshK σs σ m0 x d)
    (hin : InRange x.1 x.2 q) : False := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hin
  exact src_quiet (hf.2.2.2.2 i hi) hq.own hq.some

/-- No walk of the fragment writes it. -/
theorem Quiet.notWr {it q : BitVec 64} (hq : Quiet S σs T pool wp sc it m0 q) {g : Nat → BitVec 64}
    (hw : Wr σs σ it m0 g d q) : False :=
  hw.elim hq.frame fun hw => hw.elim hq.task fun ⟨_, hb, hin⟩ => hq.notFresh hb.1.1 hin

/-- **A byte of a table or of a constant of `buildRod`.** -/
theorem quiet_rod (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hm : (m0.dmem.get? q).isSome) : Quiet S σs T pool wp sc
        (tb + addrOf inTaskDtpoffLabel) m0 q := by
  have hr' : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      buildRod := List.mem_append_right _ hr
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := back_byte h hS8 hr' hq
  refine ⟨hm, h1, h2, h3, h4, ?_⟩
  rintro (hs | ho | hu | hp | ⟨i, hi, hc | hl⟩ | ho | hu)
  · refine h2 ?_
    unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · exact h1 ho
  · exact unm_none hu hm
  · exact h5 (hp.elim (fun hp => .inl (.inl hp)) fun hp => lateMem_bytes hp.1 hp.2)
  · exact back_scratch h hr' hq ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hc⟩
  · exact back_scratch h hr' hq ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  · exact h1 ho
  · exact unm_none hu hm

/-- **The arguments' bytes** (`BuildPre`'s clause on `a.inputs`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.inputs
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬ σs.own p ∧ ¬ scratchRet m0 S p ∧
      (InRange (rspOf m0) proveBuildLoc.frameBytes p → InRange (proveBuildLoc.layout m0) 208 p) ∧
      ¬ PoolLate σs pool wp T sc.tbs m0.dmem p ∧ ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧
      ¬ InRegions (tableRegions (buildTables ++ blockLanesTables ++ runRodata ++
        ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
        (addrOf gPowTablesLabel, 56)]) p ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 p hp

/-- **A byte of the layout's placements' buffer**: an input off the frame, data memory at the start. -/
def PlByte (a : BuildArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  a.inputs q ∧ ¬ InRange (rspOf m0) proveBuildLoc.frameBytes q ∧ (m0.dmem.get? q).isSome

/-- **No placements' byte is the frame's.** -/
theorem plByte_notFrag (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {q : BitVec 64}
    (hq : PlByte a m0 q) : ¬ Fragment.InFrag m0 2888 q := by
  intro hf
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  rw [hF.inFrag_iff] at hf
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · apply (h.inputs hq.1).2.1
    have hsub := Fragment.sub_toNat hS0
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub]
    omega
  · apply hq.2.1
    have hnw := hF.noWrap
    unfold NoWrap at hnw
    rw [Fragment.fragBase_toNat hF.1] at hnw
    rw [Sym.inRange_iff (by show _ + 2888 ≤ _; omega)]
    exact ⟨by omega, hf.2⟩

/-- **A placements' byte is one that no code of the build writes.** -/
theorem quiet_pl (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {q : BitVec 64}
    (hq : PlByte a m0 q) :
    Quiet S σs T pool wp sc (tb + addrOf inTaskDtpoffLabel) m0 q := by
  have hi := h.inputs hq.1
  refine ⟨hq.2.2, hi.1, hi.2.1, plByte_notFrag h hS8 hq, hi.2.2.2.2.2.2.2, ?_⟩
  rintro (hs | ho | hu | hp | ⟨i, hT, hc | hl⟩ | ho | hu)
  · refine hi.2.1 ?_
    unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · exact hi.1 ho
  · exact unm_none hu hq.2.2
  · exact hi.2.2.2.1 hp
  · exact hi.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hT, List.mem_cons_self⟩, hc⟩
  · exact hi.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hT, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  · exact hi.1 ho
  · exact unm_none hu hq.2.2

/-- **The outer memory of the cuts of the placements**: all but the start's regions and the placements. -/
def OutP (a : BuildArgs) (it : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop := OutA it m0 q ∧ ¬ PlByte a m0 q

theorem outP_ok (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) :
    OutOk S σs m0 (OutP a (tb + addrOf inTaskDtpoffLabel) m0) :=
  ⟨fun q hq => ⟨(outA_ok h hS8).own q hq, fun hp => src_quiet hq (h.inputs hp.1).1 hp.2.2⟩,
    fun q hq => ⟨(outA_ok h hS8).stack q hq, fun hp => (h.inputs hp.1).2.1 (below_ret hq)⟩⟩

/-- **The placements `pl` at `b`**, 24 bytes each, their bytes `PlByte`s. -/
def PlAt (a : BuildArgs) (m0 : MachineData) (b : BitVec 64) (pl : List (Option LeanVM.Protocol.Verifier.Placement))
    (d : DataMem) : Prop :=
  NoWrap b (24 * pl.length) ∧ (∀ q, InRange b (24 * pl.length) q → PlByte a m0 q) ∧
    ∀ i (hi : i < pl.length), OptPlacementAt d (off b (24 * i)) pl[i]

omit [Kraken.Labels] in
theorem inR2 (a : BitVec 64) {k j n : Nat} (h : k + j < n) : InRange a n
    (a + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  rw [add_ofNat_add]
  exact inR a h

omit [Kraken.Labels] in
/-- `PlAt` across memory that keeps its bytes. -/
theorem PlAt.keep {b : BitVec 64} {pl : List (Option LeanVM.Protocol.Verifier.Placement)} {d d' : DataMem}
    (h : PlAt a m0 b pl d) (hag : ∀ q, PlByte a m0 q → d'.get? q = d.get? q) : PlAt a m0 b pl d' := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hw : ∀ o, o + 8 ≤ 24 → ∀ j < 8, d'.get? (off b (24 * i + o) + BitVec.ofNat 64 j) =
      d.get? (off b (24 * i + o) + BitVec.ofNat 64 j) := fun o ho j hj => hag _ (h.2.1 _ (by
    have : i + 1 ≤ pl.length := hi
    exact inR2 (n := 24 * pl.length) b (show 24 * i + o + j < 24 * pl.length by omega)))
  have ho : ∀ o, off (off b (24 * i)) o = off b (24 * i + o) := fun o => by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : ∀ j < 8, d'.get? (off b (24 * i) + BitVec.ofNat 64 j) = d.get? (off b (24 * i) + BitVec.ofNat 64 j) :=
    fun j hj => by simpa using hw 0 (by omega) j hj
  have hpi := h.2.2 i hi
  revert hpi
  cases pl[i] with
  | none => exact fun hp => ProverAsm.Runtime.usizeAt_congr hp h0
  | some p =>
    rintro ⟨h1, h2, h3⟩
    refine ⟨ProverAsm.Runtime.usizeAt_congr h1 h0, ?_, ?_⟩
    · rw [ho] at h2 ⊢
      exact ProverAsm.Runtime.usizeAt_congr h2 (hw 8 (by omega))
    · rw [ho] at h3 ⊢
      exact ProverAsm.Runtime.usizeAt_congr h3 (hw 16 (by omega))

/-- **A cut's last region of such bytes**, read-only and not born, is `Fresh2`: the cut's regions that are not
read-only are the frame, `IN_TASK` and blocks handed out along the fragment. -/
theorem fresh2_quiet {it : BitVec 64} {Out : BitVec 64 → Prop} {B : Cut2} {g g' : Nat → BitVec 64} {p : Nat}
    (hlen : B.rs.length = p + 1)
    (hborn : p ∉ B.born) (hro : p ∈ B.ro) {x : BitVec 64 × Nat} (hb : (B.regions g')[p]? = some x)
        (hnw : NoWrap x.1 x.2) (hpos : 0 < x.2)
    (hq : ∀ q, InRange x.1 x.2 q → Quiet S σs T pool wp sc it m0 q) (P : PastAt cold rt S σs T pool wp cell sc a it m0 σ
    d)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) → r2 ∉ B.ro → 0 < n2 ∧ ∀ q,
        InRange b2 n2 q → Wr σs σ it m0 g d q)
    (hout : ∀ q, InRange x.1 x.2 q → ¬ Out q) : Fresh2 m0 d Out B g' p := by
  intro r hr b n hrb
  have hrp : r = p := by
    rcases Nat.lt_or_ge r (p + 1) with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hrb
      cases hrb
  subst hrp
  rw [hb, Option.some.injEq] at hrb
  subst hrb
  refine ⟨fun i hi => ?_, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i hi => hout _ (inR _ hi),
      fun hx => absurd hx hborn⟩
  · rw [(hq _ (inR _ hi)).same P]
    exact (hq _ (inR _ hi)).some
  · obtain ⟨hn2, hw⟩ := hreg r2 b2 n2 hne hb2 (hro2.resolve_left fun hx => hx hro)
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    exact (hq _ (inR _ hi)).notWr (hw _ (by rw [hj']; exact inR _ hj))

/-- **The regions of a cut of the placements up to the allocations' that are not read-only** are the frame, `IN_TASK`
and the allocated `Vec` buffers. -/
theorem regB_wr {B : Cut2} {g' : Nat → BitVec 64} {xs : List (Nat × Nat)}
    (hBr : B.rs = rsB xs) (hro : ∀ r ∈ roD, r ∈ B.ro) (h17 : g' 17 = Fragment.fragBase m0)
        (h56 : g' 56 = tb + addrOf inTaskDtpoffLabel)
    (hb : VecBlks σs m0 true true g' σ d) {r : Nat} (hr : r < rD + 2) {b : BitVec 64} {n : Nat}
        (hrb : (B.regions g')[r]? = some (b, n))
    (hnr : r ∉ B.ro) : 0 < n ∧ ∀ q, InRange b n q → Wr σs σ (tb + addrOf inTaskDtpoffLabel) m0 g' d q := by
  rw [Cut.regions_get, hBr, rsB_lt xs hr] at hrb
  have hcase : ∀ r < rD + 2, r ∉ roD → r = 0 ∨ r = 4 ∨ r = rD ∨ r = rD + 1 := by decide
  rcases hcase r hr (fun hx => hnr (hro r hx)) with rfl | rfl | rfl | rfl
  · rw [show (rsS2 true true)[0]? = some (17, 2896) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      h17] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    exact ⟨by decide, fun q hq => .inl hq⟩
  · rw [show (rsS2 true true)[4]? = some (56, 1) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      h56] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    exact ⟨by decide, fun q hq => .inr (.inl hq)⟩
  · rw [show (rsS2 true true)[rD]? = some (98, 864) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    exact ⟨by decide, fun q hq => .inr (.inr ⟨_, hb.1 rfl, hq⟩)⟩
  · rw [show (rsS2 true true)[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb
    obtain ⟨rfl, rfl⟩ := hrb
    exact ⟨by decide, fun q hq => .inr (.inr ⟨_, hb.2 rfl, hq⟩)⟩

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The layout's placements at the start**: the pointer of its `Vec` at `72` (the start's ghost 40), the
placements `PlAt` there, at most the `Vec`'s capacity. -/
theorem start_pl (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    PlAt a m0 (g 40) a.layout.placements m0.dmem := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + 80) =
      off (off (proveBuildLoc.layout m0) 72) 8 := by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + 80 - 8 = 2432 + 72 + 8 by omega]
    unfold off
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    rfl
  obtain ⟨-, -, -, -, ⟨-, -, -, ⟨p, ⟨cap, hc0, hp8, hl16, hle, -⟩, hpl⟩, -⟩⟩ := h.args
  have h40 : g 40 = p := by
    rw [hσ 40 (by omega) (by omega), show sv σ0 40 = .load 0 2520 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := p.toNat.toUInt64) ?_).trans ?_
    · rw [show (2520 : Nat) = 2440 + 80 from rfl, ha]
      exact hp8.2
    · simp
  have hvb : vecBlock m0.dmem (off (proveBuildLoc.layout m0) 72) 24 = (p, 24 * cap) := by
    unfold vecBlock
    rw [ProverAsm.Commit.X64.Absorb.usizeAt_wordOf hp8, ProverAsm.Commit.X64.Absorb.usizeAt_wordOf hc0,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hm, hnw, hin⟩ := h.placements
  rw [hvb] at hm hnw hin
  have hlen : 24 * a.layout.placements.length ≤ 24 * cap := Nat.mul_le_mul_left _ hle
  rw [h40]
  refine ⟨Nat.le_trans (Nat.add_le_add_left hlen _) hnw, fun q hq => ?_, hpl⟩
  have hq' := inRange_mono hq hlen
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
  exact ⟨(hin _ hq').1, (hin _ hq').2, hm j hj⟩

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st
      : MachineState}

/-- **At a cut of the placements** `A` with the facts `X`. -/
abbrev AtQ (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (A : Cut2) (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (g : Nat → BitVec 64)
        (st : MachineState) : Prop :=
  AtO (OutP a (tb + addrOf inTaskDtpoffLabel) m0) cold rt S σs T pool wp cell sc a k tb m0 A X g st

/-- **The placements out of the outer memory**: no code before has written them. The cut's born regions are blocks
handed out. -/
theorem AtP.toQ (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → FreshK σs σ m0 (b, n) st.data) :
    AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st := by
  obtain ⟨-, -, σ, P, -, hx⟩ := id hA.p
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, fun q hq => ?_,
      fun r b n hr hn i hi ho => hA.outer r b n hr hn i hi ho.1,
    fun r hr b n hrb i hi => (hA.born r hr b n hrb i hi).imp_left fun ho =>
      ⟨ho, fun hp => (quiet_pl h hS8 hp).notFresh (hb σ hx r hr b n hrb) (inR _ hi)⟩, hA.p⟩
  by_cases hp : PlByte a m0 q
  · exact (quiet_pl h hS8 hp).same P
  · exact hA.frame q fun hw => hq (hw.imp_right fun hw => hw.imp_right fun hw => hw.imp_left fun ho => ⟨ho, hp⟩)

/-- **The placements back in the outer memory**, at a cut whose other regions are the start's. -/
theorem AtQ.toP (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hk : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i)) :
    AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame.mono fun _ hw => hw.imp_right fun hw => hw.imp_right fun hw =>
      hw.imp_left (·.1),
    fun r b n hr hn i hi ho => ho (hk r b n hr hn i hi), fun r hr b n hrb i hi => (hA.born r hr b n hrb i hi).imp_left
        (·.1), hA.p⟩

end

end

end ProverAsm.Layout.X64.Build
