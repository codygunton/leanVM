module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30Pre
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps40
import Mathlib.Tactic.Ring
import Elf.X64.Sym.Cfg.RtPost

/-!
# The segment worker (x86-64): `walk::<Segment>`'s call (node 30)

`atW_step`: from `atW`, the call of `walk::<Segment>` on segment `cc`'s start, by its contract
(`SegWalkSpec`), to `postWalk` (`PpW`, the walk's end in the frame's objects) or a stop.

- `Mid.walk`: the segment's facts after the walk, its blocks the walk's new ones, the error's and
  the cursors';
- `resG_of`: the result's ghosts (frame 784 on) decide `ResG`;
- `fw_of`: the frame's words at the call, past the return address.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt InRegions Region LiveSwap)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The segment after the walk -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T} (he : c.Entry) {cc : Nat}
  (hlo : c.lo ≤ cc) (hhi : cc < c.hi)
include he hlo hhi

omit he hlo hhi in
/-- **`TABLE`'s memory after the walk** took it from `tb` to `tb'` (`TableStep`, its new blocks
`tn`): `TABLE`'s memory at the entry, a block of the table the done walks built, or one of `tn`. -/
theorem Mid.tableMem' {σ' : RtState} {bl0 : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (hmid : Mid c cc σ' bl0 xb F d)
    {tb tb' : Option Hints.GPowHdr} {tn : List Region} (htb : Hints.DlogTableAt σ' d.dmem tb)
    (hst : Hints.TableStep tb tb') (htn : tn = Hints.tableNew tb tb') {q : BitVec 64}
    (hq : Hints.TableMem tb' q) :
    c.TabW q ∨ (∃ b ∈ bl0 tabIdx, InRange b.1 b.2 q) ∨ InRegions tn q := by
  rcases hq with hin | ⟨g, rfl, b, hb, hin⟩
  · exact (hmid.tableMem htb (.inl hin)).elim .inl fun h ↦ .inr (.inl h)
  · cases tb with
    | none => exact .inr (.inr ⟨b, by rw [htn]; exact hb, hin⟩)
    | some g0 =>
      have e : some g = some g0 := hst rfl
      cases e
      exact (hmid.tableMem htb (.inr ⟨g, rfl, b, hb, hin⟩)).elim .inl fun h ↦ .inr (.inl h)

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] he hlo hhi in
/-- A byte data memory at the entry and not the runtime's is not what it may hand out. -/
theorem not_heapish_of {q : BitVec 64} (hm : (c.m0.dmem.get? q).isSome) (ho : ¬c.σ.own q) :
    ¬c.fr.Heapish q := fun h ↦ h.elim ho fun h ↦ by
  have h' : (c.m0.dmem.get? q).isNone := h
  rw [Option.isNone_iff_eq_none.mp h'] at hm
  exact absurd hm (by simp)

omit hlo in
/-- **`TABLE`'s memory at the entry and the table's blocks are off the done segments' own
footprint** (`SegFoot`). -/
theorem Mid.tab_notSegFoot {σ' : RtState} {bl0 : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (hmid : Mid c cc σ' bl0 xb F d) {q : BitVec 64}
    (hq : c.TabW q ∨ ∃ b ∈ bl0 tabIdx, InRange b.1 b.2 q) : ¬SegFoot c cc bl0 q := by
  have wNot : ∀ {c'}, c.lo ≤ c' → c' < cc →
      (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q) → c.W q :=
    fun h1 h2 h ↦ h.elim (fun h ↦ .inl ⟨_, h1, Nat.lt_trans h2 hhi, h⟩)
      fun h ↦ .inr ⟨_, h1, Nat.lt_trans h2 hhi, owned_own he h1 (Nat.lt_trans h2 hhi) h⟩
  rcases hq with hT | ⟨b, hb, hin⟩
  · obtain ⟨hm, hno, -, hnw⟩ := he.tabW hT
    rintro (⟨c', h1, h2, h⟩ | ⟨b, hb, hin⟩ | hK | hR)
    · exact hnw (wNot h1 h2 h)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact not_heapish_of hm hno
        (hmid.rt.heapish (List.mem_append_right _ (List.mem_append_left _ hb)) i hi)
    · obtain ⟨tb, h0, hm'⟩ := hT
      exact (he.readsOk q hK).2 tb h0 hm'
    · exact (kitRo_safe he hR).2.2.2.2 hT
  · have hH := hmid.tab_heapish hb hin
    rintro (⟨c', h1, h2, h⟩ | hs | hK | hR)
    · have hw := wNot h1 h2 h
      exact not_heapish_of (he.wMapped q hw) (he.wOk q hw).2.1 hH
    · exact hmid.tabApart q hs ⟨b, hb, hin⟩
    · obtain ⟨hm, hno, -⟩ := he.rOk q (.inr (.inl hK))
      exact not_heapish_of hm hno hH
    · exact (kitRo_safe he hR).not_heapish hH

/-- **The segment's facts after `walk::<Segment>`**, called from the frame's base with the
segment's blocks `bw ++ cb`, the walk's `bw`: its writes in the frame, `bw`, segment `cc`'s own
cells and `TABLE`'s memory (`hwc`); the runtime from `σ'` to `σ''` as `SegWalkPost` says, the
walk's blocks `bw` swapped for `bl' ++ eb` and the table's new blocks `tn`, `TABLE` from `tb` to
`tb'`; segment `cc`'s own cells then `F'`. The table's blocks grow by `tn`. -/
theorem Mid.walk {σ' σ'' : RtState} {bl0 : Nat → List Region} {bw cb bl' eb tn : List Region}
    {F F' : Option (Nat → Cell)} {tb tb' : Option Hints.GPowHdr} {d1 d2 : MachineData}
    (hmid : Mid c cc σ' bl0 (bw ++ cb) F d1)
    (hrsp : rspOf d1 = c.fr.base) {W : BitVec 64 → Prop}
    (hwc : ∀ q, W q → InRange c.fr.base frameSize q ∨ InRegions bw q ∨
      OwnCells (seg0 c.s c.p c.bs cc) c.pg c.n q ∨ Hints.TableMem tb' q)
    (hpost : RtPost c.rt c.S σ' σ'' W d1 d2) (hk2 : Kept d1.dmem d2.dmem)
    (hown : ∀ q, σ''.own q → σ'.own q ∨ (d1.dmem.get? q).isNone ∨ InRegions bw q)
    (hsw : LiveSwap σ' σ'' bw (bl' ++ eb ++ tn))
    (hdj : ProverAsm.Statement.TranscriptTier.Disjoint (bl' ++ eb ++ tn))
    (hpos : ∀ b ∈ bl' ++ eb, 0 < b.2)
    (hnew : ∀ b ∈ bl' ++ eb ++ tn, b ∈ bw ∨ Handed c.S σ' σ'' (InRegions bw) d1 d2 b.1 b.2)
    (htb : Hints.DlogTableAt σ' d1.dmem tb) (htb' : Hints.DlogTableAt σ'' d2.dmem tb')
    (hst : Hints.TableStep tb tb') (htn : tn = Hints.tableNew tb tb')
    (hcells : ∀ F'', F' = some F'' → ∀ k < pageCells * c.n,
      segOwn (seg0 c.s c.p c.bs cc) k = true → CellAt d2.dmem (cellAddr c.pg k) (F'' k))
    (hh : HoleKept d1 d2) :
    Mid c cc σ'' (tabGrow bl0 tn) (bl' ++ eb ++ cb) F' d2 := by
  have hcc : cc ≤ tabIdx := Nat.le_trans hhi.le hi_le_tabIdx
  have hxb : ∀ b ∈ bw ++ cb, b ∈ bw ++ cb ++ doneBlocks bl0 c.lo cc := fun b hb ↦
    List.mem_append_left _ hb
  have hpw := List.pairwise_append.mp hmid.xbDisj.1.2
  have hdjp := List.pairwise_append.mp hdj.2
  have hdj' : ProverAsm.Statement.TranscriptTier.Disjoint (bl' ++ eb) :=
    ⟨fun r hr ↦ hdj.1 r (List.mem_append_left _ hr), hdjp.1⟩
  have hnew' : ∀ b ∈ bl' ++ eb, b ∈ bw ∨ Handed c.S σ' σ'' (InRegions bw) d1 d2 b.1 b.2 :=
    fun b hb ↦ hnew b (List.mem_append_left _ hb)
  -- a byte the walk's runtime calls may hand out was heapish
  have hheap : ∀ q, σ'.own q ∨ (d1.dmem.get? q).isNone ∨ InRegions bw q → c.fr.Heapish q := by
    rintro q (h | h | ⟨b, hb, hin⟩)
    · exact hmid.rt.own q h
    · exact .inr (unm_of_kept hmid.kept h)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact hmid.rt.heapish (hxb b (List.mem_append_left _ hb)) i hi
  -- and off the worker's footprint
  have hfresh : ∀ q, σ'.own q ∨ (d1.dmem.get? q).isNone ∨ InRegions bw q →
      ¬DoneFoot c cc bl0 q := by
    intro q hq hf
    obtain ⟨hm, hno, -⟩ := foot_facts he hhi.le hmid.rt hmid.kept hf
    rcases hq with h | h | ⟨b, hb, hin⟩
    · exact hno h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; exact absurd hm (by simp)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact hmid.xbFoot b (List.mem_append_left _ hb) i hi hf
  -- the table's new blocks' bytes are such bytes
  have htnF : ∀ q, InRegions tn q → σ'.own q ∨ (d1.dmem.get? q).isNone ∨ InRegions bw q := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    rcases hnew b (List.mem_append_right _ hb) with hbw | hH
    · exact .inr (.inr ⟨b, hbw, hin⟩)
    · exact (hH.2.2 i hi).1
  have htm : ∀ q, Hints.TableMem tb' q →
      c.TabW q ∨ (∃ b ∈ bl0 tabIdx, InRange b.1 b.2 q) ∨ InRegions tn q :=
    fun q hq ↦ hmid.tableMem' htb hst htn hq
  -- the bytes that changed are off the done segments' own footprint
  have hfoot : ∀ q, (σ'.own q ∨ scratch d1 c.S q ∨ W q ∨ (d1.dmem.get? q).isNone) →
      ¬SegFoot c cc bl0 q := by
    intro q hq hf
    have hf' := hf.done
    obtain ⟨hm, hno, hns⟩ := foot_facts he hhi.le hmid.rt hmid.kept hf'
    rcases hq with h | h | h | h
    · exact hno h
    · exact hns (he.ok.scratch_sub hrsp (scratch_ret h))
    · rcases hwc q h with h | ⟨b, hb, hin⟩ | ⟨k, hk, ho, hin⟩ | h
      · exact hns (scratch_ret (he.frame_scratch' h))
      · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
        exact hmid.xbFoot b (List.mem_append_left _ hb) i hi hf'
      · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
        obtain ⟨-, hnh, -⟩ := own_facts he hlo hhi hk ho hi
        obtain ⟨hsl, hoc⟩ := he.ownApart cc hlo hhi k hk ho _ (inRange_of_lt _ hi)
        rcases hf with ⟨c', h1, h2, hs | hoc'⟩ | ⟨b, hb, hin⟩ | hK | hR
        · exact hsl ⟨c', h1, Nat.lt_trans h2 hhi, hs⟩
        · exact hoc c' h1 (Nat.lt_trans h2 hhi) (Nat.ne_of_lt h2)
            (owned_own he h1 (Nat.lt_trans h2 hhi) hoc')
        · obtain ⟨j, hj, hje⟩ := inRange_addr hin
          rw [hje] at hnh
          exact hnh (hmid.rt.heapish (List.mem_append_right _ (List.mem_append_left _ hb)) j hj)
        · exact (he.wOk _ (.inr ⟨cc, hlo, hhi, k, hk, ho, inRange_of_lt _ hi⟩)).1 (.inr (.inl hK))
        · exact (kitRo_safe he hR).2.2.2.1 (.inr ⟨cc, hlo, hhi, k, hk, ho, inRange_of_lt _ hi⟩)
      · rcases htm q h with h | h | h
        · exact Mid.tab_notSegFoot he hhi hmid (.inl h) hf
        · exact Mid.tab_notSegFoot he hhi hmid (.inr h) hf
        · exact hfresh q (htnF q h) hf'
    · rw [Option.isNone_iff_eq_none.mp h] at hm; exact absurd hm (by simp)
  -- the live blocks
  have hσ : ∀ b ∈ bw ++ cb, b ∉ c.σ.live := fun b hb hl ↦ by
    have h0 := Fr.heapish_handed (hmid.rt.handed b (hxb b hb)) 0 (hmid.xbDisj.2 b hb)
    rcases h0 with h0 | h0
    · exact he.ok.2.2.1.1 b hl 0 (hmid.xbDisj.2 b hb) h0
    · have := (he.ok.2.2.1.2.2 b hl).1 0 (hmid.xbDisj.2 b hb)
      have h0' : (c.m0.dmem.get? _).isNone := h0
      rw [Option.isNone_iff_eq_none.mp h0'] at this
      exact absurd this (by simp)
  have hcb : ∀ b ∈ cb, b ∉ bw := fun b hb hbw ↦
    not_apart_self (hmid.xbDisj.2 b (List.mem_append_right _ hb)) (hpw.2.2 b hbw b hb)
  have hdone : ∀ b ∈ doneBlocks bl0 c.lo cc, b ∉ bw := fun b hb hbw ↦ by
    have hp := hmid.xbDisj.2 b (List.mem_append_left _ hbw)
    exact hmid.xbFoot b (List.mem_append_left _ hbw) 0 hp
      (.inr (.inl ⟨b, hb, inRange_of_lt _ hp⟩))
  have hlive : ∀ b, b ∈ σ''.live ↔
      b ∈ bl' ++ eb ++ cb ++ doneBlocks (tabGrow bl0 tn) c.lo cc ∨ b ∈ c.σ.live := by
    intro b
    have a1 := hcb b
    have a2 := hdone b
    have a3 : b ∈ c.σ.live → b ∉ bw := fun h hb ↦ hσ b (List.mem_append_left _ hb) h
    rw [hsw b, hmid.rt.live b]
    simp only [List.mem_append, mem_doneBlocks_tabGrow hcc]
    constructor
    · rintro (⟨(((h | h) | h) | h), hn⟩ | ((h | h) | h))
      · exact absurd h hn
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl (.inl (.inl (.inl h)))
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inr (.inr h))
    · rintro ((((h | h) | h) | (h | h)) | h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr h))
      · exact .inl ⟨.inl (.inl (.inr h)), a1 h⟩
      · exact .inl ⟨.inl (.inr h), a2 h⟩
      · exact .inr (.inr h)
      · exact .inl ⟨.inr h, a3 h⟩
  have hold : ∀ b ∈ bw ++ cb ++ doneBlocks bl0 c.lo cc, b ∈ σ''.live →
      Handed (c.S + workerFrame) c.σ σ'' (fun _ ↦ False) c.m0 d2 b.1 b.2 := fun b hb hl ↦ by
    obtain ⟨h1, h2, h3⟩ := hmid.rt.handed b hb
    exact ⟨mapped_kept hk2 h1, h2, fun i hi ↦ ⟨(h3 i hi).1, hpost.2.2.1.1 b hl i hi,
      (h3 i hi).2.2⟩⟩
  have hrt : c.fr.RtNow σ'' (bl' ++ eb ++ cb ++ doneBlocks (tabGrow bl0 tn) c.lo cc) d2 := by
    refine ⟨hpost.rtAt, fun q hq ↦ hheap q (hown q hq),
      hlive, fun b hb ↦ ?_, hmid.rt.hole.trans hh,
      hmid.rt.threads.trans hpost.threads⟩
    have hl : b ∈ σ''.live := (hlive b).mpr (.inl hb)
    have key : b ∈ bl' ++ eb ++ tn ∨ b ∈ bw ++ cb ++ doneBlocks bl0 c.lo cc := by
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact .inl (List.mem_append_left _ hb)
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ hb))
      · rcases (mem_doneBlocks_tabGrow hcc).mp hb with hb | hb
        · exact .inr (List.mem_append_right _ hb)
        · exact .inl (List.mem_append_right _ hb)
    rcases key with hb | hb
    · rcases hnew b hb with hb' | hH
      · exact hold b (hxb b (List.mem_append_left _ hb')) hl
      · refine ⟨hH.1, hH.2.1, fun i hi ↦ ⟨?_, (hH.2.2 i hi).2.1, ?_⟩⟩
        · exact (hheap _ (hH.2.2 i hi).1).elim .inl fun h ↦ .inr (.inl h)
        · exact he.ok.not_scratchRet_of_heapish (hheap _ (hH.2.2 i hi).1)
    · exact hold b hb hl
  obtain ⟨tb0, tbx, h0, h1, hst0, hnew0⟩ := hmid.table
  obtain rfl : tbx = tb := Hints.dlog_unique h1 htb fun _ _ ↦ rfl
  refine
    { rt := hrt
      kept := hmid.kept.trans hk2
      frame := (hmid.frame.trans hpost.2.2.2.1).mono fun q h ↦ ?_
      done := fun c' h1 h2 ↦ by
        rw [tabGrow_ne (ne_tabIdx (Nat.lt_trans h2 hhi))]
        exact done_keepS hmid.done hpost.2.2.2.1 hfoot c' h1 h2
      table := ⟨tb0, tb', h0, htb', tableStep_trans hst0 hst, by
          rw [tabGrow_tab, hnew0, htn, tableNew_trans hst0 hst]⟩
      tabApart := fun q hq hT ↦ by
        rw [segBlocks_tabGrow hcc] at hq
        rw [tabGrow_tab] at hT
        obtain ⟨t, ht, hin⟩ := hT
        rcases List.mem_append.mp ht with ht | ht
        · exact hmid.tabApart q hq ⟨t, ht, hin⟩
        · obtain ⟨b, hb, hin'⟩ := hq
          exact hfresh q (htnF q ⟨t, ht, hin⟩) (.inr (.inl ⟨b, List.mem_append_left _ hb, hin'⟩))
      segDisj := by
        rw [segBlocks_tabGrow hcc]
        exact hmid.segDisj
      cells := hcells
      xbFoot := ?_
      xbDisj := ?_ }
  · rcases h with h | h
    · exact h
    rcases h with h | h | h | h
    · exact .inl (hmid.rt.own q h)
    · exact (he.below_scratch hrsp h).elim .inl fun h ↦ .inr (.inl h)
    · rcases hwc q h with h | ⟨b, hb, hin⟩ | h | h
      · exact .inr (.inl (he.frame_scratch' h))
      · exact .inl (hheap q (.inr (.inr ⟨b, hb, hin⟩)))
      · exact .inr (.inr (.inl ⟨cc, hlo, Nat.le_refl _, .inr h⟩))
      · rcases htm q h with h | h | h
        · exact .inr (.inr (.inr h))
        · obtain ⟨b, hb, hin⟩ := h
          exact .inl (hmid.tab_heapish hb hin)
        · exact .inl (hheap q (htnF q h))
    · exact .inl (.inr (unm_of_kept hmid.kept h))
  · intro b hb i hi hf
    rcases hf.tabGrow hcc with hf | ⟨t, ht, hin⟩
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hnew' b hb with hb' | hH
        · exact hmid.xbFoot b (List.mem_append_left _ hb') i hi hf
        · exact hfresh _ (hH.2.2 i hi).1 hf
      · exact hmid.xbFoot b (List.mem_append_right _ hb) i hi hf
    · rcases List.mem_append.mp hb with hb | hb
      · exact apart_not_both (hdjp.2.2 b hb t ht) (hdj.1 b (List.mem_append_left _ hb))
          (hdj.1 t (List.mem_append_right _ ht)) (inRange_of_lt _ hi) hin
      · have hbx : b ∈ bw ++ cb ++ doneBlocks bl0 c.lo cc := hxb b (List.mem_append_right _ hb)
        have hla : b ∈ σ'.live := (hmid.rt.live b).mpr (.inl hbx)
        rcases htnF _ ⟨t, ht, hin⟩ with h | h | ⟨b0, hb0, hin0⟩
        · exact hmid.rt.at'.2.1.1 b hla i hi h
        · have := (hmid.rt.handed b hbx).1 i hi
          rw [Option.isNone_iff_eq_none.mp h] at this
          exact absurd this (by simp)
        · exact apart_not_both (hpw.2.2 b0 hb0 b hb)
            (hmid.xbDisj.1.1 b0 (List.mem_append_left _ hb0))
            (hmid.xbDisj.1.1 b (List.mem_append_right _ hb)) hin0 (inRange_of_lt _ hi)
  · have hposall : ∀ b ∈ bl' ++ eb ++ cb, 0 < b.2 := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · exact hpos b hb
      · exact hmid.xbDisj.2 b (List.mem_append_right _ hb)
    have hl : ∀ b ∈ bl' ++ eb ++ cb, b ∈ σ''.live := fun b hb ↦
      (hlive b).mpr (.inl (List.mem_append_left _ hb))
    refine ⟨⟨fun r hr ↦ (hpost.2.2.1.2.2 r (hl r hr)).2.1, List.pairwise_append.mpr
      ⟨hdj'.2, hpw.2.1, fun a ha b hb ↦ ?_⟩⟩, hposall⟩
    have hne : a ≠ b := by
      rintro rfl
      rcases hnew' a ha with ha' | hH
      · exact hcb a hb ha'
      · have hp := hmid.xbDisj.2 a (List.mem_append_right _ hb)
        have hla : a ∈ σ'.live := (hmid.rt.live a).mpr (.inl (hxb a (List.mem_append_right _ hb)))
        rcases (hH.2.2 0 hp).1 with h | h | ⟨b0, hb0, hin⟩
        · exact hmid.rt.at'.2.1.1 a hla 0 hp h
        · have := ((hmid.rt.handed a (hxb a (List.mem_append_right _ hb))).1) 0 hp
          rw [Option.isNone_iff_eq_none.mp h] at this
          exact absurd this (by simp)
        · have hap := hpw.2.2 b0 hb0 a hb
          exact apart_not_both hap (hmid.xbDisj.1.1 b0 (List.mem_append_left _ hb0))
            (hmid.xbDisj.1.1 a (List.mem_append_right _ hb)) hin (inRange_of_lt _ hp)
    exact pw_apart hpost.2.2.1.2.1 (hl a (List.mem_append_left _ ha))
      (hl b (List.mem_append_right _ hb)) hne

/-- **A cursors' block keeps its bytes** across the walk: none of what the walk writes, the
runtime's or the callees' stack. -/
theorem Mid.walk_blk {σ' σ'' : RtState} {bl0 : Nat → List Region} {bw cb : List Region}
    {F : Option (Nat → Cell)} {d1 d2 : MachineData} (hmid : Mid c cc σ' bl0 (bw ++ cb) F d1)
    (hrsp : rspOf d1 = c.fr.base) {W : BitVec 64 → Prop}
    {tb tb' : Option Hints.GPowHdr} {tn : List Region}
    (hwc : ∀ q, W q → InRange c.fr.base frameSize q ∨ InRegions bw q ∨
      OwnCells (seg0 c.s c.p c.bs cc) c.pg c.n q ∨ Hints.TableMem tb' q)
    (hpost : RtPost c.rt c.S σ' σ'' W d1 d2) (htb : Hints.DlogTableAt σ' d1.dmem tb)
    (hst : Hints.TableStep tb tb') (htn : tn = Hints.tableNew tb tb')
    (htnF : ∀ q, InRegions tn q → σ'.own q ∨ (d1.dmem.get? q).isNone ∨ InRegions bw q)
    {b : Region} (hb : b ∈ cb) {i : Nat} (hi : i < b.2) :
    d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  have hb' : b ∈ bw ++ cb ++ doneBlocks bl0 c.lo cc :=
    List.mem_append_left _ (List.mem_append_right _ hb)
  have hH := hmid.rt.handed b hb'
  have hpw := List.pairwise_append.mp hmid.xbDisj.1.2
  refine hpost.2.2.2.1 _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hmid.rt.at'.2.1.1 b ((hmid.rt.live b).mpr (.inl hb')) i hi h
  · exact (hH.2.2 i hi).2.2 (he.ok.scratch_sub hrsp (scratch_ret h))
  · rcases hwc _ h with h | ⟨b0, hb0, hin⟩ | ⟨k, hk, ho, hin⟩ | hT
    · exact (hH.2.2 i hi).2.2 (scratch_ret (he.frame_scratch' h))
    · exact apart_not_both (hpw.2.2 b0 hb0 b hb) (hmid.xbDisj.1.1 b0 (List.mem_append_left _ hb0))
        (hmid.xbDisj.1.1 b (List.mem_append_right _ hb)) hin (inRange_of_lt _ hi)
    · obtain ⟨j, hj, hje⟩ := inRange_addr hin
      obtain ⟨-, hnh, -⟩ := own_facts he hlo hhi hk ho hj
      rw [← hje] at hnh
      exact hnh (hmid.rt.heapish hb' i hi)
    · have hxf := hmid.xbFoot b (List.mem_append_right _ hb) i hi
      rcases hmid.tableMem' htb hst htn hT with hT | ⟨t, ht, hin⟩ | htn'
      · exact hxf (.inr (.inr (.inr (.inl hT))))
      · exact hxf (.inr (.inl ⟨t, mem_doneBlocks_tab ht, hin⟩))
      · rcases htnF _ htn' with h | h | ⟨b0, hb0, hin0⟩
        · exact hmid.rt.at'.2.1.1 b ((hmid.rt.live b).mpr (.inl hb')) i hi h
        · have := hH.1 i hi
          rw [Option.isNone_iff_eq_none.mp h] at this
          exact absurd this (by simp)
        · exact apart_not_both (hpw.2.2 b0 hb0 b hb)
            (hmid.xbDisj.1.1 b0 (List.mem_append_left _ hb0))
            (hmid.xbDisj.1.1 b (List.mem_append_right _ hb)) hin0 (inRange_of_lt _ hi)
  · have := hH.1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by simp)

end

/-! ## The result's ghosts -/

/-- A word of `n + n'` bytes is its first `n` and then its next `n'`. -/
theorem wordOf_split (d : DataMem) (a : BitVec 64) (n n' : Nat) :
    wordOf d a (n + n') = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) n' := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.pow_add]
  ring

theorem wordOf_lt' (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_split d a n 1]
    have hb : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      have : wordOf d (a + BitVec.ofNat 64 n) 1 =
          ((d.get? (a + BitVec.ofNat 64 n + BitVec.ofNat 64 0)).getD 0).toNat := by
        simp [wordOf]
      rw [this]; exact UInt8.toNat_lt _
    rw [Nat.pow_succ]
    have : 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) 1 ≤ 256 ^ n * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The low `m` bytes of a mapped word's ghost. -/
theorem word_low {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {m : Nat} (hm8 : m ≤ 8) :
    (word d a).toNat % 256 ^ m = wordOf d a m := by
  rw [ProverAsm.Witness.X64.Lanes.Call.word_eq hm, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wordOf_lt' d a 8) (by decide)),
    show 8 = m + (8 - m) by omega, wordOf_split, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (wordOf_lt' d a m)]

/-- A word's ghost: `word` of a word `WordAt` holds. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  rw [ProverAsm.Witness.X64.Lanes.Call.word_eq h.1, h.2]

/-- **The result's ghosts** decide `ResG`: ghost `150 + i` the result's word `i` (at `a + 8 i`),
the result's 104 bytes data memory. -/
theorem resG_of [GPowTable T] [SharedGPowTable T] {g : Nat → BitVec 64}
    {d : DataMem} {a : BitVec 64} (hmap : Mapped d a walkResBytes)
    (hg : ∀ i < 13, g (150 + i) = word d (a + BitVec.ofNat 64 (8 * i)))
    {r : Except ExecError (Bool × (WalkState T × SegOut))} {y : WalkState T × SegOut}
    {eb : List Region}
    (h : match r with
      | .ok (b, y') => y = y' ∧ eb = [] ∧ WordAt d a 8 (2 ^ 64 - 1) ∧
          WordAt d (a + 8#64) 1 (if b then 1 else 0)
      | .error _ => ErrAt d a eb) : ResG g r y eb := by
  have m8 : ∀ i < 13, Mapped d (a + BitVec.ofNat 64 (8 * i)) 8 := fun i hi j hj ↦ by
    rw [addr_add]; exact hmap _ (by simp only [walkResBytes]; omega)
  have W : ∀ {i : Nat}, i < 13 → ∀ {v : Nat}, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 v →
      g (150 + i) = BitVec.ofNat 64 v := fun hi _ hw ↦ (hg _ hi).trans (word_of_wordAt hw)
  have e0 : a = a + BitVec.ofNat 64 (8 * 0) := (BitVec.add_zero a).symm
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) := rfl
  unfold ResG
  split at h
  · obtain ⟨rfl, rfl, h0, h1⟩ := h
    refine ⟨rfl, rfl, W (i := 0) (by decide) (by rw [← e0]; exact h0), ?_⟩
    rw [hg 1 (by decide)]
    have := word_low (m8 1 (by decide)) (m := 1) (by decide)
    rw [pow_one] at this
    rw [this]
    rw [e8] at h1
    exact h1.2
  · obtain ⟨cap, ptr, tag, cap', ptr', hc, hclt, hp, ht, h5, -, rfl⟩ := h
    have g0 : g 150 = BitVec.ofNat 64 cap := W (i := 0) (by decide) (by rw [← e0]; exact hc)
    have g1 : g 151 = BitVec.ofNat 64 ptr := W (i := 1) (by decide) (by rw [← e8]; exact hp)
    have hcv : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have g3 : (g 153).toNat % 2 ^ 32 = tag := by
      rw [hg 3 (by decide), show (2 : Nat) ^ 32 = 256 ^ 4 by decide,
        word_low (m8 3 (by decide)) (by decide)]
      exact ht.2
    refine ⟨by rw [g0, hcv]; omega, ?_⟩
    have s : (if cap = 0 then [] else [(BitVec.ofNat 64 ptr, cap)]) = errSite g := by
      unfold errSite
      rw [g0, g1]
      have hiff : BitVec.ofNat 64 cap = 0 ↔ cap = 0 :=
        ⟨fun h ↦ by rw [← hcv, h]; rfl, fun h ↦ by subst h; rfl⟩
      by_cases h0 : cap = 0
      · simp [h0]
      · simp only [h0, hiff, hcv, ↓reduceIte]
    rw [s]
    congr 1
    unfold errMsg
    rw [g3]
    by_cases ht5 : tag = 5
    · obtain ⟨hc', hp'⟩ := h5 ht5
      have g4 : g 154 = BitVec.ofNat 64 cap' := W (i := 4) (by decide) hc'
      have g5 : g 155 = BitVec.ofNat 64 ptr' := W (i := 5) (by decide) hp'
      have hlt := wordAt_lt8 hc'
      have hcv' : (BitVec.ofNat 64 cap').toNat = cap' := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
      rw [g4, g5, hcv']
      have hiff : BitVec.ofNat 64 cap' = 0 ↔ cap' = 0 :=
        ⟨fun h ↦ by rw [← hcv', h]; rfl, fun h ↦ by subst h; rfl⟩
      by_cases hz : cap' = 0
      · simp [hz]
      · simp only [ht5, hz, hiff, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    · simp [ht5]


/-! ## The step -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The call's ghosts: below `150`, the cut's. -/
theorem gW_low [Kraken.Labels] (E : Env) (d : MachineData) {j : Nat} (hj : j < 150) :
    gC [] [] walkRes E d j = E.vars j := by
  have hn : walkRes.find? (fun q ↦ q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    have : ∀ q ∈ walkRes, 150 ≤ q.2.2 := by decide
    have := this q hq
    rw [beq_iff_eq.mp he] at this
    omega
  simp only [gC, List.find?_nil, hn]
  rfl

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The call's ghosts `150` to `162`: the result's words. -/
theorem gW_res [Kraken.Labels] (E : Env) (d : MachineData) {i : Nat} (hi : i < 13) :
    gC [] [] walkRes E d (150 + i) = word d.dmem (E.base 0 + BitVec.ofNat 64 (784 + 8 * i)) := by
  have key : ∀ i < 13, walkRes.find? (fun q ↦ q.2.2 == 150 + i) = some (0, 784 + 8 * i, 150 + i) := by
    decide
  simp only [gC, List.find?_nil, key i hi]

omit [Host] in
/-- `atW`'s words in the frame lie within it. -/
theorem atW_words_le : ∀ w ∈ atW.words, w.r = 0 → w.off + w.n ≤ frameSize + 8 := by
  decide +kernel

/-- **`walk::<Segment>`'s call** (`atW`, node 30): by its contract, to `postWalk` with the walk's
end in the frame's objects (`PpW`), or a stop. -/
theorem atW_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hroom : WorkerRoom c.plan c.s c.p c.bs c.m0)
    (hwalk : SegWalkE ρ c.K c.rt c.S)
    (hgb : ∀ d d' ga g, (∀ p, c.K.reads p → d'.get? p = d.get? p) →
      c.K.gBlocks d' ga g = c.K.gBlocks d ga g)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 30) atW (PwC c) g st) : Goal k ρ c 30 g st := by
  obtain ⟨cc, cb, sb, t0, sx, xc, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hO, hSD, hCD, hR⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hokW⟩ := ok_streams
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rsp1, rdi1, rsi1, rdx1, rcx1, r81, r91⟩ := ok_streams_regs
  set E := atW.envAt k g st.data with hE
  have h0 := region0 (B := atW) rfl hA
  have hv : ∀ j, E.vars j = g j := fun _ ↦ rfl
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wAtW ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wAtW.S0 st1.data := hm
  simp only [callL, Bool.and_eq_true] at hokW
  obtain ⟨hok, hcv⟩ := hokW
  have hW : writesWithin wAtW.S0 lim0 = true := by
    have := hok
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hW
  have hs8 := hm.sameOutside_within hA.wf ok_atW_mem
  have hmid1 := hmid.leaf he hlo hhi hk1 h0 hs
  -- the frame's bytes past the return address are the cut's
  have hfr : ∀ o, 8 ≤ o → o < frameSize + 8 → st1.data.dmem.get? (c.fw o) = st.data.dmem.get? (c.fw o) :=
    fun o h8 ho ↦ hs8 _ fun hin ↦ by
      obtain ⟨q, hq, h1, h2⟩ := inLim_fb he h0 (by decide) ho hin
      obtain rfl := List.mem_singleton.mp hq
      simp only at h2
      omega
  have hwb := atW_words_le
  have hF : FW c E st1.data.dmem := by
    intro w hw hr h8 i hi
    have hb := hwb w hw hr
    rw [hfr _ (by omega) (by omega)]
    have := hA.m.known w hw i hi
    rw [hr, Env.base_eq h0] at this
    exact this
  -- the leaf keeps the segment's facts
  have hblk : ∀ q ∈ xc ++ sx ++ sb ++ cb, ∀ i < q.2, st1.data.dmem.get? (q.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦
    leaf_off he h0 hs (hmid.blk_off he hq hi)
  have hgrp : ∀ i < 16, st1.data.dmem.get? (addrOf Args.emptyGroupLabel + BitVec.ofNat 64 i) =
      st.data.dmem.get? (addrOf Args.emptyGroupLabel + BitVec.ofNat 64 i) := fun i hi ↦
    leaf_off he h0 hs (read_off he Call.group_mem hi)
  have hO1 : Own1 c g cc cb sb t0 st1.data :=
    hO.keep (fun _ _ ↦ rfl) (fun i hi ↦ by
        rw [show c.seedsA + BitVec.ofNat 64 i = c.fw (192 + i) from addr_add _ _ _]
        exact hfr _ (by omega) (by simp only [frameSize]; omega))
      (fun q hq i hi ↦ hblk q (by
        rw [List.append_assoc]
        exact List.mem_append_right _ hq) i hi) hgrp
  have hSD1 : StreamsDone c g cc sx st1.data.dmem :=
    hSD.keep rfl fun q hq i hi ↦
      hblk q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))) i hi
  have hCD1 : CountsDone c g xc st1.data.dmem := by
    rcases hCD with h | ⟨hpos, hne, rfl, hz⟩
    · exact .inl h
    · exact .inr ⟨hpos, hne, rfl, fun i hi ↦ by
        rw [hblk (g 148, 4 * c.pcs) (by simp) i hi]; exact hz i hi⟩
  -- the call's registers
  have hrsp : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp1,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hreg : ∀ (r : Reg64) (o : Nat), wAtW.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = c.fw o := fun r o h ↦ by
    rw [show reg st1.data r = _ from hm.regs r _ h,
      show (Sym.ptr 0 o : Sym) = Sym.ptr 0 ((o : Nat) : Int) from rfl, eval_ptr h0]
  have hrsi : reg st1.data .rsi = c.E.pl := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi1]
    exact hg.pl
  have hrdi := hreg .rdi 784 rdi1
  have hrdx := hreg .rdx 224 rdx1
  have hrcx := hreg .rcx 496 rcx1
  have hr8 := hreg .r8 96 r81
  have hpre := walkPre_of he hlo hhi hv hF hg hmid1 hO1 hSD1 hCD1 hR (hm.df.trans hdf) hrsp hrdi
    hrsi hrdx hrcx hr8 (hreg .r9 888 r91) hgb (hroom cc hlo hhi)
  have hpc' : Stop.Ok E k st1 (.call SegmentsSegment.entryLabel postWalk.i) := hpc
  have hnames : SegWalk.AnyStop ρ ∨ ∀ v, SegWalk.NameLen st1.data.dmem (reg st1.data .rcx) v → v < 2 ^ 59 := hρ.names.imp_right fun h v hl ↦ by
    rw [hrcx] at hl
    obtain ⟨i, hi, hw⟩ := nameLen_of he hhi hv hF hO1 hSD1 hCD1 hR hl
    exact h i hi v hw
  have hin : WalkIn ρ c.K c.rt c.S (c.x0 cc) c.pg c.hp.ptr c.E.ga c.n st1.data := by
    have hF : ∀ {o m}, o + m ≤ frameSize → SegWalk.Owns ρ (InRange (c.fw o) m) := fun ho d q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_addr hq
      rw [fb_add]
      exact hρ.ok.stk d _ (hρ.stk _ (fw_scratchRet he (by omega)))
    exact
      { rt := hρ.rt
        stk := hρ.onStk he hrsp
        res := by rw [hrdi]; exact hF (by decide)
        seg := by rw [hrdx]; exact hF (by decide)
        run := by rw [hrcx]; exact hF (by decide)
        lanes := by rw [hr8]; exact hF (by decide)
        own := fun d q hq ↦ hρ.own d q (.inr ⟨cc, hlo, hhi, hq⟩)
        cells := fun k hk hr ↦ hρ.cells cc hlo hhi k hk hr
        pgt := fun d q hq ↦ hρ.reads d q ⟨(c.hp.ptr, 8 * c.n), by simp [Call.reads, workerReads], hq⟩
        stop := by rw [hreg .r9 888 r91]; exact fun d q hq ↦ (hF (by decide) d q hq).1
        shared := hρ.shared
        gtab := hρ.gtab
        gblocks := by rw [x0_g, hgb _ _ _ _ fun p hp ↦ hmid1.same_ro hhi (reads_safe he hp)]; exact hρ.gblocks
        consts := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩
        segConsts := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), h⟩
        jt := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_right _ hr, h⟩
        prog := by rw [hrsi]; exact hρ.prog
        sites := fun prog hw ↦ (sites_in he hρ hhi hmid1 (hrsi ▸ hw)).1
        short := fun prog hw ↦ (sites_in he hρ hhi hmid1 (hrsi ▸ hw)).2
        names := hnames
        frozen := by rw [x0_g, hgb _ _ _ _ fun p hp ↦ hmid1.same_ro hhi (reads_safe he hp)]; exact hρ.frozen }
  have hmodel : WalkModel c.plan (c.p.stop (c.kb cc)) (c.x0 cc) := by
    have hsz : (c.x0 cc).2.1.streams.size = min c.s.2.1.streams.size (min c.p.at2.cursors.length c.p.dcur.length) := by
      show (Array.zipWith _ c.s.2.1.streams (c.p.start (c.ka cc)).cursors.toArray).size = _
      rw [Array.size_zipWith, List.size_toArray]
      exact congrArg _ List.length_zipWith
    refine ⟨rfl, hsz ▸ hρ.fits.streams, fun p q n h ↦ ?_⟩
    obtain ⟨-, rfl, -⟩ := ProverAsm.Model.Segments.Stop.at.inj h
    exact hsz ▸ hρ.fits.stream
  have hspec := hwalk σ' c.plan (c.x0 cc) (c.p.stop (c.kb cc)) c.pg c.hp.ptr c.E.ga c.n
    (sx ++ xc ++ sb)
  set bw := sx ++ xc ++ sb with hbw
  have hmidp : Mid c cc σ' bl (bw ++ cb) (some (c.x0 cc).1.1.cells) st1.data :=
    hmid1.perm (by
      have := (List.perm_append_comm (l₁ := xc) (l₂ := sx)).append_right (sb ++ cb)
      simpa only [hbw, List.append_assoc] using this)
  have hwc : ∀ {tb' : Option Hints.GPowHdr} q,
      WalkW st1.data bw (c.x0 cc).2.2.1 c.pg c.n q ∨ Hints.TableMem tb' q →
      InRange c.fr.base frameSize q ∨ InRegions bw q ∨
        OwnCells (seg0 c.s c.p c.bs cc) c.pg c.n q ∨ Hints.TableMem tb' q := fun q hq ↦ by
    rcases hq with hq | hq
    · rcases walkW_cases hrdi hrdx hrcx hr8 hq with ⟨o, -, ho, rfl⟩ | ⟨b, hb, i, hi, rfl⟩ | h
      · exact .inl (inRange_of_lt _ (by simp only [frameSize]; omega))
      · exact .inr (.inl ⟨b, hb, inRange_of_lt _ hi⟩)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr hq))
  -- `TABLE` at the call
  obtain ⟨tb0, tbw, h0T, h1T, -, -⟩ := hmidp.table
  -- the walk's footprint for the call's effect
  let Rc : BitVec 64 → Prop := fun a ↦ σ'.own a ∨ scratch st1.data c.S a ∨ InRegions bw a ∨
    OwnCells (seg0 c.s c.p c.bs cc) c.pg c.n a ∨ (st1.data.dmem.get? a).isNone ∨ c.TabW a ∨
    ∃ b ∈ bl tabIdx, InRange b.1 b.2 a
  have inLimW : ∀ {lo hi o : Nat}, (0, lo, hi) ∈ walkLim → lo ≤ o → o < hi →
      InLim E walkLim (c.fw o) := fun {lo hi o} hq h1 h2 ↦ by
    have hhi' : ∀ q ∈ walkLim, q.2.2 ≤ 2096 := by decide
    have h2' : hi ≤ 2096 := hhi' _ hq
    have ho : o < frameSize + 8 := by show o < 2096 + 8; omega
    refine ⟨_, hq, c.fr.base, frameSize + 8, h0, ?_, ?_⟩ <;>
      simp only <;> rw [fw_toNat he ho] <;> omega
  refine (At2.callSR (B := postWalk) (P' := PpW c) (H' := heap c 31) hA hm hpc'
    hspec ⟨hpre, hin, hmodel⟩ rfl (σ := []) (res := []) (resM := walkRes) (p := 16) (lim := lim0)
    (clim := walkLim) (cp := []) (Rc := Rc) hok fun st2 hpost ↦ ?_).monoR fun st2 h ↦
      h.elim (fun h ↦ .inr ⟨31, _, h, μ_lt (by decide) (by decide) (by decide) (by decide)
        (by decide) (gW_low _ _ (by decide))⟩) fun h ↦ .inl (.inr h)
  obtain ⟨σ'', r, y, bl', eb, tn, tb', hwk, hrp, hdf2, hown, hobjs, hsw, hdj, hpos, hnew, htab,
    hres, hcellsW, hhW⟩ := hpost
  obtain ⟨htb', hstT, htn, -⟩ := htab tbw h1T
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmidp.rt.at'.1 hrp fun q ⟨b, hb, hin⟩ ↦
    ⟨b, (hmidp.rt.live b).mpr (.inl (List.mem_append_left _ (List.mem_append_left _ hb))), hin⟩
  replace hrp := hrp.full hk12
  -- the table's new blocks were the runtime's, unmapped or the walk's blocks
  have htnF : ∀ q, InRegions tn q → σ'.own q ∨ (st1.data.dmem.get? q).isNone ∨ InRegions bw q := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    rcases hnew b (List.mem_append_right _ hb) with hbw | hH
    · exact .inr (.inr ⟨b, hbw, hin⟩)
    · exact (hH.2.2 i hi).1
  -- `TABLE`'s memory after the walk is in the callee's footprint
  have htabRc : ∀ q, Hints.TableMem tb' q → Rc q := fun q hq ↦ by
    rcases hmidp.tableMem' h1T hstT htn hq with h | h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · rcases htnF q h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inl h))
  set g' := gC [] [] walkRes E st2.data with hg'
  have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ by
    have : ∀ j ∈ keepIdx, j < 150 := by decide
    exact gW_low _ _ (this j hj)
  have hg2 : Ghosts c g' cc := hg.keep hkeep
  have hlow : ∀ j, j < 150 → g' j = g j := fun j hj ↦ gW_low _ _ hj
  have hpg' : PredG c g' := ⟨(hlow 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
    (hlow 108 (by decide)).trans hO.pred.nf, (hlow 109 (by decide)).trans hO.pred.dnf,
    (hlow 110 (by decide)).trans hO.pred.fp, (hlow 111 (by decide)).trans hO.pred.stride⟩
  -- the call's effect
  have hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      c.fr.Clean b n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := fun r b n hr ↦ by
    have hr16 : r < 16 := by
      have := regions_lt (B := atW.toCut) hr
      simpa [atW, segRs, entryRs, envRs] using this
    rcases Nat.lt_or_ge r 15 with h15 | h15
    · exact seg_clean he hbg hg hhi (by rw [← seg_regions (B := atW) rfl g h15]; exact hr)
    · obtain rfl : r = 15 := by omega
      rw [show E.regions[15]? = some (g 32, 24) from segRs_get15 (B := atW) rfl g] at hr
      cases hr
      rw [hg.pv]
      exact ⟨he.read_clean Call.pv_mem, fun i hi ↦ he.read_out Call.pv_mem hi⟩
  have hceff : CallEff E c.Out c.m0 postWalk g' 16 walkLim Rc st1.data st2.data := by
    refine ⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, hk12,
      hrp.1.1⟩
    · rcases h with h | h | (h | h) | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · rcases h with ⟨q, hq, hin⟩ | h
        · rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · rw [hrdi, fb_add]
              exact .inl (inLimW (lo := 224) (hi := 888) (by decide) (by omega)
                (by simp only [walkResBytes] at hi; omega))
            · rw [hrdx, fb_add]
              exact .inl (inLimW (lo := 224) (hi := 888) (by decide) (by omega)
                (by simp only [segBytes] at hi; omega))
            · rw [hrcx, fb_add]
              exact .inl (inLimW (lo := 224) (hi := 888) (by decide) (by omega)
                (by simp only [runBytes] at hi; omega))
            · rw [hr8, fb_add]
              exact .inl (inLimW (lo := 96) (hi := 120) (by decide) (by omega) (by omega))
          · exact .inr (.inl (.inr (.inr (.inl ⟨q, hq, hin⟩))))
        · exact .inr (.inl (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inl (htabRc a h))
      · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl h))))))
    · have hH : ∀ {a}, c.fr.Heapish a → c.Out a ∨ Unm c.m0 a := fun h ↦
        h.elim (fun h ↦ .inl (.inl (.inl h))) .inr
      rcases h with h | h | ⟨q, hq, hin⟩ | h | h | h | ⟨b, hb, hin⟩
      · exact hH (hmidp.rt.own a h)
      · exact .inl (.inl (he.ok.scratch_out hrsp h))
      · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
        exact hH (hmidp.rt.heapish (List.mem_append_left _ (List.mem_append_left _ hq)) i hi)
      · exact .inl (.inr (.inl ⟨cc, hlo, hhi, h⟩))
      · exact .inr (unm_of_kept hmidp.kept h)
      · exact .inl (.inr (.inr h))
      · exact hH (hmidp.tab_heapish hb hin)
    · obtain ⟨hcl, hno⟩ := hregs r b n hr
      rcases h with h | h | ⟨q, hq, hin⟩ | h | h | h | ⟨t, ht, hin⟩
      · exact Fr.not_own_clean hmidp.rt.own hcl hi h
      · exact he.ok.not_scratch_clean hrsp hcl hi h
      · obtain ⟨j, hj, hje⟩ := inRange_addr hin
        exact Fr.heapish_not_clean (hmidp.rt.heapish
          (List.mem_append_left _ (List.mem_append_left _ hq)) j hj) hcl hi hje.symm
      · exact hno i hi (.inr (.inl ⟨cc, hlo, hhi, h⟩))
      · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
        rw [Option.isNone_iff_eq_none.mp h] at this
        exact absurd this (by simp)
      · exact hno i hi (.inr (.inr h))
      · obtain ⟨j, hj, hje⟩ := inRange_addr hin
        exact Fr.heapish_not_clean (hmidp.tab_heapish ht hin) hcl hi rfl
  have hB16 : postWalk.rs.take 16 = segRs := rfl
  refine ⟨hceff, (fun x hx ↦ by cases hx), fresh2_none (by decide), ?_, ?_, fun a h ↦ ?_, ?_⟩
  · exact seg_aliases hg2 (segRs_get10 hB16 _) (segRs_get15 hB16 _) fun _ ↦ rfl
  · exact seg_bounds hpg' fun _ ↦ rfl
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv h)
    · exact .inr (.inl h)
  -- the facts past the walk
  rw [hrcx, hrdx, hr8] at hobjs
  rw [hrdi] at hres
  -- the walk's end's cells
  have hcells : ∀ F'', cellsOf y = some F'' → ∀ k < pageCells * c.n,
      segOwn (seg0 c.s c.p c.bs cc) k = true → CellAt st2.data.dmem (cellAddr c.pg k) (F'' k) := by
    intro F'' h
    cases h
    exact hcellsW
  have hposE : ∀ b ∈ bl' ++ eb, 0 < b.2 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hpos b hb
    · rcases r with e | ⟨bb, y'⟩
      · obtain ⟨cap, ptr, tag, cap', ptr', -, -, -, -, -, -, rfl⟩ := hres
        rcases List.mem_append.mp hb with hb | hb
        · split at hb
          · cases hb
          · rename_i h0
            rw [List.mem_singleton] at hb
            subst hb; exact Nat.pos_of_ne_zero h0
        · split at hb
          · rename_i h5
            rw [List.mem_singleton] at hb
            subst hb; exact Nat.pos_of_ne_zero h5.2
          · cases hb
      · rw [hres.2.1] at hb; cases hb
  have hdj' : ProverAsm.Statement.TranscriptTier.Disjoint (bl' ++ eb) :=
    ⟨fun r hr ↦ hdj.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp hdj.2).1⟩
  have hmid2 := Mid.walk he hlo hhi hmidp hrsp hwc hrp hk12 hown hsw hdj hposE hnew h1T htb' hstT htn
    hcells hhW
  have hcurs : Curs c g' cc cb st2.data.dmem := by
    have hsame := fun (q : Region) (hq : q ∈ cb) i (hi : i < q.2) ↦
      (Mid.walk_blk he hlo hhi hmidp hrsp hwc hrp h1T hstT htn htnF hq hi).trans
        (hblk q (List.mem_append_right _ hq) i hi)
    rcases hO.curs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos', h41, h42, rfl, hfil⟩
    · exact .inl ⟨hn0, (hlow 41 (by decide)).trans h41, (hlow 42 (by decide)).trans h42, rfl⟩
    · refine .inr ⟨hpos', by rw [hlow 41 (by decide)]; exact h41,
        by rw [hlow 42 (by decide)]; exact h42, by rw [hlow 41 (by decide), hlow 42 (by decide)], ?_⟩
      rw [hlow 41 (by decide)]
      exact hfil.keep fun i hi ↦ hsame (g 41, c.blk) (by simp) i (by simp only [Call.blk]; omega)
  have hmap : Mapped st2.data.dmem (c.fw 784) walkResBytes := by
    have := hpre.res
    rw [hrdi] at this
    exact mapped_kept hk12 this
  have hresG : ResG g' r y eb := resG_of hmap (fun i hi ↦ by
      rw [hg', gW_res _ _ hi, Env.base_eq h0]
      show _ = word _ (c.fr.base + BitVec.ofNat 64 784 + BitVec.ofNat 64 (8 * i))
      rw [addr_add]) (by
      rcases r with e | ⟨b, y'⟩
      · exact hres
      · exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩)
  have hkept : (∃ v, r = .ok v) → RunKept c cc bl' st2.data.dmem := by
    rintro ⟨⟨b, y'⟩, rfl⟩
    obtain ⟨-, -, -, -, hrw, hln⟩ := hres
    rw [hrcx] at hrw hln
    refine ⟨hrw, hln c.pcs ?_⟩
    have h := (runAt_of he hhi hv hF hO1 hSD1 hCD1 hR).counts.2.2.1
    rwa [BitVec.add_assoc] at h
  exact ⟨cc, cb, r, y, bl', eb, ⟨hlo, hhi, hg2, hdf2, σ'', _, hmid2⟩, hpg', hcurs,
    ⟨hwk, hobjs, hresG, hdj', fun p hp ↦ hmid2.same_ro hhi (kitRo_safe he hp), hkept⟩⟩

#guard_axioms atW_step

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
