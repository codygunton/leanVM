module

public import ProverX64V3Clmul.Execute.ExecOnce.MemState
public import ProverX64V3Clmul.Execute.GrowHoleAbort
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Execute.ExecOnce.Walks6
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Runtime.Word
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): `Mem::grow(n0 - 1)` (1070 to 1074)

- `PMem`: from 1074 on, the `Mem` in the frame with its page table and its pages, the blocks distinct;
- `cell_zero`, `pages_zero`: a page of zero bytes holds unwritten cells;
- `memGrow_pre`, `memGrow_ret`: `Mem::grow`'s precondition on the empty `Mem`, and what it leaves;
- `c1070_step`: the call.

`Mem::grow` itself is taken by its contract, `Grow.GrowHoleAbortSpec`. No live block of the entry meets the function's frame:
`c1070_step` asks for it (`hlive`), for `Grow.GrowPre.memLive`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions LiveSwap)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr PagesAt CellAt cellAddr)
open ProverX64V3Clmul.Execute.WalkMem (pageRegs)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)

@[expose] public section

/-- **From 1074 on**: the `Mem` in the frame, `n` pages with the cells `cells`; its blocks and the others distinct. -/
structure PMem [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (u : Nat)
    (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64) (n used : Nat) (cells : Nat → Cell) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends PAft c g0 (memBlk pt pg n h u ++ bl) M g d where
  s : MemS c u h pt pg n used cells d.dmem
  nd : (memBlk pt pg n h u ++ bl).Nodup
  ptCap : 8 * pt.cap.toNat < 2 ^ 63
  ptForm : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0

end

public section

/-- **Zero bytes hold an unwritten cell.** -/
theorem cell_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 32, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    CellAt d a Cell.unwritten := by
  have key : ∀ o n, o + n ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) n 0 := fun o n ho ↦
    ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi ↦ by
      rw [addr_add]
      exact h _ (by omega)
  have k0 := key 0 8 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at k0
  exact ⟨k0, key 8 8 (by decide), key 16 8 (by decide), key 24 4 (by decide), key 28 1 (by decide)⟩

/-- **Zeroed pages hold unwritten cells.** -/
theorem pages_zero {d : DataMem} {pg : Nat → BitVec 64} {n : Nat}
    (h : ∀ i < n, ∀ j < 2097152, d.get? (pg i + BitVec.ofNat 64 j) = some 0) :
    ∀ i < SegRun.pageCells * n, CellAt d (cellAddr pg i) Cell.unwritten := fun i hi ↦ by
  have hp : SegRun.pageCells = 65536 := rfl
  have hc : SegRun.cellBytes = 32 := rfl
  have h1 : i / 65536 < n := Nat.div_lt_of_lt_mul (by rw [← hp]; exact hi)
  have h2 : i % 65536 < 65536 := Nat.mod_lt _ (by decide)
  refine cell_zero fun j hj ↦ ?_
  unfold cellAddr
  rw [addr_add, hp, hc]
  exact h _ h1 _ (by omega)

/-- Blocks that are apart and not empty are distinct. -/
theorem nodup_of_apart {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hp : ∀ b ∈ l, 0 < b.2) :
    l.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab e ↦ ?_) h
  subst e
  have := hp a ha
  unfold Apart at hab
  omega

section
variable [Host] {c : Call} {bl : List Region} {M : DataMem → Prop} {σ' : RtState} {d1 d2 : MachineData}
  {Sm : Nat} {u : Nat} {h : GPowHdr}

/-- **`Mem::grow`'s precondition** on the empty `Mem`. -/
theorem memGrow_pre (he : Entry c) (hS : Sm + Grow.growFrame = c.S)
    (hlive : ∀ b ∈ c.σ.live, Apart b.1 b.2 c.fr.base (frameSize + 8)) (hrt : c.fr.RtNow σ' bl d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) (hdf : d1.df = false) (hdi : reg d1 .rdi = memA c)
    (hsi : (reg d1 .rsi).toNat < 2 ^ 63) (hh : ProverAsm.Statement.RawVec.RawVecAt d1.dmem (memA c) ⟨0, 8⟩)
    (hl : WordAt d1.dmem (memA c + 16#64) 8 0) : Grow.GrowPre c.rt Sm σ' ⟨0, 8⟩ 0 d1 := by
  obtain ⟨w1, w2, w3, w4⟩ := win_safe he hrt hd hk (o := 1496) (n := 744) (by decide) (by decide) (by decide)
  obtain ⟨hs1, -, hs4, hsb⟩ := stack_facts he
  have hF : frameSize = 2896 := rfl
  have hx := frame_off he (o := 1496) (by decide)
  have hb0 : (⟨0, 8⟩ : VecHdr).block 8 = [] := rfl
  have hfn : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  exact
    { rt := hS ▸ he.ok.rtPre_call hrt hd hk
      df := (by call_rule hdf)
      mem := hdi ▸ w2
      memNoWrap := hdi ▸ w1
      memStack := by
        rw [hdi, hS, hd]
        unfold Apart
        rw [hsb, hx]
        omega
      memOwn := fun p ⟨r, hr, hp⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hr
        rw [hdi] at hp
        exact (w4 p hp).1
      memGot := hdi ▸ w3
      memLive := fun b hb hpos ↦ by
        have hap : Apart b.1 b.2 c.fr.base (frameSize + 8) := by
          rcases (hrt.live b).mp hb with hb | hb
          · exact Fr.apart_of_heapish hpos (by decide) (hrt.heapish hb) he.ok.frame_clean
          · exact hlive b hb
        rw [hdi]
        unfold Apart at hap ⊢
        rw [hx]
        have : Grow.memBytes = 744 := rfl
        omega
      hdr := hdi ▸ hh
      lenW := hdi ▸ hl
      le := Nat.zero_le _
      cap := by decide
      live := fun b hb ↦ by rw [hb0] at hb; cases hb
      blockStack := fun b hb ↦ by rw [hb0] at hb; cases hb
      idx := hsi }

/-- **What `Mem::grow` leaves**: the `Mem` with its pages of unwritten cells, the runtime with their blocks. -/
theorem memGrow_ret (he : Entry c) (hS : Sm + Grow.growFrame = c.S) (hrt : c.fr.RtNow σ' bl d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) (hdi : reg d1 .rdi = memA c) {n0 : Nat} (h0 : 0 < n0)
    (hsi : (reg d1 .rsi).toNat = n0 - 1) (hw : MemW c d1.dmem)
    (hg : GPowAt d1.dmem (c.fr.base + BitVec.ofNat 64 1544) h (ProverAsm.Model.Hints.GPow.new u))
    (hgb : ∀ X ∈ h.blocks (ProverAsm.Model.Hints.GPow.new u), X ∈ bl) (hnd : bl.Nodup)
    (hq : Grow.GrowPost c.rt Sm σ' ⟨0, 8⟩ 0 d1 d2) (hhole : HoleKept d1 d2) :
    ∃ (σ'' : RtState) (pt : VecHdr) (pg : Nat → BitVec 64),
      RtPost c.rt c.S σ' σ'' (InRange (memA c) 768) d1 d2 ∧ d2.df = false ∧ 8 * pt.cap.toNat < 2 ^ 63 ∧
      (pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0) ∧
      c.fr.RtNow σ'' ((pt.block 8 ++ pageRegs pg ((n0 - 1) / 65536 + 1)) ++ bl) d2 ∧
      ((pt.block 8 ++ pageRegs pg ((n0 - 1) / 65536 + 1)) ++ bl).Nodup ∧
      MemS c u h pt pg ((n0 - 1) / 65536 + 1) n0 (fun _ ↦ Cell.unwritten) d2.dmem := by
  unfold Grow.GrowPost at hq
  rw [hdi, hsi, hS] at hq
  dsimp only at hq
  have hL : Grow.pagesTo 0 (n0 - 1) = (n0 - 1) / 65536 + 1 := by simp [Grow.pagesTo]
  have hb0 : (⟨0, 8⟩ : VecHdr).block 8 = [] := rfl
  rw [hL, hb0] at hq
  obtain ⟨σ'', pt, ps, hrel, hused, hhdr, hlen, hle, hcap, hbl, hps, -, hpg, hlive, -, hno, -, hdf,
    hpn, hpt, hsrc, hal⟩ := hq
  have e0 : InRegions ([] : List Region) = fun _ ↦ False :=
    funext fun _ ↦ propext ⟨fun ⟨_, hX, _⟩ ↦ (by cases hX), False.elim⟩
  have hpost : RtPost c.rt c.S σ' σ''
      (fun p ↦ InRange (memA c) 24 p ∨ InRange (memA c + 736#64) 8 p ∨ InRegions [] p) d1 d2 := by
    unfold RtPost
    rw [← e0]
    exact hrel
  rw [Nat.sub_zero] at hps
  have hG : ∀ p, InRange (memA c) 24 p ∨ InRange (memA c + 736#64) 8 p ∨ InRegions [] p → InRange (memA c) 768 p :=
    fun p hp ↦ by
      rcases hp with hp | hp | ⟨X, hX, -⟩
      · exact Nat.lt_of_lt_of_le hp (by decide)
      · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
        rw [show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl, addr_add _ 736 i]
        exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
      · cases hX
  have hpost' : RtPost c.rt c.S σ' σ'' (InRange (memA c) 768) d1 d2 :=
    ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h ↦ h.imp_right (Or.imp_right (Or.imp_left (hG a))),
      fun a h ↦ (hpost.2.2.2.2.1 a h).imp_right (Or.imp_right (hG a)), hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩
  -- the pages, by number
  have hpreg : pageRegs (fun i ↦ ps.getD i 0) ((n0 - 1) / 65536 + 1) = ps.map (·, Grow.pageBytes) := by
    refine List.ext_getElem (by simp [pageRegs, hps]) fun i h1 h2 ↦ ?_
    have hi : i < ps.length := by simpa using h2
    simp only [pageRegs, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  -- the frame's bytes that the callee leaves
  obtain ⟨w1, w2, w3, w4⟩ := win_safe he hrt hd hk (o := 1496) (n := 768) (by decide) (by decide) (by decide)
  have keep : ∀ j, 1520 ≤ j → j < 2264 → (j < 2232 ∨ 2240 ≤ j) →
      d2.dmem.get? (c.fr.base + BitVec.ofNat 64 j) = d1.dmem.get? (c.fr.base + BitVec.ofNat 64 j) := fun j h1 h2 h3 ↦ by
    have hin : InRange (memA c) 768 (c.fr.base + BitVec.ofNat 64 j) := by
      rw [show c.fr.base + BitVec.ofNat 64 j = memA c + BitVec.ofNat 64 (j - 1496) by
        rw [addr_add, show 1496 + (j - 1496) = j by omega]]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
    have hne : ∀ i, 1496 ≤ i → i < 2264 → c.fr.base + BitVec.ofNat 64 j = c.fr.base + BitVec.ofNat 64 i → j = i :=
      fun i _ h5 e ↦ ofNat_eq (by omega) (by omega) ((BitVec.add_right_inj _).mp e)
    refine hpost.2.2.2.1 _ ?_
    rintro (h | h | (h | h | ⟨X, hX, -⟩) | h)
    · exact (w4 _ hin).1 h
    · exact (w4 _ hin).2 (scratchRet_of_scratch' h)
    · obtain ⟨i, hi1, hi2, e⟩ := win_frame h
      have := hne i hi1 (by omega) e
      omega
    · rw [show memA c + 736#64 = c.fr.base + BitVec.ofNat 64 2232 from addr_add _ 1496 736] at h
      obtain ⟨i, hi1, hi2, e⟩ := win_frame h
      have := hne i (by omega) (by omega) e
      omega
    · cases hX
    · have := w2 (j - 1496) (by omega)
      rw [addr_add, show 1496 + (j - 1496) = j by omega, Option.isNone_iff_eq_none.mp h] at this
      cases this
  have kword : ∀ {o v : Nat}, 1520 ≤ o → o + 8 ≤ 2264 → (o + 8 ≤ 2232 ∨ 2240 ≤ o) →
      WordAt d1.dmem (c.fr.base + BitVec.ofNat 64 o) 8 v → WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 h3 hw ↦ word_same hw fun i hi ↦ by
      rw [addr_add]
      exact keep _ (by omega) (by omega) (by omega)
  -- the new blocks
  have hls : LiveSwap σ' σ'' [] (pt.block 8 ++ ps.map (·, Grow.pageBytes)) := fun b ↦ by
    rw [hlive b, List.mem_append]
  have hnew : ∀ b ∈ pt.block 8 ++ ps.map (·, Grow.pageBytes),
      Handed c.S σ' σ'' (fun _ ↦ False) d1 d2 b.1 b.2 := fun b hb ↦ by
    have hbl : b ∈ σ''.live := (hls b).2 (.inr hb)
    have hm := hpost.2.2.1.2.2 b hbl
    refine ⟨hm.1, hm.2.1, fun i hi ↦ ?_⟩
    have ho : σ'.own (b.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
      rcases hsrc _ ⟨b, hb, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ with h | h | ⟨X, hX, -⟩
      · exact .inl h
      · exact .inr h
      · cases hX
    have hhp : c.fr.Heapish (b.1 + BitVec.ofNat 64 i) := ho.elim (hrt.own _) (Fr.Keeps.heapish hk)
    exact ⟨ho.imp_right .inl, hpost.2.2.1.1 b hbl i hi, fun hs ↦
      he.ok.not_scratchRet_of_heapish hhp (he.ok.scratch_sub hd hs)⟩
  have hrt2 := RtNow.fresh he.ok hrt hk hpost (fun q hq hown ↦ by
    have hq' : InRange (memA c) 744 q := by
      rcases hq with hq | hq | ⟨X, hX, -⟩
      · exact Nat.lt_of_lt_of_le hq (by decide)
      · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hq
        rw [show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl, addr_add _ 736 i]
        exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
      · cases hX
    exact hno q ⟨_, List.mem_singleton_self _, hq'⟩ hown) hls hnew hhole
  have hnd2 : ((pt.block 8 ++ ps.map (·, Grow.pageBytes)) ++ bl).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, fun a ha b hb e ↦ ?_⟩, hnd, fun a ha b hb e ↦ ?_⟩
    · unfold VecHdr.block
      split
      · exact List.nodup_nil
      · exact List.nodup_singleton _
    · exact hpn.map fun a b e ↦ congrArg Prod.fst e
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      exact hpt p hp (e ▸ ha)
    · exact handed_new hrt (hnew a ha) (rtNow_pos hrt2 (List.mem_append_left _ ha)) (e ▸ hb)
  have hform : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0 := by
    have h0 : pt.cap ≠ 0 := fun e ↦ by
      rw [e] at hle
      exact absurd hle (by simp)
    have hin : (pt.ptr, 8 * pt.cap.toNat) ∈ pt.block 8 := by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _
    refine ⟨(hpost.2.2.1.2.2 (pt.ptr, 8 * pt.cap.toNat) (hbl _ hin).1).2.2.1, ?_⟩
    rcases hal with e | e
    · rw [e]; decide
    · exact e
  refine ⟨σ'', pt, fun i ↦ ps.getD i 0, hpost', hdf, hcap, hform, by rw [hpreg]; exact hrt2, by rw [hpreg]; exact hnd2, ?_⟩
  have hused' : WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 2232) 8 n0 := by
    have : memA c + 736#64 = c.fr.base + BitVec.ofNat 64 2232 := addr_add _ 1496 736
    rw [this, show n0 - 1 + 1 = n0 by omega] at hused
    exact hused
  have hget : ∀ i (hi : i < ps.length), ps.getD i 0 = ps[i] := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact
    { w := ⟨kword (by decide) (by decide) (by decide) hw.rdC, kword (by decide) (by decide) (by decide) hw.rdP,
        kword (by decide) (by decide) (by decide) hw.rdL, kword (by decide) (by decide) (by decide) hw.lkC,
        kword (by decide) (by decide) (by decide) hw.lkM, kword (by decide) (by decide) (by decide) hw.lkG,
        kword (by decide) (by decide) (by decide) hw.lkI, kword (by decide) (by decide) (by decide) hw.prog,
        kword (by decide) (by decide) (by decide) hw.cnt⟩
      gp := by
        refine ProverX64V3Clmul.Hints.GPowAt.of_agree hg fun p hin ↦ ?_
        rcases hin with hin | ⟨X, hX, hin⟩
        · obtain ⟨j, h1, h2, rfl⟩ := win_frame hin
          have : ProverX64V3Clmul.Hints.gpowBytes = 648 := rfl
          exact keep j (by omega) (by omega) (by omega)
        · exact held_gift he hrt hd hk (o := 1496) (n := 768) (by decide) hpost' (.inl ⟨X, hgb X hX, hin⟩)
      pages :=
        { hdr := hhdr
          len := hlen
          le := hle
          ptr := fun i hi ↦ by
            have hi' : i < ps.length := by rw [hps]; exact hi
            have h1 := (hpg i hi').1
            rw [Nat.zero_add] at h1
            show WordAt _ _ 8 (ps.getD i 0).toNat
            rw [hget i hi']
            exact h1
          cell := pages_zero fun i hi j hj ↦ by
            have hi' : i < ps.length := by rw [hps]; exact hi
            have h1 := (hpg i hi').2.2 j (by rw [List.length_replicate]; exact hj)
            rw [List.getElem_replicate] at h1
            show d2.dmem.get? (ps.getD i 0 + BitVec.ofNat 64 j) = some 0
            rw [hget i hi']
            exact h1 }
      used := hused' }

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {u : Nat} {h : GPowHdr}

omit [Host] in
/-- `c1070`'s call, the frame's `Mem` the callee's. -/
theorem ok_c1070F : callOk2 [] [] [(0, 1504, 170)] c1070 c1074 12 wk1070.S0 lim0 [(0, 1496, 1496 + 768)] [] = true ∧
    writesWithin wk1070.S0 (limF ++ []) = true := by
  decide +kernel

/-- **1070's step**: `Mem::grow(n0 - 1)` returns with the pages (1074), or an allocation fails. `Sm` is the stack of its
callees; `hlive`: no live block of the entry meets the frame. -/
theorem c1070_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) {Sm : Nat} (hS : Sm + Grow.growFrame = c.S)
    (hgrow : Grow.GrowHoleAbortSpec c.rt Sm) (hlive : ∀ b ∈ c.σ.live, Apart b.1 b.2 c.fr.base (frameSize + 8))
    (hM : HeldM c bl M) (hnd : bl.Nodup) {n0 : Nat} (h36 : g 36 = BitVec.ofNat 64 n0) (h0 : 0 < n0) (hn0 : n0 < 2 ^ 63)
    (hA : AtD k c D c1070 (PGm c g0 bl M u h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ g' pt pg, (∀ j, j ≠ 170 → g' j = g j) ∧
      g' 170 = pt.ptr ∧
      AtD k c D c1074 (PMem c g0 bl M u h pt pg ((n0 - 1) / 65536 + 1) n0 (fun _ ↦ Cell.unwritten)) g' st') st := by
  have hP : PGm c g0 bl M u h g st.data := hA.p
  obtain ⟨hok, hwr⟩ := ok_c1070F
  obtain ⟨rsp, rdi, rsi⟩ := call_c1070_0
  have hrs : c1070.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hreg0 := region0 hrs hA
  have hMb : HeldM c (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl) M := hM.mono fun X hX ↦
    List.mem_append_right _ hX
  obtain ⟨mw, mh, ml, -⟩ := memW_1070 hA
  refine At2.walk hp hA wk1070 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hW := callOk2_within hok
  obtain ⟨σ', hrt⟩ := hP.rt
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have at0 : ∀ {r : Reg64} {n : Nat}, wk1070.S0.reg r = some (.ptr 0 n) →
      reg st1.data r = c.fr.base + BitVec.ofNat 64 n := fun {r n} hr ↦ by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (c1070.envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq hreg0, BitVec.ofInt_natCast]
  have hrsp1 : rspOf st1.data = c.fr.base := (at0 (n := 0) rsp).trans (BitVec.add_zero _)
  have hdi : reg st1.data .rdi = memA c := at0 (n := 1496) rdi
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (n0 - 1) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    show BinOp.apply .sub .W64 (g 36) (BitVec.ofNat 64 1) = _
    rw [h36]
    simp only [BinOp.apply, low_W64, ext_W64]
    have e : BitVec.ofNat 64 n0 = BitVec.ofNat 64 (n0 - 1) + BitVec.ofNat 64 1 := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel h0]
    rw [e, BitVec.add_sub_cancel]
  have hsi' : (reg st1.data .rsi).toNat = n0 - 1 := by
    rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
  have hmem1 : M st1.data.dmem := hMb _ _ (fun _ hh ↦ held_leaf he hrs hA hm hW hrt hh) hP.mem
  have hfs : FrSame c st.data.dmem st1.data.dmem := frame_same (wl := []) he hrs hA hP.toPAft hm hwr
    fun q hq ↦ (by cases hq)
  obtain ⟨mh1, ml1⟩ := pagesHdr_same hfs mh ml
  have hg1 := gpow_same hP.gp hfs fun X hX a ha ↦
    held_leaf he hrs hA hm hW hrt (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
  have hnd1 : (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl).Nodup :=
    List.nodup_append.mpr ⟨nodup_of_apart hP.disj.2 fun b hb ↦ rtNow_pos hrt (List.mem_append_left _ hb), hnd,
      fun a ha b hb e ↦ hP.fresh a ha (e ▸ hb)⟩
  refine (hdr_call (o := 1496) (n := 768) (old := []) (Stp := AllocAbort) he hl (A := c1070) (B := c1074) (mA := [])
    rfl rfl rfl rfl rfl rfl rfl rfl (σ := []) (resM := [(0, 1504, 170)]) (by decide) (by decide) (by decide) hok
    (P' := fun g' d ↦ (∀ j, j ≠ 170 → g' j = g j) ∧ ∃ pt pg, g' 170 = pt.ptr ∧
      PMem c g0 bl M u h pt pg ((n0 - 1) / 65536 + 1) n0 (fun _ ↦ Cell.unwritten) g' d)
    hA (fun a h ↦ .inl h) hm hpc hrsp1 (fun _ hb ↦ (by cases hb)) hrt1 (fun r b sz h12 hr ↦ ?_)
    (hgrow σ' ⟨0, 8⟩ 0) (memGrow_pre he hS hlive hrt1 hrsp1 hkm (hm.df.trans hP.df) hdi (by rw [hsi']; omega) mh1 ml1)
    fun d2 hq ↦ ?_).mono fun st' hh ↦ ?_
  · have hr' : (c1070.regions g)[r]? = some (b, sz) := hr
    rw [Cut.regions_get, List.getElem?_eq_none (show c1070.rs.length ≤ r from h12)] at hr'
    cases hr'
  · obtain ⟨σ'', pt, pg, hpost, hdf2, hcap, hform, hrt2, hnd2, hs⟩ := memGrow_ret he hS hrt1 hrsp1 hkm hdi h0 hsi'
      (mw.same hfs) hg1 (fun X hX ↦ List.mem_append_left _ hX) hnd1 hq.1 hq.2
    refine ⟨⟨σ'', hpost.1.imp_right fun hk a ha ↦ hk a fun h ↦ ha (.inl (h.elim id False.elim)), hpost.2.1, hpost.2.2.1,
      hpost.2.2.2.1.mono fun a h ↦ h.imp_right (Or.imp_right (Or.imp_left .inl)),
      fun a h ↦ (hpost.2.2.2.2.1 a h).imp_right (Or.imp_right .inl), hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩, ?_⟩
    have hgk : ∀ j, j ≠ 170 → gC [] [] [(0, 1504, 170)] (c1070.envAt k g st.data) d2 j = g j := fun j hj ↦
      gC_gok [] [] [(0, 1504, 170)] (c1070.envAt k g st.data) d2 j (by
        simp only [exOf, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem, decide_eq_false_iff_not,
          List.mem_cons, List.not_mem_nil, or_false]
        exact hj)
    have h170 : gC [] [] [(0, 1504, 170)] (c1070.envAt k g st.data) d2 170 = pt.ptr := by
      have e : gC [] [] [(0, 1504, 170)] (c1070.envAt k g st.data) d2 170 =
        word d2.dmem ((c1070.envAt k g st.data).base 0 + BitVec.ofNat 64 1504) := rfl
      have w := hs.pages.hdr.2
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at w
      rw [e, Env.base_eq hreg0, ProverAsm.Runtime.word_of_wordAt w, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨hgk, pt, pg, h170, ?_⟩
    have hap : ∀ X, X ∈ memBlk pt pg ((n0 - 1) / 65536 + 1) h u ++ bl ↔
        X ∈ (pt.block 8 ++ pageRegs pg ((n0 - 1) / 65536 + 1)) ++
          (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl) := by
      intro X
      unfold memBlk
      rw [List.append_assoc]
    exact
      { df := hdf2
        ghosts := fun j hj ↦ (hgk j (by omega)).trans (hP.ghosts j hj)
        rt := ⟨σ'', rtNow_mem hrt2 hap⟩
        mem := hMb _ _ (fun _ ha ↦ held_gift he hrt1 hrsp1 hkm (o := 1496) (n := 768) (by decide) hpost ha) hmem1
        s := hs
        nd := by
          unfold memBlk
          rw [List.append_assoc]
          exact hnd2
        ptCap := hcap
        ptForm := hform }
  · rcases hh with ⟨g', hB⟩ | hh
    · obtain ⟨hk, pt, pg, h1, h2⟩ := hB.p
      exact .inr ⟨g', pt, pg, hk, h1, { hB with p := h2 }⟩
    · exact .inl hh

#guard_axioms c1070_step

end

end ProverX64V3Clmul.Execute.ExecOnce
