module

public import ProverAsm.Contract.Prove.BuildRows
public import ProverAsm.Contract.Prove.LateLink
public import ProverAsm.Contract.Prove.RunArgs
public import ProverAsm.Contract.Bus.LayoutMove
public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Heavy

/-!
# The build's arguments at 118

`buildIn_of_at118`: where `layout::build` starts, its arguments are those of the run that `prove_execution` was given,
at the layout that `layout_of` left, and each byte that they are read from is still the caller's (`CallerByte`): it is
data memory, none of the runtime's, off the stack of the call and none that the warm call holds.

**Open.** `BuildCaller`: where the caller puts the program; its writer is the walk of `cpu::prove`. `RunKnown`: the run
is one of the executor; its writer is that of `RunRows`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks vecBuf bufOf)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run)
open ProverAsm.Model.Orch (Execution Blocks)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

@[expose] public section

variable {cold : Option Nat}
variable {Block : Type}

/-- **The run is that of the program `prog` with the steps `steps`**, wherever its heap is. -/
def RunKnownAt (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program)
    (ks : Blocks) : Prop :=
  ∀ g buf cap L inputs, RunRows prog img steps (argsOf e g program ks buf cap L inputs) ∧
    RunCounters prog.logSize (argsOf e g program ks buf cap L inputs)

/-- **The run is one of the executor**: wherever its heap is, its rows are those of a run of a program (`RunRows`,
`RunCounters`). -/
def RunKnown (e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program)
    (ks : Blocks) : Prop :=
  ∃ (prog : LeanIsaProgram) (κ : Nat) (img : MemoryImage κ) (steps : Array Step), RunKnownAt prog img steps e program ks

/-- **Where the caller puts the program**, for the entry `m` of `prove_execution`: its 216 bytes are off the GOT slots,
the run, the lanes' `Vec` and the heap blocks; its blocks are off the run's bytes and the `Vec`'s, and are none of the
run's blocks. -/
structure BuildCaller [Kraken.Labels] (bl rbl : List HeapBlock) (m : MachineData) : Prop where
  got : GotApart (reg m .rsi) 216
  exec : Apart (reg m .rsi) 216 (reg m .rdx) 296
  lanes : Apart (reg m .rsi) 216 (reg m .rcx) 24
  blocks : ∀ b ∈ bl ++ rbl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg m .rsi) 216 q
  code : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg m .rdx) 296 q ∧ ¬ InRange (reg m .rcx) 24 q
  new : ∀ b ∈ bl, b ∉ rbl

/-- **A byte of the caller's** at the state `m1` with the runtime at `σ1`, since the entry `mx` with `Sx` bytes of
stack. -/
structure CallerByte [Kraken.Labels] (H : HoldSet) (Sx : Nat) (mx : MachineData) (σ1 : RtState) (m1 : MachineData)
    (q : BitVec 64) : Prop where
  some : (m1.dmem.get? q).isSome
  own : ¬ σ1.own q
  got : GotApart q 1
  stack : ¬ scratchRet mx Sx q
  held : ¬ H.F q

/-- The regions of the build's arguments: what it reads, the blocks that it frees and the trace's. -/
def argRegions (a : BuildArgs) (m1 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m1 ++ (a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56))

/-- **What `BuildPre` asks of the build's arguments** `a` at 118, and of the frame and the runtime there. -/
structure BuildIn [Kraken.Labels] (rt : Runtime) (H : HoldSet) (Sx S : Nat) (mx : MachineData) (σ1 : RtState)
    (m1 : MachineData) (a : BuildArgs) : Prop where
  df : m1.df = false
  align : (rspOf m1).toNat % 16 = 0
  rt : RtPre rt S σ1 m1
  low : 8 ≤ (rspOf m1).toNat
  top : NoWrap (rspOf m1) 2888
  stack : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q
  frame : ∀ q, Fragment.InFrag m1 2888 q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ GotApart q 1
  offLive : StackOffLive σ1 (Fragment.fragBase m1) (2888 + 8)
  liveIn : proveBuildLoc.liveIn m1
  atStart : a.AtStart proveBuildLoc m1 m1.dmem
  at_ : a.LanesHeld → ∀ d, (∀ p, a.inputs p → d.get? p = m1.dmem.get? p) → a.At32 proveBuildLoc m1 d
  inputs : ∀ p, a.inputs p → CallerByte H Sx mx σ1 m1 p ∨ InRange (proveBuildLoc.layout m1) 208 p
  mine : ∀ r ∈ argRegions a m1, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → CallerByte H Sx mx σ1 m1 q
  apart : (argRegions a m1).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  live : ∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ σ1.live
  rows : BuildRows a
  shifts : ShiftsFit a.layout
  placeWrap : NoWrap (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).1
    (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).2
  place : ∀ p, InRange (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).1
    (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).2 p → a.inputs p ∧ CallerByte H Sx mx σ1 m1 p
  layoutOff : LayoutOff proveBuildLoc a m1

/-- **What holds of the caller's bytes at 118**, between the entry `mx`, the state `d` at 69 and the state `m1`: `rbl`
are the blocks of the run and of its lanes, `bs` the layout's. -/
structure CallerFacts [Kraken.Labels] (rt : Runtime) (H : HoldSet) (Sx S : Nat) (σ σ1 : RtState)
    (mx d m1 : MachineData) (bl rbl bs : List HeapBlock) : Prop where
  own : OwnFrame σ 2888 d
  rtd : RtPre rt S σ d
  align : (rspOf d).toNat % 16 = 0
  rsp : rspOf m1 = rspOf d
  rt1 : RtAt rt σ1 m1.dmem
  stackD : ∀ q, scratch d S q ∨ Fragment.InFrag d 2888 q → scratchRet mx Sx q
  stack1 : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q
  mapD : ∀ q, scratchRet mx Sx q → (d.dmem.get? q).isSome
  kept : KeptOff σ.own d.dmem m1.dmem
  gift : NoGift σ σ1 d
  live0 : LiveApart σ mx.dmem
  old : ∀ b ∈ bl ++ rbl, b ∈ σ.live ∧ b ∈ σ1.live ∧ NoWrap b.1 b.2 ∧ 0 < b.2
  objs : ∀ o ∈ [((reg mx .rdx, 296) : HeapBlock), (reg mx .rcx, 24), (reg mx .rsi, 216)],
    NoWrap o.1 o.2 ∧ ∀ q, InRange o.1 o.2 q → CallerByte H Sx mx σ1 m1 q ∧
      d.dmem.get? q = mx.dmem.get? q ∧ m1.dmem.get? q = mx.dmem.get? q
  blks : ∀ b ∈ bl ++ rbl, ∀ q, InRange b.1 b.2 q → CallerByte H Sx mx σ1 m1 q ∧
    d.dmem.get? q = mx.dmem.get? q ∧ m1.dmem.get? q = mx.dmem.get? q
  news : ∀ b ∈ bs, b ∈ σ1.live ∧ b ∉ σ.live ∧ NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → CallerByte H Sx mx σ1 m1 q
  layout : LayoutLeft σ σ1 d m1 (frameAt m1 2432) bs (proveLayoutOfLoc.layoutRs d)
  mu : (proveLayoutOfLoc.layoutRs d).shape.mu ≤ Whir.maxLogStack
  execD : execAt d = reg mx .rdx
  rsiD : reg d .rsi = reg mx .rsi
  program : proveBuildLoc.program m1 = reg mx .rsi
  lanes : proveBuildLoc.blocks m1 = reg mx .rcx
  exec : proveBuildLoc.exec m1 = reg mx .rdx
  liveIn : proveBuildLoc.liveIn m1
  count : 0 < wordOf m1.dmem (off (reg mx .rsi) 16) 8

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {q : BitVec 64}

omit [Kraken.Labels] in
/-- Two blocks that are live and not the same are apart. -/
theorem live_pair (hla : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') :
    Apart b.1 b.2 b'.1 b'.2 :=
  @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hla.2.1 _ hb _ hb' hne

omit [Kraken.Labels] in
/-- Live blocks, each listed once, are pairwise apart. -/
theorem live_pairwise (hla : LiveApart σ d) {l : List (BitVec 64 × Nat)} (hl : ∀ b ∈ l, b ∈ σ.live) (hn : l.Nodup) :
    l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
  (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem fun hb hb' hne ↦ live_pair hla (hl _ hb) (hl _ hb') hne

theorem byte_got {a : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 :=
  fun l hl i hi hx ↦ h l hl i hi (BarFix.one hx ▸ hq)

omit [Kraken.Labels] in
/-- The frame above the callees' return address is in the frame with it. -/
theorem rsp_frag {m : MachineData} (hq : InRange (rspOf m) 2888 q) : Fragment.InFrag m 2888 q := by
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  have := inFrag_slot (m := m) (o := 0) (n := 2888) (Nat.le_refl _) hi
  rwa [show frameAt m 0 = rspOf m from BitVec.add_zero _] at this

end

section
variable [Host] {rt : Runtime} {H : HoldSet} {S T : Nat} {σ σ1 : RtState} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {me mx d m1 : MachineData} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat}

/-- The run's address at `192(%rsp)`, which `layout_of`'s stretch does not write. -/
theorem exec_word (hown : OwnFrame σ 2888 d) {S : Nat} (h0 : S ≤ (rspOf d).toNat)
    (hsame : SameOutside d.dmem m1.dmem fun p ↦ σ.own p ∨ scratch d S p ∨ (d.dmem.get? p).isNone ∨
      InRegions (proveLayoutOfLoc.frame d) p) {i : Nat} (hi : i < 8) :
    m1.dmem.get? (frameAt d 192 + BitVec.ofNat 64 i) = d.dmem.get? (frameAt d 192 + BitVec.ofNat 64 i) := by
  have hnum : ∀ k < 2888, (frameAt d k).toNat = (rspOf d).toNat + k := fun k hk ↦
    (slot_num hown.top (o := k) (k := 1) (by omega) (by decide)).1
  refine hsame _ ?_
  have hin : Fragment.InFrag d 2888 (frameAt d 192 + BitVec.ofNat 64 i) :=
    inFrag_slot (o := 192) (n := 8) (by decide) hi
  obtain ⟨j, hj, e⟩ := range_offset hin
  have hm : (d.dmem.get? (frameAt d 192 + BitVec.ofNat 64 i)).isSome := by
    have := hown.map (192 + i) (by omega)
    rwa [← ProverAsm.Runtime.add_ofNat_add] at this
  have e2 : (frameAt d 192 + BitVec.ofNat 64 i).toNat = (rspOf d).toNat + 192 + i := by
    rw [frameAt_add, hnum _ (by omega)]
    omega
  have htop := hown.top
  unfold NoWrap at htop
  rintro (hx | hx | hx | ⟨r, hr, hx⟩)
  · rw [e] at hx
    exact hown.own j hj hx
  · have h01 := Fragment.sub_toNat (x := rspOf d) (n := S) h0
    unfold scratch at hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e2] at hx
    omega
  · exact ProverAsm.Runtime.not_none_of_some hm hx
  · simp only [proveLayoutOfLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hx
    · rw [NativeRustcX64.Sym.inRange_iff (by rw [hnum 0 (by decide)]; omega), hnum 0 (by decide), e2] at hx
      omega
    · rw [NativeRustcX64.Sym.inRange_iff (by rw [hnum 152 (by decide)]; omega), hnum 152 (by decide), e2] at hx
      omega
    · rw [NativeRustcX64.Sym.inRange_iff (by rw [hnum 200 (by decide)]; omega), hnum 200 (by decide), e2] at hx
      omega

/-- **The caller's bytes at 118**, from the state `d` at 69 and what `layout_of`'s stretch leaves. `hobjF`, `hblkF`,
`hnewF`: the held set has no byte of the caller's objects, of its blocks and of a new block. -/
theorem callerFacts_of_ok {XR : ExecRepr RunTrace Block} (hA : At69 mx d) (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1)
    (hX : ProverX64V3Clmul.Shim.ProveExec.HeadRepr XR)
    (hpre : ProveExecutionFreedPre shimRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hobjF : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24),
    (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q → ¬ H.F q)
    (hblkF : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → ¬ H.F q)
    (hnewF : ∀ b ∈ σ1.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → ¬ H.F q) :
    ∃ bs, CallerFacts rt H (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs := by
  obtain ⟨a0, B, hh, -, -⟩ := headPre_of hX hpre
  obtain ⟨⟨hrt, -, -, -, -, hlive, hoff, -, -, -, -, hobj⟩, hO⟩ := hpre
  rw [List.append_assoc] at hlive hoff
  obtain ⟨-, hal, hown, hrtd, -⟩ := hA.layoutPre hh hL
  replace hown : OwnFrame σ 2888 d := hown
  obtain ⟨bs, hfr, hng, -, hregs, hslots, hpl, -, hfresh, hleft, hmu⟩ := id hok
  obtain ⟨hr1, hat1, hkl, hko, -, hsame⟩ := id hfr
  have hfeq : ∀ k, frameAt m1 k = frameAt d k := fun k ↦ by unfold frameAt; rw [hr1]
  -- the stack and the frame
  have hsd : ∀ q, scratch d (S + 8) q ∨ Fragment.InFrag d 2888 q → scratchRet mx (S + hF.P + 8) q :=
    fun q hq ↦ hA.stack hh rfl (Nat.le_refl _) hq
  have hs1 : ∀ q, scratch m1 (S + 8) q ∨ Fragment.InFrag m1 2888 q → scratchRet mx (S + hF.P + 8) q :=
    fun q hq ↦ hA.stack hh hr1 (Nat.le_refl _) hq
  have hfrW : ∀ q, InRegions (proveLayoutOfLoc.frame d) q → Fragment.InFrag d 2888 q := by
    rintro q ⟨r, hr, hx⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    simp only [proveLayoutOfLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact inFrag_slot (o := 0) (n := 144) (by decide) hi
    · exact inFrag_slot (o := 152) (n := 40) (by decide) hi
    · exact inFrag_slot (o := 200) (n := 2688) (by decide) hi
  -- a byte of the caller's is as at the entry
  have carry : ∀ q, (mx.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet mx (S + hF.P + 8) q →
      d.dmem.get? q = mx.dmem.get? q ∧ m1.dmem.get? q = mx.dmem.get? q ∧ ¬ σ1.own q := fun q hm ho hs ↦ by
    have e1 : d.dmem.get? q = mx.dmem.get? q := hA.same q fun hx ↦ hs
      (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx))
    have hd : (d.dmem.get? q).isSome := by rw [e1]; exact hm
    refine ⟨e1, (hsame q ?_).trans e1, fun hx ↦ (hng q hx).elim ho (ProverAsm.Runtime.not_none_of_some hd)⟩
    rintro (hx | hx | hx | hx)
    · exact ho hx
    · exact hs (hsd q (.inl hx))
    · exact ProverAsm.Runtime.not_none_of_some hd hx
    · exact hs (hsd q (.inr (hfrW q hx)))
  -- the caller's objects
  have objB : ∀ o ∈ [((reg mx .rdx, 296) : HeapBlock), (reg mx .rcx, 24), (reg mx .rsi, 216)],
      NoWrap o.1 o.2 ∧ ∀ q, InRange o.1 o.2 q → CallerByte H (S + hF.P + 8) mx σ1 m1 q ∧
        d.dmem.get? q = mx.dmem.get? q ∧ m1.dmem.get? q = mx.dmem.get? q := fun o ho ↦ by
    have hg : GotApart o.1 o.2 ∧ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296),
        (reg mx .rcx, 24), (reg mx .r8, 48)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
      rcases ho with rfl | rfl | rfl
      · exact ⟨hO.got (reg mx .rdx, 296) (by simp), by simp⟩
      · exact ⟨hO.got (reg mx .rcx, 24) (by simp), by simp⟩
      · exact ⟨hC.got, by simp⟩
    obtain ⟨g1, g2, g3⟩ := hobj o hg.2
    refine ⟨g2, fun q hq ↦ ?_⟩
    have hm := BarFix.mapped g1 hq
    obtain ⟨i, hi, e⟩ := range_offset hq
    obtain ⟨o1, o2⟩ := g3 i hi
    rw [← e] at o1 o2
    obtain ⟨c1, c2, c3⟩ := carry q hm o1 o2
    exact ⟨⟨by rw [c2]; exact hm, c3, byte_got hg.1 hq, o2, hobjF o hg.2 q hq⟩, c1, c2⟩
  -- the caller's blocks
  have blkB : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → CallerByte H (S + hF.P + 8) mx σ1 m1 q ∧
      d.dmem.get? q = mx.dmem.get? q ∧ m1.dmem.get? q = mx.dmem.get? q := fun b hb q hq ↦ by
    have hl := hlive b hb
    have hm := BarFix.mapped (hrt.2.2.1.2.2 b hl).1 hq
    obtain ⟨i, hi, e⟩ := range_offset hq
    have o1 := hrt.2.2.1.1 b hl i hi
    have o2 := hoff b hb i hi
    rw [← e] at o1 o2
    obtain ⟨c1, c2, c3⟩ := carry q hm o1 o2
    exact ⟨⟨by rw [c2]; exact hm, c3, byte_got (hrt.2.2.2.2.1.2.1 b hl) hq, o2, hblkF b hb q hq⟩, c1, c2⟩
  -- the layout's blocks
  have newB : ∀ b ∈ bs, b ∈ σ1.live ∧ b ∉ σ.live ∧ NoWrap b.1 b.2 ∧
      ∀ q, InRange b.1 b.2 q → CallerByte H (S + hF.P + 8) mx σ1 m1 q := fun b hb ↦ by
    obtain ⟨⟨f1, f2, f3⟩, f4, f5⟩ := hfresh b hb
    refine ⟨f4, f5, f2, fun q hq ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    obtain ⟨g1, g2, -⟩ := f3 i hi
    refine ⟨f1 i hi, g2, byte_got (hat1.2.2.2.1 b f4) hq, fun hx ↦ ?_, hnewF b f4 f5 _ hq⟩
    have hm : (mx.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := by
      obtain ⟨j, hj, e⟩ := range_offset hx
      rw [e]
      exact hrt.1.2.2 j hj
    rcases g1 with g | g | g
    · exact hrt.2.2.2.1 _ hx g
    · exact ProverAsm.Runtime.not_none_of_some (hA.kept _ hm) g
    · exact g
  -- the registers and the frame's words
  have exd : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rsd : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  have r12 : reg m1 .r12 = reg mx .rsi :=
    (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans rsd
  have rbx : reg m1 .rbx = reg mx .rcx :=
    (hregs (.rbx, fun m ↦ reg m .rcx) (by simp [proveLayoutOfLoc])).trans (hA.args .rcx (by simp))
  have ex1 : proveBuildLoc.exec m1 = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf m1.dmem (frameAt m1 192) 8) = _
    rw [hfeq, ← exd]
    show _ = BitVec.ofNat 64 (wordOf d.dmem (frameAt d 192) 8)
    exact congrArg _ (ProverAsm.Runtime.wordOf_congr fun i hi ↦ exec_word hown hrtd.1.1 hsame hi)
  have oP := objB (reg mx .rsi, 216) (by simp)
  have hword : wordOf m1.dmem (off (reg mx .rsi) 16) 8 = wordOf d.dmem (off (reg d .rsi) 16) 8 := by
    rw [rsd]
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
    rw [off, ProverAsm.Runtime.add_ofNat_add]
    have := oP.2 _ (inRange_offset (show 16 + i < 216 by omega))
    exact this.2.2.trans this.2.1.symm
  have hlayA : proveLayoutOfLoc.layout d = frameAt m1 2432 := (hfeq 2432).symm
  rw [hlayA] at hleft
  refine ⟨bs, {
    own := hown
    rtd := hrtd
    align := hal
    rsp := hr1
    rt1 := hat1
    stackD := hsd
    stack1 := hs1
    mapD := fun q hq ↦ ?_
    kept := hko
    gift := hng
    live0 := hrt.2.2.1
    old := fun b hb ↦ ?_
    objs := objB
    blks := blkB
    news := newB
    layout := hleft
    mu := hmu
    execD := exd
    rsiD := rsd
    program := r12
    lanes := rbx
    exec := ex1
    liveIn := ?_
    count := ?_ }⟩
  · obtain ⟨j, hj, e1⟩ := range_offset hq
    exact hA.kept q (by rw [e1]; exact hrt.1.2.2 j hj)
  · have := hrt.2.2.1.2.2 b (hlive b hb)
    exact ⟨hlive b hb, hkl b (hlive b hb), this.2.1, this.2.2.2.2.1⟩
  · have := (hslots (frameAt d 112, 8, wordOf d.dmem (off (reg d .rsi) 16) 8) (by simp [proveLayoutOfLoc])).2
    show wordOf m1.dmem (frameAt m1 112) 8 = wordOf m1.dmem (off (reg m1 .r12) 16) 8
    rw [hfeq, this, r12, hword]
  · rw [hword]
    show 0 < proveLayoutOfLoc.progLen d
    rw [hpl]
    exact Nat.two_pow_pos _

/-- **The caller's bytes at 118.** -/
theorem callerFacts_of_at118 (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionHeldPre H shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx) :
    ∃ bs, CallerFacts rt H (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs := by
  obtain ⟨hpre, hH, hOff, hhid⟩ := h
  have hlive := hpre.1.2.2.2.2.2.1
  rw [List.append_assoc] at hhid hlive
  exact callerFacts_of_ok h1.head h1.layout (headRepr_run Block) hpre hL hC (fun _ ho q hq hf ↦ hOff.range ho q hf hq)
    (fun b hb _ hq hf ↦ hH.not_live (hlive b hb) (hhid b hb) hf hq) fun _ hb hn _ hq hf ↦
    h1.held.not_live hb (fun hbL ↦ hn (hH.hid _ hbL).1) hf hq

/-- **The program's instructions at 118** are in one of the program's blocks. -/
theorem instr_block {bs rbl : List HeapBlock} {Sx S : Nat} (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl rbl bs)
    (prog1 : shimRepr.programAt m1.dmem (reg mx .rsi) program bl) : ∃ b ∈ bl,
      0 < 48 * wordOf m1.dmem (off (reg mx .rsi) 16) 8 ∧
      NoWrap (BitVec.ofNat 64 (wordOf m1.dmem (off (reg mx .rsi) 8) 8)) (48 * wordOf m1.dmem (off (reg mx .rsi) 16) 8) ∧
      ∀ q, InRange (BitVec.ofNat 64 (wordOf m1.dmem (off (reg mx .rsi) 8) 8))
        (48 * wordOf m1.dmem (off (reg mx .rsi) 16) 8) q → InRange b.1 b.2 q := by
  have hnwP : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (F.old b (List.mem_append_left _ hb)).2.2.1
  have hpos := F.count
  obtain ⟨⟨p, ⟨cp, hv0, hv1, hv2, hle, -⟩, -⟩, -⟩ := progAt_of_programAt prog1 hnwP
  have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2
  have w2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv2).2
  have hmem : (BitVec.ofNat 64 (wordOf m1.dmem (off (reg mx .rsi) 8) 8), 48 * cp) ∈ bl := by
    have hblk := prog1.2.2
    have hc : fieldOf m1.dmem (reg mx .rsi) 0 = cp := by
      show wordOf m1.dmem (reg mx .rsi + BitVec.ofNat 64 (8 * 0)) 8 = cp
      rw [Nat.mul_zero, BitVec.add_zero]
      exact w0
    rw [hblk]
    unfold ProverAsm.Model.End.programBlocks
    simp only [List.append_assoc]
    refine List.mem_append_left _ ?_
    unfold ProverAsm.Model.End.vecBlock
    rw [hc, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact List.mem_singleton_self _
  have hw := hnwP _ hmem
  refine ⟨_, hmem, by omega, ?_, fun q hq ↦ ?_⟩
  · unfold NoWrap at hw ⊢
    dsimp only at hw
    omega
  · exact Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ (by omega))

/-- **The run, the program and the lanes at 118**, and the first two at 69. -/
theorem run_at118 {bs : List HeapBlock} {Sx S : Nat} (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hprog : shimRepr.programAt mx.dmem (reg mx .rsi) program bl)
    (hex : (runRepr Block).execAt mx.dmem (reg mx .rdx) e ebl)
        (hv : (runRepr Block).vecAt mx.dmem (reg mx .rcx) ks kbl) :
    (shimRepr.programAt d.dmem (reg mx .rsi) program bl ∧ (runRepr Block).execAt d.dmem (reg mx .rdx) e ebl) ∧
      shimRepr.programAt m1.dmem (reg mx .rsi) program bl ∧ (runRepr Block).execAt m1.dmem (reg mx .rdx) e ebl ∧
      (runRepr Block).vecAt m1.dmem (reg mx .rcx) ks kbl := by
  have oE := F.objs (reg mx .rdx, 296) (by simp)
  have oV := F.objs (reg mx .rcx, 24) (by simp)
  have oP := F.objs (reg mx .rsi, 216) (by simp)
  have mE : ∀ b ∈ ebl, b ∈ bl ++ (ebl ++ kbl) := fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have mP : ∀ b ∈ bl, b ∈ bl ++ (ebl ++ kbl) := fun b hb ↦ List.mem_append_left _ hb
  have mK : ∀ b ∈ kbl, b ∈ bl ++ (ebl ++ kbl) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have progD : shimRepr.programAt d.dmem (reg mx .rsi) program bl :=
    ProverAsm.Model.End.ProgramRepr.programAt_copy hprog (fun i hi ↦ (oP.2 _ (inRange_offset hi)).2.1)
      fun b hb i hi ↦ (F.blks b (mP b hb) _ (inRange_offset hi)).2.1
  have prog1 : shimRepr.programAt m1.dmem (reg mx .rsi) program bl :=
    ProverAsm.Model.End.ProgramRepr.programAt_copy hprog (fun i hi ↦ (oP.2 _ (inRange_offset hi)).2.2)
      fun b hb i hi ↦ (F.blks b (mP b hb) _ (inRange_offset hi)).2.2
  have exD : (runRepr Block).execAt d.dmem (reg mx .rdx) e ebl := (runRepr Block).execAt_move hex
    (fun i hi ↦ (oE.2 _ (inRange_offset hi)).2.1) fun b hb i hi ↦ (F.blks b (mE b hb) _ (inRange_offset hi)).2.1
  have ex1' : (runRepr Block).execAt m1.dmem (reg mx .rdx) e ebl := (runRepr Block).execAt_move hex
    (fun i hi ↦ (oE.2 _ (inRange_offset hi)).2.2) fun b hb i hi ↦ (F.blks b (mE b hb) _ (inRange_offset hi)).2.2
  have v1 : (runRepr Block).vecAt m1.dmem (reg mx .rcx) ks kbl := by
    obtain ⟨w1, w2, w3, w4⟩ := id hv
    have hf : ∀ k < 3, fieldOf m1.dmem (reg mx .rcx) k = fieldOf mx.dmem (reg mx .rcx) k := fun k hk ↦
      Moved.word fun i hi ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact (oV.2 _ (inRange_offset (by omega))).2.2
    unfold ExecRepr.vecAt
    rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
    refine ⟨w1, w2, (runRepr Block).lanesAt_frame w3 fun i hi ↦ ?_, w4⟩
    refine (F.blks (BitVec.ofNat 64 (fieldOf mx.dmem (reg mx .rcx) 1), 200 * fieldOf mx.dmem (reg mx .rcx) 0)
      (mK _ ?_) _ (inRange_offset (show i < 200 * fieldOf mx.dmem (reg mx .rcx) 0 by omega))).2.2
    rw [w4]
    unfold ProverAsm.Model.End.vecBlock
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact List.mem_singleton_self _
  exact ⟨⟨progD, exD⟩, prog1, ex1', v1⟩

/-- **The build's arguments at 118 are those of the run**: `a` holds in each memory that agrees with `m1` on `a.inputs`,
which are the caller's bytes and the layout's; its blocks and the trace's are the run's and the lanes'. -/
structure ArgBytes [Kraken.Labels] (mx d m1 : MachineData) (bl rbl bs : List HeapBlock) (a : BuildArgs) : Prop where
  layout : a.layout = proveLayoutOfLoc.layoutRs d
  inputs : ∀ q, a.inputs q ↔ argBytes (reg mx .rdx) (reg mx .rcx) (reg mx .rsi) (bl ++ rbl)
    (fun q ↦ InRange (frameAt m1 2432) 208 q ∨ InRegions bs q) q
  at_ : ∀ d', (∀ p, a.inputs p → d'.get? p = m1.dmem.get? p) → a.At32 proveBuildLoc m1 d'
  perm : (a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)).Perm rbl

/-- **`ArgBytes`, and the rows are those of a run of a program.** -/
structure ArgsOfRun [Kraken.Labels] (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (mx d m1 : MachineData) (bl rbl bs : List HeapBlock) (a : BuildArgs) :
    Prop extends ArgBytes mx d m1 bl rbl bs a where
  rows : RunRows prog img steps a ∧ a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img
      steps) ∧
      RunCounters prog.logSize a

/-- **The build's arguments at 118**, for a run without unconstrained reads. -/
theorem argBytes_of_at118 {bs : List HeapBlock} {Sx S : Nat}
    (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl (ebl ++ kbl) bs) (hun : e.unconstrainedReads = [])
    (hprog : shimRepr.programAt mx.dmem (reg mx .rsi) program bl)
    (hex : (runRepr Block).execAt mx.dmem (reg mx .rdx) e ebl) (hv : (runRepr Block).vecAt mx.dmem (reg mx .rcx) ks kbl)
    :
    ∃ g buf cap inputs, ArgBytes mx d m1 bl (ebl ++ kbl) bs (argsOf e g program ks buf cap (proveLayoutOfLoc.layoutRs d)
        inputs) := by
  obtain ⟨-, prog1, ex1, v1⟩ := run_at118 F hprog hex hv
  have hnwP : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (F.old b (List.mem_append_left _ hb)).2.2.1
  have oE := F.objs (reg mx .rdx, 296) (by simp)
  have oV := F.objs (reg mx .rcx, 24) (by simp)
  obtain ⟨g, a, rfl, hAt, hperm⟩ := args_of_run (la := frameAt m1 2432) (L := proveLayoutOfLoc.layoutRs d)
    (Li := fun q ↦ InRange (frameAt m1 2432) 208 q ∨ InRegions bs q) prog1 ex1 v1 hun hnwP oE.1
    (fun i hi ↦ (oV.2 _ (inRange_offset hi)).1.some) fun d' hd ↦ (F.layout.layout d' hd).1
  refine ⟨g, _, _, _, {
    layout := rfl
    inputs := fun q ↦ by rw [← List.append_assoc]; exact Iff.rfl
    at_ := fun d' hd ↦ ?_
    perm := by rw [F.exec]; exact hperm }⟩
  have := hAt d' hd
  unfold BuildArgs.At32
  rw [F.lanes, F.program, F.exec]
  exact this

theorem argsOfRun_of_at118 {bs : List HeapBlock} {Sx S : Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ}
    {steps : Array Step}
    (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hreads : wordOf mx.dmem (off (reg mx .rdx) 48) 8 = 0)
    (hprog : shimRepr.programAt mx.dmem (reg mx .rsi) program bl)
    (hex : (runRepr Block).execAt mx.dmem (reg mx .rdx) e ebl) (hv : (runRepr Block).vecAt mx.dmem (reg mx .rcx) ks kbl)
    (hrun : RunKnownAt prog img steps e program ks) : ∃ a, ArgsOfRun prog img steps mx d m1 bl (ebl ++ kbl) bs a ∧
      ∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs := by
  obtain ⟨⟨progD, exD⟩, -⟩ := run_at118 F hprog hex hv
  have hun : e.unconstrainedReads = [] := by
    obtain ⟨g, hR, -⟩ := hex
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hR.urLen).2
    rw [hreads] at this
    exact List.length_eq_zero_iff.mp this.symm
  have hnwP : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (F.old b (List.mem_append_left _ hb)).2.2.1
  have oE := F.objs (reg mx .rdx, 296) (by simp)
  obtain ⟨g, buf, cap, inputs, B⟩ := argBytes_of_at118 F hun hprog hex hv
  refine ⟨_, { toArgBytes := B, rows := ⟨(hrun _ _ _ _ _).1, ?_, (hrun _ _ _ _ _).2⟩ }, _, _, _, _, _, rfl⟩
  obtain ⟨g', hR', -⟩ := exD
  refine layoutRs_of_args (hrun g' 0 0 (proveLayoutOfLoc.layoutRs d) fun _ ↦ False).1 ?_ ?_
  · rw [F.execD]
    exact hR'.execAt oE.1 hun
  · rw [F.rsiD]
    exact (progAt_of_programAt progD hnwP).1

/-- **The regions of the arguments** are the caller's and pairwise apart. -/
theorem argRegions_apart {bs : List HeapBlock} {Sx S : Nat} {a : BuildArgs}
    (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl (ebl ++ kbl) bs) (hO : ObjsApart (ebl ++ kbl) mx)
    (hC : BuildCaller bl (ebl ++ kbl) mx) (A : ArgBytes mx d m1 bl (ebl ++ kbl) bs a)
    (prog1 : shimRepr.programAt m1.dmem (reg mx .rsi) program bl) :
    (∀ r ∈ argRegions a m1, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → CallerByte H Sx mx σ1 m1 q) ∧
      (argRegions a m1).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨insB, hinsB, hinsP, hinsW, hinsI⟩ := instr_block F prog1
  have oE := F.objs (reg mx .rdx, 296) (by simp)
  have oV := F.objs (reg mx .rcx, 24) (by simp)
  have oP := F.objs (reg mx .rsi, 216) (by simp)
  have mP : ∀ b ∈ bl, b ∈ bl ++ (ebl ++ kbl) := fun b hb ↦ List.mem_append_left _ hb
  have mR : ∀ b ∈ ebl ++ kbl, b ∈ bl ++ (ebl ++ kbl) := fun b hb ↦ List.mem_append_right _ hb
  have htb : ∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ ebl ++ kbl :=
    fun b hb ↦ A.perm.subset hb
  have hreg : argRegions a m1 = [(reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .rsi, 24),
      (BitVec.ofNat 64 (wordOf m1.dmem (off (reg mx .rsi) 8) 8), 48 * wordOf m1.dmem (off (reg mx .rsi) 16) 8)] ++
      (a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)) := by
    unfold argRegions buildReads
    rw [F.lanes, F.program, F.exec]
  have p24 : ∀ q, InRange (reg mx .rsi) 24 q → InRange (reg mx .rsi) 216 q := fun q hq ↦
    Nat.lt_of_lt_of_le hq (by decide)
  have nw24 : NoWrap (reg mx .rsi) 24 := by
    have := oP.1
    unfold NoWrap at this ⊢
    dsimp only at this
    omega
  have hap24 : ∀ {b : BitVec 64} {n : Nat}, Apart (reg mx .rsi) 216 b n → Apart b n (reg mx .rsi) 24 := fun h ↦ by
    unfold Apart at h ⊢
    omega
  have hins2 : ∀ q, InRange (BitVec.ofNat 64 (wordOf m1.dmem (off (reg mx .rsi) 8) 8))
      (48 * wordOf m1.dmem (off (reg mx .rsi) 16) 8) q → ¬ InRange (reg mx .rdx) 296 q ∧ ¬ InRange (reg mx .rcx) 24 q ∧
        ¬ InRange (reg mx .rsi) 24 q ∧ ∀ b ∈ ebl ++ kbl, ¬ InRange b.1 b.2 q := fun q hq ↦ by
    have hq := hinsI q hq
    refine ⟨(hC.code _ hinsB q hq).1, (hC.code _ hinsB q hq).2, fun hx ↦
      hC.blocks _ (mP _ hinsB) q hq (p24 q hx), fun b hb hx ↦ hC.new _ hinsB ?_⟩
    rw [live_eq F.live0 (F.old _ (mP _ hinsB)).1 (F.old b (mR b hb)).1 hq hx]
    exact hb
  have hblkO : ∀ b ∈ ebl ++ kbl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg mx .rdx) 296 q ∧
      ¬ InRange (reg mx .rcx) 24 q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ⟨hO.blocks b hb i hi (reg mx .rdx, 296) (by simp), hO.blocks b hb i hi (reg mx .rcx, 24) (by simp)⟩
  rw [hreg]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨show 0 < 296 by decide, oE.1, fun q hq ↦ (oE.2 q hq).1⟩
      · exact ⟨show 0 < 24 by decide, oV.1, fun q hq ↦ (oV.2 q hq).1⟩
      · exact ⟨show 0 < 24 by decide, nw24, fun q hq ↦ (oP.2 q (p24 q hq)).1⟩
      · exact ⟨hinsP, hinsW, fun q hq ↦ (F.blks _ (mP _ hinsB) q (hinsI q hq)).1⟩
    · have hb := mR r (htb r hr)
      exact ⟨(F.old r hb).2.2.2, (F.old r hb).2.2.1, fun q hq ↦ (F.blks r hb q hq).1⟩
  · have hpair := hO.pair
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpair
    have i1 := Fragment.apart_of_disjoint (by decide : 0 < 296) hinsP oE.1 hinsW fun q hq hx ↦ (hins2 q hx).1 hq
    have i2 := Fragment.apart_of_disjoint (by decide : 0 < 24) hinsP oV.1 hinsW fun q hq hx ↦ (hins2 q hx).2.1 hq
    have i3 := Fragment.apart_of_disjoint (by decide : 0 < 24) hinsP nw24 hinsW fun q hq hx ↦ (hins2 q hx).2.2.1 hq
    refine List.pairwise_append.mpr ⟨?_, ?_, fun r hr r' hr' ↦ ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
        List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl | rfl
        · exact hpair.1.1
        · exact hap24 hC.exec
        · exact i1
      · rcases hr with rfl | rfl
        · exact hap24 hC.lanes
        · exact i2
      · subst hr
        exact i3
    · exact live_pairwise F.live0 (fun b hb ↦ (F.old b (mR b (htb b hb))).1) (A.perm.nodup_iff.mpr hO.nodup)
    · have hb := htb r' hr'
      obtain ⟨-, -, w1, w2⟩ := F.old r' (mR r' hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Fragment.apart_of_disjoint (by decide : 0 < 296) w2 oE.1 w1 fun q hq hx ↦ (hblkO r' hb q hx).1 hq
      · exact Fragment.apart_of_disjoint (by decide : 0 < 24) w2 oV.1 w1 fun q hq hx ↦ (hblkO r' hb q hx).2 hq
      · exact Fragment.apart_of_disjoint (by decide : 0 < 24) w2 nw24 w1 fun q hq hx ↦
          hC.blocks r' (mR r' hb) q hx (p24 q hq)
      · exact Fragment.apart_of_disjoint hinsP w2 hinsW w1 fun q hq hx ↦ (hins2 q hq).2.2.2 r' hb hx

/-- **The layout's placements** are in one of its heap blocks, and the layout lies at each address with its 208 bytes
when its heap blocks' bytes are where they were. -/
theorem layout_facts118 {bs : List HeapBlock} {Sx S : Nat} {rbl : List HeapBlock} {a : BuildArgs}
    (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl rbl bs) (A : ArgBytes mx d m1 bl rbl bs a) :
    vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24 ∈ bs ∧ LayoutOff proveBuildLoc a m1 := by
  obtain ⟨hLat, hbsL⟩ := F.layout.layout m1.dmem fun _ _ ↦ rfl
  constructor
  · obtain ⟨-, -, -, ⟨p, ⟨cp, hv0, -, -, hle, -⟩, -⟩, -⟩ := id hLat
    have h0 : 0 < (proveLayoutOfLoc.layoutRs d).placements.length := placements_pos _ _ _
    have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2
    have e0 : fieldOf m1.dmem (off (frameAt m1 2432) 72) 0 = wordOf m1.dmem (off (frameAt m1 2432) 72) 8 := by
      show wordOf m1.dmem (off (frameAt m1 2432) 72 + BitVec.ofNat 64 (8 * 0)) 8 = _
      rw [Nat.mul_zero, BitVec.add_zero]
    rw [hbsL]
    refine List.mem_append_right _ ?_
    unfold vecBuf
    rw [e0, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact List.mem_singleton_self _
  · intro d' w hd hw
    rw [A.layout]
    refine layoutAt_move hLat (fun i hi ↦ hw i hi) fun q hq ↦ ?_
    rw [← hbsL] at hq
    obtain ⟨b', hb', hx'⟩ := id hq
    have hcb := (F.news b' hb').2.2.2 q hx'
    refine hd q ((A.inputs q).mpr (.inr (.inr (.inr (.inr (.inr hq)))))) hcb.some
      (fun hx ↦ hcb.stack (F.stack1 q (.inr (rsp_frag hx)))) fun ⟨b, hb, hx⟩ ↦ ?_
    have hbl := F.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_left _ hb)))
    have := live_eq F.rt1.2.1 hbl.2.1 (F.news b' hb').1 hx hx'
    exact (F.news b' hb').2.1 (this ▸ hbl.1)

/-- **The frame and the runtime at 118.** -/
theorem frame_facts118 {bs rbl : List HeapBlock} {Sx S : Nat} (F : CallerFacts rt H Sx S σ σ1 mx d m1 bl rbl bs) :
    RtPre rt S σ1 m1 ∧ (∀ q, Fragment.InFrag m1 2888 q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ GotApart q 1) ∧
      StackOffLive σ1 (Fragment.fragBase m1) (2888 + 8) := by
  have hbase : Fragment.fragBase m1 = Fragment.fragBase d := by
    show rspOf m1 - _ = rspOf d - _
    rw [F.rsp]
  have hown := F.own
  refine ⟨?_, fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · have hrtd := F.rtd
    have hsr : ∀ q, scratchRet m1 S q → scratchRet d S q := fun q hq ↦ by
      unfold scratchRet at hq ⊢
      rwa [F.rsp] at hq
    refine ⟨⟨by rw [F.rsp]; exact hrtd.1.1, by rw [F.rsp]; exact hrtd.1.2.1, fun i hi ↦ ?_⟩, F.rt1.1, F.rt1.2.1,
      fun q hq ho ↦ ?_, F.rt1.2.2, fun l hl i hi hq ↦ hrtd.2.2.2.2.2 l hl i hi (hsr _ hq)⟩
    · rw [F.rsp]
      exact F.kept _ (hrtd.2.2.2.1 _ (inRange_offset hi)) (hrtd.1.2.2 i hi)
    · have hq := hsr q hq
      obtain ⟨i, hi, e1⟩ := range_offset hq
      refine (F.gift q ho).elim (hrtd.2.2.2.1 q hq) (ProverAsm.Runtime.not_none_of_some ?_)
      rw [e1]
      exact hrtd.1.2.2 i hi
  · have hq : Fragment.InFrag d 2888 q := by
      unfold Fragment.InFrag at hq ⊢
      rwa [hbase] at hq
    have hm := F.mapD q (F.stackD q (.inr hq))
    obtain ⟨i, hi, e2⟩ := range_offset hq
    have ho : ¬ σ.own q := by rw [e2]; exact hown.own i hi
    exact ⟨F.kept q ho hm, fun hx ↦ (F.gift q hx).elim ho (ProverAsm.Runtime.not_none_of_some hm),
      byte_got hown.got hq⟩
  · rcases F.layout.live b hb with hb' | hb'
    · rw [hbase]
      exact hown.live b hb'
    · have h8 := hown.low
      have htop := hown.top
      unfold NoWrap at htop
      refine Fragment.apart_of_disjoint (F.rt1.2.1.2.2 b hb).2.2.2.2.1 (by decide) (F.news b hb').2.2.1 ?_
        fun q hq hx ↦ ((F.news b hb').2.2.2 q hq).stack (F.stack1 q (.inr hx))
      unfold NoWrap
      rw [hbase, Fragment.fragBase_toNat h8]
      omega

/-- **The build's arguments at 118**, with what holds of the caller's bytes and of the run there. -/
theorem runIn_of_at118 {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionHeldPre H shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks) :
    ∃ a bs, CallerFacts rt H (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs ∧
      ArgsOfRun prog img steps mx d m1 bl (ebl ++ kbl) bs a ∧ ArgsKnown H d σ1 m1 a ∧
      BuildIn rt H (S + hF.P + 8) (S + 8) mx σ1 m1 a ∧ a.LanesHeld ∧
        ∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs := by
  obtain ⟨bs, F⟩ := callerFacts_of_at118 h1 h hL hC
  obtain ⟨⟨⟨-, -, hprog, hex, hv, -⟩, hO⟩, -, -, hhid⟩ := h
  obtain ⟨a, A, hspan⟩ := argsOfRun_of_at118 F h1.reads hprog hex hv hrun
  obtain ⟨hmine, hap⟩ := argRegions_apart F hO hC A.toArgBytes (run_at118 F hprog hex hv).2.1
  obtain ⟨hpb, hoffL⟩ := layout_facts118 F A.toArgBytes
  obtain ⟨hrt, hfrm, hlv⟩ := frame_facts118 F
  obtain ⟨hrw, hlay, hrc⟩ := A.rows
  rw [List.append_assoc] at hhid
  have htb : ∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ bl ++ (ebl ++ kbl) :=
    fun b hb ↦ List.mem_append_right _ (A.perm.subset hb)
  have hbin : ∀ q, InRegions bs q → a.inputs q ∧ CallerByte H (S + hF.P + 8) mx σ1 m1 q := fun q hq ↦ by
    refine ⟨(A.inputs q).mpr (.inr (.inr (.inr (.inr (.inr hq))))), ?_⟩
    obtain ⟨b, hb, hx⟩ := hq
    exact (F.news b hb).2.2.2 q hx
  refine ⟨a, bs, F, A, ⟨⟨prog, κ, img, steps, hrw, hlay⟩, A.layout, fun b hb ↦
      hhid b (htb b (List.mem_append_right _ hb)), (F.news _ hpb).1, fun hx ↦ (F.news _ hpb).2.1
        (F.old _ (htb _ hx)).1⟩, {
    df := F.layout.df
    align := by rw [F.rsp]; exact F.align
    rt := hrt
    low := by rw [F.rsp]; exact F.own.low
    top := by rw [F.rsp]; exact F.own.top
    stack := F.stack1
    frame := hfrm
    offLive := hlv
    liveIn := F.liveIn
    atStart := (A.at_ _ fun _ _ ↦ rfl).atStart hrt.2.2.1 fun b hb ↦
      (F.old b (htb b (List.mem_append_left _ hb))).2.1
    at_ := fun _ ↦ A.at_
    inputs := fun p hp ↦ ?_
    mine := hmine
    apart := hap
    live := fun b hb ↦ (F.old b (htb b hb)).2.1
    rows := buildRows_of_run hrw hrc hlay
    shifts := by rw [A.layout]; exact ProverAsm.Layout.X64.Build.shiftsFit_of_layoutOf F.mu
    placeWrap := (F.news _ hpb).2.2.1
    place := fun p hp ↦ hbin p ⟨_, hpb, hp⟩
    layoutOff := hoffL }, (A.at_ m1.dmem fun _ _ ↦ rfl).lanesHeld, hspan⟩
  rcases (A.inputs p).mp hp with hx | hx | hx | ⟨b, hb, hx⟩ | hx | hx
  · exact .inl ((F.objs (reg mx .rdx, 296) (by simp)).2 p hx).1
  · exact .inl ((F.objs (reg mx .rcx, 24) (by simp)).2 p hx).1
  · exact .inl ((F.objs (reg mx .rsi, 216) (by simp)).2 p hx).1
  · exact .inl (F.blks b hb p hx).1
  · exact .inr hx
  · exact .inl (hbin p hx).2

/-- `runIn_of_at118`, without the run's facts. -/
theorem buildIn_of_at118 (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionHeldPre H shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx) (hrun : RunKnown e program ks) :
    ∃ a, ArgsKnown H d σ1 m1 a ∧ BuildIn rt H (S + hF.P + 8) (S + 8) mx σ1 m1 a ∧ a.LanesHeld :=
  let ⟨_, _, _, _, hrun⟩ := hrun
  let ⟨a, _, _, _, hk, hI, hh, _⟩ := runIn_of_at118 h1 h hL hC hrun
  ⟨a, hk, hI, hh⟩

end

end

#guard_axioms layout_facts118
#guard_axioms buildIn_of_at118

end ProverAsm.Contract.Prove.EntryImage
