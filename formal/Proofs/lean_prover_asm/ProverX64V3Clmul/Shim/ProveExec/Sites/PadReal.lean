module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadCut
public meta import ProverX64V3Clmul.Shim.ProveExec.Sites.PadCut
public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.PastStep
public import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Heavy

/-!
# The pad tail's facts on the build's own run (118 to 1050)

`PadCut.lean` starts at 1050 from `PadAt`, `PadOff` and the word at `128(%rsp)`. Here the build's run gives them: at 1038 it has `PE`, and the block to
1050 writes the job in the frame.

- `ObjsOff`: at 118 what the pad tail's stretch may write is data memory, not the runtime's and not the frame; `objsOff_at118` gives it from the image at
  `prove_execution`'s entry;
- `PadReady`: the state at 1050, `TOPOLOGY` detected among its facts: the pool is ready (`Past`), as the function's first dispatch (215) leaves it;
- `TailCut`: what the tail asks at 1038, with nothing of the pool; `TailCut.ready`: 1038 to 1050 from it; `tail_cut`: the build's run has it;
- `tail_ready`: 1038 to 1050 on that run; `cut_ready`: a run to 1038 goes on to 1050; `ready_end`: to the tail's end (`PadDone`), by `pad_warm`; `end_first`: on the
  inline route the first chunk is zero when `memset` returns.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64
open ProverAsm.Layout.X64.Build (AtB PE Past c1038 blocksE bufs0 stepsOf inTaskS unm_none)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

@[expose] public section

/-- `1038` to `1050`: the job's words, as in `s1`; the frame's word 128 is not written. -/
theorem s1' : Runs (sl pe 1038 12) fr0 fun S' x => x = .fall ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .r14 = some (.reg .r14) ∧
    (∀ p ∈ ([(1344, .reg .rbx), (1352, .lit 65536), (1360, .reg .r14), (2192, .ptr 0 240), (2200, .ptr 0 1344),
      (320, .ptr 0 2192)] : List (Nat × Sym)), ∀ t < 8, findWrite 0 (p.1 + t) S'.mem = some (p.2, t)) ∧
    ∀ t < 8, findWrite 0 (128 + t) S'.mem = none := by
  decide +kernel

/-- **What the stretch may write** is data memory at the build's start, not the runtime's and not a byte of the frame. -/
def ObjsOff [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  ∀ o ∈ padObjs, ∀ q, InRange (o.at tb).1 (o.at tb).2 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ Fragment.InFrag m 2888 q

/-- The slice holds no byte of the frame's first 2208 and of a GOT slot. -/
def SliceOff [Kraken.Labels] (base : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  GotApart base (8 * n) ∧ ∀ q, InRange base (8 * n) q → ¬ InRange (rspOf m) 2208 q

/-- **What the pad tail asks of the state at 1038**, for `n` words at `base`, with the runtime at `σ` and `T` threads: the runtime with its stack, the
frame, the slice in RBX and R14, `IN_TASK` clear with its address at `128(%rsp)`, and `TOPOLOGY` detected. It says nothing of the pool. -/
structure TailCut [Host] (k : Nat) (rt : Runtime) (S T : Nat) (tb : BitVec 64) (base : BitVec 64) (n : Nat) (σ : RtState) (s : MachineState) :
    Prop where
  pc : s.pc = Host.addrOf (k + 1038)
  rt : RtPre rt (S + 8) σ s.data
  align : (rspOf s.data).toNat % 16 = 0
  df : s.data.df = false
  frame : FrameOk s.data
  got : GotApart (rspOf s.data) 2208
  rbx : reg s.data .rbx = base
  r14 : (reg s.data .r14).toNat = n
  map : Mapped s.data.dmem base (8 * n)
  noWrap : NoWrap base (8 * n)
  stack : ∀ q, InRange base (8 * n) q → ¬ scratchRet s.data (S + 8) q
  off : PadOff σ tb base n s.data
  slot : ProverAsm.Runtime.WordAt s.data.dmem (rspOf s.data + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  inTask : ProverAsm.Runtime.WordAt s.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  free : ¬ σ.own (tb + addrOf inTaskDtpoffLabel)
  topo : TopologyAt T s.data.dmem
  threads : T < 2 ^ 64
  sliceOff : SliceOff base n s.data

/-- **The state at 1050**, for `n` words at `base`, with the runtime at `σ` and `T` threads: all that `pad_warm` asks of the state. -/
structure PadReady [Host] (k : Nat) (rt : Runtime) (S T : Nat) (tb : BitVec 64) (base : BitVec 64) (n : Nat) (σ : RtState) (s : MachineState) :
    Prop where
  pc : s.pc = Host.addrOf (k + 1050)
  pad : PadAt rt S σ base n s.data
  off : PadOff σ tb base n s.data
  len : (reg s.data .r14).toNat = n
  slot : ProverAsm.Runtime.WordAt s.data.dmem (rspOf s.data + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  inTask : ProverAsm.Runtime.WordAt s.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  free : ¬ σ.own (tb + addrOf inTaskDtpoffLabel)
  topo : TopologyAt T s.data.dmem
  threads : T < 2 ^ 64
  sliceOff : SliceOff base n s.data

end

public section

section
variable [Host] {k : Nat} {st : MachineState}

/-- **1038 to 1050**: `pad_frame`, with the rest of the state. -/
theorem tail_frame (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1038)) (hF : FrameOk st.data) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 1050) ∧ rspOf s.data = rspOf st.data ∧ reg s.data .r14 = reg st.data .r14 ∧
        s.data.df = st.data.df ∧ Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange (rspOf st.data) 2208) ∧
        ∀ i < 8, s.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (128 + i)) = st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (128 + i))) ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1344#64) 8 (reg st.data .rbx).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1352#64) 8 65536 ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1360#64) 8 (reg st.data .r14).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat) st := by
  obtain ⟨S1, x1, hx, rfl, hrsp, h14, hw, hn⟩ := s1'
  have hwf := wf_fr hF
  refine blkE hp hx (by decide) (by decide) nofun hwf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc fun s M hpc1 => ?_
  have W : ∀ (o : Nat) (v : Sym), (∀ t < 8, findWrite 0 (o + t) S1.mem = some (v, t)) → o + 8 ≤ 2208 →
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8
        (v.eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0)).toNat := fun o v h ho =>
    wordAt_of_write M (r := 0) rfl ho h (Nat.mod_eq_of_lt (BitVec.isLt _))
  have P : ∀ {o : Nat} {z : Int}, BitVec.ofInt 64 z = BitVec.ofNat 64 o → rspOf st.data + BitVec.ofNat 64 o =
      (Sym.ptr 0 z).eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) := fun h => (ptr_eval h).symm
  refine .done _ ⟨⟨hpc1, (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.regs _ _ h14, M.df, M.kept hwf, fun q hq => ?_, fun i hi => ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine M.outside q fun r b n hb hc => hq ?_
    have hr : ([(rspOf st.data, 2208)] : List (BitVec 64 × Nat))[r]? = some (b, n) := hb
    cases r with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact (NativeRustcX64.Sym.inRange_iff hF.2).2 hc
    | succ r => cases hr
  · have h := M.mem 0 (rspOf st.data) 2208 rfl (128 + i) (by omega)
    unfold memByte at h
    rw [hn i hi] at h
    exact h
  · exact W 1344 _ (hw (1344, .reg .rbx) (by simp)) (by decide)
  · exact W 1352 _ (hw (1352, .lit 65536) (by simp)) (by decide)
  · exact W 1360 _ (hw (1360, .reg .r14) (by simp)) (by decide)
  · rw [P (o := 240) (z := 240) (by decide)]
    exact W 2192 _ (hw (2192, .ptr 0 240) (by simp)) (by decide)
  · rw [P (o := 1344) (z := 1344) (by decide)]
    exact W 2200 _ (hw (2200, .ptr 0 1344) (by simp)) (by decide)
  · rw [P (o := 2192) (z := 2192) (by decide)]
    exact W 320 _ (hw (320, .ptr 0 2192) (by simp)) (by decide)

/-- **1038 to 1050**, from the pool-free facts: `PadReady`, and what the block wrote. -/
theorem TailCut.ready {rt : Runtime} {S T n : Nat} {tb base : BitVec 64} {σ : RtState} (h : TailCut k rt S T tb base n σ st)
    (hp : NativeRustcX64.Placed pe k) :
    Eventually (step1 Host.exe) (fun s => PadReady k rt S T tb base n σ s ∧ rspOf s.data = rspOf st.data ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (rspOf st.data) 2208)) st := by
  refine (tail_frame hp h.pc h.frame).mono fun s ⟨⟨pc, rs, r14', df, kp, so, sl⟩, w1, w2, w3, w4, w5, w6⟩ => ?_
  rw [h.rbx] at w1
  rw [h.r14] at w3
  have own : ∀ q, InRange (rspOf st.data) 2208 q → ¬ σ.own q := fun q hq => (h.off q (.inl hq)).1
  have key : ∀ {o i : Nat}, o + i < 24 → s.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi => so _ fun hq =>
    (h.off _ (.inl hq)).2 (.static (topologyLabel, 24)) (List.mem_cons_of_mem _ List.mem_cons_self) (by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add hoi)
  refine ⟨{
    pc := pc
    pad := {
      rt := RtPre.of_same h.rt rs kp (W := InRange (rspOf st.data) 2208) so own h.got
      align := by rw [rs]; exact h.align
      df := df.trans h.df
      frame := ⟨by rw [rs]; exact fun i hi => kp _ (h.frame.1 i hi), by rw [rs]; exact h.frame.2⟩
      got := by rw [rs]; exact h.got
      slice := by rw [rs]; exact w1
      chunk := by rw [rs]; exact w2
      len := by rw [rs]; exact w3
      env := by rw [rs]; exact w4
      view := by rw [rs]; exact w5
      job := by rw [rs]; exact w6
      map := fun i hi => kp _ (h.map i hi)
      noWrap := h.noWrap
      off := fun q hq => ⟨fun hx => h.stack q hq (by unfold scratchRet at hx ⊢; rwa [rs] at hx), (h.off q (.inr hq)).1⟩ }
    off := fun q hq => h.off q (by rwa [rs] at hq)
    len := (congrArg BitVec.toNat r14').trans h.r14
    slot := ?_
    inTask := ?_
    free := h.free
    topo := ?_
    threads := h.threads
    sliceOff := ⟨h.sliceOff.1, by rw [rs]; exact h.sliceOff.2⟩ }, rs, kp, so⟩
  · rw [rs]
    refine h.slot.of_agree fun i hi => ?_
    rw [show (128#64) = BitVec.ofNat 64 128 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact sl i hi
  · refine h.inTask.of_agree fun i hi => so _ fun hx => (h.off _ (.inl hx)).2 (.cell (inTaskDtpoffLabel, 1)) List.mem_cons_self ?_
    exact ProverAsm.Runtime.inRange_add hi
  · obtain ⟨p, e, t1, t2, t3, t4⟩ := h.topo
    refine ⟨p, e, t1.of_agree fun i hi => ?_, t2.of_agree fun i hi => key (o := 8) (by omega), t3.of_agree fun i hi => key (o := 16) (by omega), t4⟩
    have := key (o := 0) (i := i) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

end

/-! ## The facts at 1038 -/

section
variable [Host] {rt : Runtime} {S T k : Nat} {σs σ : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The registers and the two words that the tail reads, at 1038. -/
theorem cut_regs (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
    (PE rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    rspOf st.data = rspOf m0 ∧ reg st.data .rbx = g 182 ∧ reg st.data .r14 = g 183 ∧
      ProverAsm.Runtime.WordAt st.data.dmem (rspOf m0 + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat ∧
      ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 := by
  have h17 : g 17 = Fragment.fragBase m0 := Fragment.base17 hA
  have h23 : g 23 = tb := hA.p.1.tls
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hA.p.1.base.2.2.2.1
  have e : ∀ x : BitVec 64, BinOp.apply .add .W64 x (addrOf inTaskDtpoffLabel) = x + addrOf inTaskDtpoffLabel := fun x => by
    simp [BinOp.apply, low, ext]
  refine ⟨?_, hA.m.regs .rbx (.var 182) rfl, hA.m.regs .r14 (.var 183) rfl, ?_, ?_⟩
  · refine (hA.m.regs .rsp (.ptr 0 8) rfl).trans ?_
    show g 17 + BitVec.ofInt 64 8 = _
    rw [h17]
    exact BitVec.sub_add_cancel _ _
  · have hv : inTaskS.eval (c1038.envAt k g st.data) = tb + addrOf inTaskDtpoffLabel := by
      show BinOp.apply .add .W64 (g 23) (addrOf inTaskDtpoffLabel) = _
      rw [h23, e]
    refine ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi => ?_
    have h := hA.m.known ⟨0, 136, 8, inTaskS⟩ (show _ ∈ c1038.words by decide +kernel) i hi
    have hb : (c1038.envAt k g st.data).base 0 = Fragment.fragBase m0 := h17
    rw [hv, hb, Fragment.fragBase_add m0 (by dsimp only; omega)] at h
    rw [show (128#64) = BitVec.ofNat 64 128 from rfl, ProverAsm.Runtime.add_ofNat_add, show 128 + i = 136 + i - 8 by omega,
      show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
    exact h
  · refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
    have h := hA.m.known ⟨4, 0, 1, .lit 0⟩ (show _ ∈ c1038.words by decide +kernel) i hi
    have hb : (c1038.envAt k g st.data).base 4 = tb + addrOf inTaskDtpoffLabel := h56
    rw [hb] at h
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact h

/-- The runtime's precondition at a state of the build with the start's RSP. -/
theorem past_rtPre (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64} {d : MachineData}
    (P : Past rt S σs T pool wp cell sc a it m0 σ d) (hr : rspOf d = rspOf m0) : RtPre rt S σ d := by
  replace h := buildPre_iff.1 h
  have hst := h.rtPre.1
  have scr : ∀ q, scratchRet d S q ↔ scratchRet m0 S q := fun q => by unfold scratchRet; rw [hr]
  have some0 : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hq
    exact hst.2.2 i hi
  have no : ∀ q, scratchRet m0 S q → ¬ (σs.own q ∨ Unm m0 q) := fun q hq hx =>
    hx.elim (h.rtPre.2.2.2.1 q hq) fun hu => unm_none hu (some0 q hq)
  refine ⟨⟨by rw [hr]; exact hst.1, by rw [hr]; exact hst.2.1, fun i hi => ?_⟩, P.rt.1.1, P.rt.1.2.1,
    fun q hq ho => no q ((scr q).1 hq) (P.own q ho), P.rt.1.2.2, fun l hl i hi hq => h.rtPre.2.2.2.2.2 l hl i hi ((scr _).1 hq)⟩
  rw [hr]
  cases hs : d.dmem.get? (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) with
  | some _ => rfl
  | none => exact absurd (P.none h (by rw [hs]; rfl)) (no _ (ProverAsm.Runtime.inRange_add hi))

omit [Host] in
/-- The threads' count fits a word. -/
theorem threads_lt [Kraken.Labels] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) : T < 2 ^ 64 := by
  by_cases hT : 2 ≤ T
  · have h1 := ((buildPre_iff.1 h).rtPre.2.2.1.2.2 _ (h.2.2.2.2.1.1.2.2.2.2.2.2.1 hT).2.1).2.2.2.1
    have h2 : T ≤ workerBytes * T := Nat.le_mul_of_pos_left _ (by decide)
    dsimp only at h1
    omega
  · omega

/-- **The rest of `q`** at 1038: its bytes are data memory, handed out along the build, and do not wrap around. -/
theorem slice_facts {it : BitVec 64} {d : MachineData}
    (hP : PE rt S σs T pool wp cell sc a k tb it m0 g d) :
    ∃ σ, Past rt S σs T pool wp cell sc a it m0 σ d ∧ NoWrap (g 182) (8 * (g 183).toNat) ∧
      GotApart (g 182) (8 * (g 183).toNat) ∧ ∀ q, InRange (g 182) (8 * (g 183).toNat) q → ¬ σ.own q ∧ (σs.own q ∨ Unm m0 q) ∧ (d.dmem.get? q).isSome := by
  obtain ⟨-, wins, placed, -, e182, e183, σ, ba, P, B⟩ := hP
  refine ⟨σ, P, ?_⟩
  by_cases h0 : (g 183).toNat = 0
  · rw [h0]
    exact ⟨Nat.le_of_lt (g 182).isLt, fun _ _ _ _ hq => absurd hq (Nat.not_lt_zero _), fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  have hx : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)) := by
    have hs : (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat := Array.size_replicate
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
    show _ ∈ ProverAsm.Layout.X64.Build.BufAddrs.blocks ba _
    unfold ProverAsm.Layout.X64.Build.BufAddrs.blocks
    rw [hs, B.q]
    exact List.mem_cons_self
  have hnw : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := (B.fresh _ hx (by dsimp only; omega)).2.2.2.1
  have e : (g 182).toNat = (g 95).toNat + 8 * placed := by
    rw [e182, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hn : (g 182).toNat + 8 * (g 183).toNat ≤ 2 ^ 64 := by omega
  have hin : ∀ q, InRange (g 182) (8 * (g 183).toNat) q → InRange (g 95) (8 * (g 94).toNat) q := fun q hq => by
    rw [NativeRustcX64.Sym.inRange_iff hn] at hq
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega
  refine ⟨hn, fun l hl i hi hq => P.rt.1.2.2.2.1 _ (B.byte hx (hin _ hq)).1 l hl i hi (hin _ hq), fun q hq => ?_⟩
  replace hin := hin q hq
  obtain ⟨b1, b2, b3⟩ := B.byte hx hin
  refine ⟨fun ho => ?_, b2, b3⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hin
  exact P.rt.1.2.1.1 _ b1 i hi ho

omit [Host] in
/-- The frame's first 2208 bytes do not wrap around. -/
theorem frame_noWrap [Kraken.Labels] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) : NoWrap (rspOf m0) 2208 := by
  have hrn : NoWrap (rspOf m0) 2888 := (buildPre_iff.1 h).frame.2.1
  unfold NoWrap at hrn ⊢
  omega

omit [Host] in
/-- They are bytes of the build's frame. -/
theorem frame_in [Kraken.Labels] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (q : BitVec 64) (hq : InRange (rspOf m0) 2208 q) :
    Fragment.InFrag m0 2888 q := by
  have hrn' := frame_noWrap h
  rw [NativeRustcX64.Sym.inRange_iff hrn'] at hq
  rw [(buildPre_iff.1 h).frame.inFrag_iff]
  omega

/-- **The build's run has the tail's facts at 1038.** -/
theorem tail_cut (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0)
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt (S + 8) σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    ∃ σ, TailCut k rt S T tb (g 182) (g 183).toNat σ st ∧ Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st.data := by
  have h' := buildPre_iff.1 h
  obtain ⟨rs, rbx, r14, hslot, htask⟩ := cut_regs hA
  obtain ⟨σ, P, hnw, hgs, hsl⟩ := slice_facts hA.p
  have hrn' := frame_noWrap h
  have hin := frame_in h
  have itIn : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
    have := ProverAsm.Runtime.inRange_add (a := tb + addrOf inTaskDtpoffLabel) (show 0 < 1 by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  obtain ⟨i1, i2, -⟩ := hO (.cell (inTaskDtpoffLabel, 1)) List.mem_cons_self _ itIn
  refine ⟨σ, {
    pc := hA.pc
    rt := past_rtPre h P rs
    align := by rw [rs]; exact h.2.1
    df := hA.p.1.base.1
    frame := ⟨by rw [rs]; exact fun i hi => (P.inFrag h' (Nat.le_add_left _ _)
      (hin _ (ProverAsm.Runtime.inRange_add hi))).2.2, by rw [rs]; exact hrn'⟩
    got := fun l hl i hi hx => h'.frame.gotApart l hl i hi (hin _ (by rwa [rs] at hx))
    rbx := rbx
    r14 := congrArg BitVec.toNat r14
    map := fun i hi => (hsl _ (ProverAsm.Runtime.inRange_add hi)).2.2
    noWrap := hnw
    stack := fun q hq hx => ?_
    off := fun q hq => ?_
    slot := by rw [rs]; exact hslot
    inTask := htask
    free := fun ho => (P.own _ ho).elim i2 fun hu => unm_none hu i1
    topo := P.rt.2.2.1.topo
    threads := threads_lt h
    sliceOff := ⟨hgs, fun q hq hx => ?_⟩ }, P⟩
  · have hx' : scratchRet m0 (S + 8) q := by unfold scratchRet at hx ⊢; rwa [rs] at hx
    refine (hsl q hq).2.1.elim (h'.rtPre.2.2.2.1 q hx') fun hu => unm_none hu ?_
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hx'
    exact h'.rtPre.1.2.2 i hi
  · rw [rs] at hq
    refine ⟨hq.elim (fun hq => (P.inFrag h' (Nat.le_add_left _ _) (hin q hq)).1) fun hq => (hsl q hq).1,
      fun o ho hx => ?_⟩
    obtain ⟨o1, o2, o3⟩ := hO o ho q hx
    exact hq.elim (fun hq => o3 (hin q hq)) fun hq => (hsl q hq).2.1.elim o2 fun hu => unm_none hu o1
  · rw [rs] at hx
    have hf := hin q hx
    exact (hsl q hq).2.1.elim (h'.frame.byte hf).1 fun hu =>
      unm_none hu (h'.frame.isSome h'.rtPre.1 (Nat.le_add_left _ _) hf)

/-- **1038 to 1050 on the build's run.** -/
theorem tail_ready (hp : NativeRustcX64.Placed pe k) (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0)
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt (S + 8) σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun s => rspOf s.data = rspOf m0 ∧ ∃ σ, PadReady k rt S T tb (g 182) (g 183).toNat σ s ∧
      Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ s.data) st := by
  obtain ⟨rs, -⟩ := cut_regs hA
  obtain ⟨σ, hC, P⟩ := tail_cut h hO hA
  refine (hC.ready hp).mono fun s ⟨hR, r, kp, so⟩ => ⟨r.trans rs, σ, hR,
    P.write (buildPre_iff.1 h) kp so fun q hq => ?_⟩
  rw [rs] at hq
  obtain ⟨h1, h2, h3⟩ := P.inFrag (buildPre_iff.1 h) (Nat.le_add_left _ _) (frame_in h q hq)
  exact ⟨h1, h2, h3, .inl (frame_in h q hq)⟩

/-- **The pad tail's end** from `PadReady`, by `pad_warm`. -/
theorem PadReady.done {I : ProverAsm.Contract.Prove.EntryImage.Image} {base : BitVec 64} {n : Nat} (h : PadReady k rt S T tb base n σ st)
    (hp : NativeRustcX64.Placed pe k) (hl : ImageLink I tb) (hI : setupImage.Sub I) :
    Eventually (step1 Host.exe) (PadDone k rt S tb base n σ st.data σ T) st :=
  pad_warm hp h.pc h.pad h.len hl hI h.off h.free h.slot h.inTask h.topo h.threads

/-! ## From a run to 1038 -/

variable {Stp : MachineState → Prop}

/-- **A build's run to 1038 goes on to 1050**: `PadAt`, `PadOff`, the word at `128(%rsp)` and `TOPOLOGY` detected. -/
theorem cut_ready (hp : NativeRustcX64.Placed pe k) (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0)
    (hcut : Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt (S + 8) σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st) :
    Eventually (step1 Host.exe) (fun s => (rspOf s.data = rspOf m0 ∧ ∃ base n σ, PadReady k rt S T tb base n σ s ∧
      Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ s.data) ∨ Stp s) st :=
  hcut.bind fun _ hs =>
    hs.elim (fun ⟨g, hA⟩ => (tail_ready hp h hO hA).mono fun _ ⟨r, σ, hR, hP⟩ => .inl ⟨r, g 182, (g 183).toNat, σ, hR, hP⟩) fun hs => .done _ (.inr hs)

/-- **A run to 1050 goes on to the pad tail's end** (the inline loop at 1178, the publication at 1066, or 1552 with no word). -/
theorem ready_end (hp : NativeRustcX64.Placed pe k) (hl : ImageLink proveImage tb)
    (hcut : Eventually (step1 Host.exe) (fun s => (rspOf s.data = rspOf m0 ∧ ∃ base n σ, PadReady k rt S T tb base n σ s ∧
      Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ s.data) ∨ Stp s) st) :
    Eventually (step1 Host.exe) (fun s => (∃ base n σ m1, rspOf m1 = rspOf m0 ∧
        Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base n σ m1 σ T s) ∨ Stp s) st :=
  hcut.bind fun s hs =>
    hs.elim (fun ⟨r, base, n, σ, hR, hP⟩ => (hR.done hp hl setup_sub_prove).mono fun _ hD => .inl ⟨base, n, σ, s.data, r, hP, hD⟩)
      fun hs => .done _ (.inr hs)

/-- **On the inline route the first chunk of `q`'s rest is zero** when `memset` returns to 1226; or the publication's start (1066); or 1552 with no word. -/
theorem end_first (hp : NativeRustcX64.Placed pe k) (hset : MemsetSpec S)
    (hend : Eventually (step1 Host.exe) (fun s => (∃ base n σ m1, rspOf m1 = rspOf m0 ∧
        Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base n σ m1 σ T s) ∨ Stp s) st) :
    Eventually (step1 Host.exe) (fun s => (∃ base n, 0 < n ∧ (n ≤ 65536 ∨ T = 1) ∧ s.pc = Host.addrOf (k + 1226) ∧ rspOf s.data = rspOf m0 ∧
          s.data.df = false ∧ BytesAt s.data.dmem base (List.replicate (8 * min 65536 n) 0)) ∨
        (∃ base n σ m1, s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ rspOf m1 = rspOf m0 ∧
          Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base n σ m1 σ T s) ∨
        (∃ base σ m1, s.pc = Host.addrOf (k + 1552) ∧ rspOf m1 = rspOf m0 ∧
          Past rt (S + 8) σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ m1 ∧ PadDone k rt S tb base 0 σ m1 σ T s) ∨ Stp s) st :=
  hend.bind fun s hs => by
    rcases hs with ⟨base, n, σ, m1, r, hP, hD⟩ | hs
    · rcases hD.pc with ⟨pc, h0, hn, hbx⟩ | ⟨pc, hn, hT, -⟩ | ⟨pc, rfl⟩
      · refine (pad_first hp pc hD.pad h0 hbx hset).bind fun c ⟨_, _, _, _, hc⟩ => hc.mono fun e ⟨e1, e2, e3, e4⟩ => ?_
        exact .inl ⟨base, n, h0, hn, e1, e2.trans (hD.rsp.trans r), e3, e4⟩
      · exact .done _ (.inr (.inl ⟨base, n, σ, m1, pc, hn, hT, r, hP, hD⟩))
      · exact .done _ (.inr (.inr (.inl ⟨base, σ, m1, pc, r, hP, hD⟩)))
    · exact .done _ (.inr (.inr (.inr hs)))

end

/-! ## The image at the build's start -/

section
variable [Host] {rt : Runtime} {H : HoldSet} {S T n off cap : Nat} {σ σ1 : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m₀ mx d m1 : MachineData}

omit [Host] in
theorem pad_setupObj : ∀ o ∈ padObjs, o ∈ setupObjs := by decide +kernel

/-- **`ObjsOff` at 118**: the image at `prove_execution`'s entry (`WarmBase`) is off its stack; the code to 118 (`At118`) writes only that stack and
what the runtime owns or maps. -/
theorem objsOff_at118 (W : WarmBase σ mx tb off (S + hF.P + 8) 0 (fun _ => False) 0 0 T pool wp cell sc) (hst : StackOk mx (S + hF.P + 8))
    (h1 : At118 rt H m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1) : ObjsOff σ1 tb m1 := fun o ho q hq => by
  have hr : o.at tb ∈ imageRegions proveImageAll tb := Obj.region (setupObj_in (setup_sub_prove.trans prove_sub_all)
    (pad_setupObj o ho))
  have hx : (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mx (S + hF.P + 8) q := by
    have key := (List.mem_append.1 hr).elim (W.image.held.held _) (W.image.held.cells _)
    have hb := key.2 q hq
    exact ⟨BarFix.mapped key.1 hq, hb.1, fun hs => hb.2.2 (.inr (.inr (.inr hs)))⟩
  have hP : hF.P = 2936 := rfl
  have h0 := hst.1
  have hd : d.dmem.get? q = mx.dmem.get? q := h1.head.same q fun hs => hx.2.2 (by
    unfold scratchRet InRange at *
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hs h0 ⊢
    omega)
  obtain ⟨-, hrt, hng, -⟩ := h1.layout
  have ds : (d.dmem.get? q).isSome := by rw [hd]; exact hx.1
  refine ⟨hrt.2.2.2.1 q hx.2.1 ds, fun ho => (hng q ho).elim hx.2.1 fun hn => ?_, fun hf => hx.2.2 ?_⟩
  · rw [Option.isNone_iff_eq_none.1 hn] at ds
    cases ds
  · unfold Fragment.InFrag Fragment.fragBase at hf
    rw [hrt.1, h1.head.rsp] at hf
    unfold scratchRet InRange at *
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hf h0 ⊢
    omega

end

end

#guard_axioms TailCut.ready
#guard_axioms cut_ready
#guard_axioms ready_end
#guard_axioms end_first
#guard_axioms objsOff_at118

end ProverX64V3Clmul.Shim.ProveExec.Sites
