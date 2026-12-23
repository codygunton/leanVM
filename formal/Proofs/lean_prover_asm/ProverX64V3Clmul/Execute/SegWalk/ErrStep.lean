module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s hints: `ExecError::new` after the machine stepped

`FrameAddress.Err` and `Arith.Cells.Err` call `ExecError::new` with the machine as at the
handler's entry. A hint that reads or grows the machine first (`get` through `over`, `g_grow`
giving up) faults with the machine stepped; this module is that case, over a hint handler's
context `c` (`HCore`), for any cut:

- `ErrBodyS`: an error exit's body (`ErrOut.err`), the machine at `s'`;
- `errBody_call`: a step from the entry to `s1` at the call, then `ExecError::new`'s
  postcondition, is the body with the machine at `s1`;
- `err_callAt`: the call from any cut (region 0 the frame) where the machine has stepped, the
  error at `eo(%rsp)` and the fault at `fo(%rsp)`, to the cut after it with `PErrAt` (the body,
  the error and its fault's tag stored); `err_call` its instance at `192` and `528`;
- `err_outAt`: from there a leaf that writes nothing to an error exit, `ErrOut`; `err_out` at
  `192`; `exit_endG` the handler's end at any exit cut;
- `W_ro`: what the handler writes (`c.W`) is no read-only data.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (frame_byte frame_sub out_window scratch_W Out NoH frameBytes)

@[expose] public section

/-- **An error exit's body** at `m`, the machine at `s'` (`ErrOut.err`): the runtime from `c.σ`
to `σ'`, memory changed only where a call on the segment, `TABLE` or the handler writes; the
machine held in the tables `h'`; the segment's blocks swapped for `h'`'s, `TABLE`'s and the
error's `eb`, each new one handed out, none of `eb` the machine's or `TABLE`'s new blocks; the new
tables' static empty groups old ones; the error `Res eb m`. -/
def ErrBodyS [Kraken.Labels] (c : HCtx) (s' : SegMem GPow) (Res : List Region → MachineData → Prop)
    (m : MachineData) : Prop :=
  ∃ σ' h' tb' eb,
    ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ'
      (fun p ↦ SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p)
      (InRegions c.h.blocks) c.m0 m ∧
    SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' ∧ s'.mem.g = c.s.mem.g ∧
    TableStep c.tb tb' ∧ LiveSwap c.σ σ' c.h.blocks (h'.blocks ++ tableNew c.tb tb' ++ eb) ∧
    (∀ b ∈ h'.blocks ++ eb,
      b ∈ c.h.blocks ∨ Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2) ∧
    (∀ b ∈ tableNew c.tb tb', Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2) ∧
    (∀ e ∈ emptyCtrls h', e ∈ emptyCtrls c.h) ∧
    (∀ b ∈ eb, b ∉ h'.blocks ++ tableNew c.tb tb') ∧ Res eb m

end

public section

variable [Host] {c : HCtx}

/-- **The error exit** from the handler's end and the body. -/
theorem ErrOut.of_body {fw : BitVec 64 → Prop} {kept : List Reg64} {s' : SegMem GPow}
    {Res : List Region → MachineData → Prop} {m : MachineData} (hE : HandlerEnd c fw kept m)
    (hb : ErrBodyS c s' Res m) : ErrOut c fw kept s' Res m :=
  { hE with err := hb }

/-- The body with another error's form. -/
theorem ErrBodyS.res {s' : SegMem GPow} {Res Res' : List Region → MachineData → Prop}
    {m : MachineData} (hb : ErrBodyS c s' Res m) (h : ∀ eb, Res eb m → Res' eb m) :
    ErrBodyS c s' Res' m := by
  obtain ⟨σ', h', tb', eb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hb
  exact ⟨σ', h', tb', eb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h eb h10⟩

/-- **The handler's writes are no read-only data**: its callees' stack or the frame. -/
theorem W_ro (H : HFrame c) {p : BitVec 64} (hW : c.W p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have O := H.on
  rcases hW with hs | hf
  · obtain ⟨x, hx, -, hca, -⟩ := O.ro hro
    exact not_inRange_of_apart' hca.1 (stack_noWrap O.rt.1) hca.2.1 hx hs
  · have F := H.frame
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (O.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · exact not_inRange_of_apart' O.consts.2.2.1 hnwF F.frob hin hf
    · exact not_inRange_of_apart' O.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (O.pool_solid (List.mem_append_right _ hx)).1
        hnwF (F.segConsts x hx) hin hf

/-- The error's 104 bytes at `eo(%rsp)`, inside the frame (`hE`), are frame bytes. -/
theorem err_frame (H : HFrame c) {eo : Nat} (hE : eo + 8 + errBytes ≤ frameRegBytes)
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 eo) errBytes p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have h := (frame_sub H (j := eo + 8) (n := errBytes) (by omega) hE (by decide)).2.2 p
  rw [Nat.add_sub_cancel] at h
  exact h hp

/-- **`ExecError::new` after a step**: the step from the handler's entry to `s1` at the call
`d1` (RSP `R - 8`, the machine on its segment `hO1` with the frame `hF1`), then the call's
postcondition (the result at `eo(%rsp)`, inside the frame), is an error exit's body with the
machine at `s1`, the error's blocks `eb`. -/
theorem errBody_call (H : HFrame c) {eo : Nat} (hE : eo + 8 + errBytes ≤ frameRegBytes)
    {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {W1 : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hs1 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W1 σ1 h1 s1 tb1
      c.m0 d1) (hW1 : ∀ p, W1 p → c.W p)
    (hO1 : SegOn c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 d1)
    (hF1 : FrameOk σ1 d1.dmem c.R c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1)
    (hr1 : rspOf d1 = c.R - 8#64) {σ' : RtState} {eb : List Region}
    (hrt : RtPost c.rt c.S σ1 σ' (InRange (c.R + BitVec.ofNat 64 eo) errBytes) d1 d2)
    (hno' : NotOwned σ' [(c.R + BitVec.ofNat 64 eo, errBytes)]) (hls : LiveSwap σ1 σ' [] eb)
    (hha : HandedAll c.S σ1 σ' d1 d2 eb) (hpos : ∀ b ∈ eb, 0 < b.2) :
    ErrBodyS c s1 (fun eb' _ ↦ eb' = eb) d2 := by
  have hk01 : Kept c.m0.dmem d1.dmem := hs1.frame.1
  have hk12 : Kept d1.dmem d2.dmem := hrt.1.2
  have hunm : ∀ {p}, (d1.dmem.get? p).isNone → (c.m0.dmem.get? p).isNone :=
    fun h ↦ isNone_of_kept hk01 h
  have hnoE : ∀ p, InRange (c.R + BitVec.ofNat 64 eo) errBytes p → ¬ σ'.own p :=
    fun p hp ↦ hno' p ⟨_, List.mem_singleton_self _, hp⟩
  -- The machine's footprint is off the error.
  have hG : ∀ p, Foot c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 p →
      ¬ InRange (c.R + BitVec.ofNat 64 eo) errBytes p :=
    fun p hp hin ↦ foot_not_frame hO1.held hF1 hp (err_frame H hE hin)
  -- A block live under `σ'` is not the runtime's.
  have hlive : ∀ b ∈ σ1.live, b ∈ σ'.live := fun b hb ↦ (hls b).2 (.inl ⟨hb, fun h ↦ by cases h⟩)
  refine ⟨σ', h1, tb1, eb, ⟨fun p hp ↦ hk12 p (hk01 p hp), hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
    fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, hs1.g, hs1.table, fun b ↦ ?_, fun b hb ↦ ?_,
    fun b hb ↦ ?_, hs1.empty,
    fresh_not_mem hO1.rt.2.2.1 (fun z hz ↦ (hs1.live z).2 (.inr hz)) hpos
      fun b hb p hp ↦ (hha b hb).fresh hp, rfl⟩
  · -- memory: the step's writes, then the call's
    have hp' : ¬ (c.σ.own p ∨ (SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb1 p ∨ c.W p) ∨
        InRegions c.h.blocks p ∨ (c.m0.dmem.get? p).isNone) := hp
    refine (hrt.2.2.2.1 p fun h ↦ ?_).trans (hs1.frame.2.2.2.1 p fun h ↦ ?_)
    · rcases h with h | h | h | h
      · rcases hs1.own h with h | h | h
        · exact hp' (.inl h)
        · exact hp' (.inr (.inr (.inr h)))
        · exact hp' (.inr (.inr (.inl h)))
      · exact hp' (.inr (.inl (.inr (.inr (scratch_W H hr1 h)))))
      · exact hp' (.inr (.inl (.inr (.inr (.inr (err_frame H hE h))))))
      · exact hp' (.inr (.inr (.inr (hunm h))))
    · rcases h with h | (h | h | h) | h | h
      · exact hp' (.inl h)
      · exact hp' (.inr (.inl (.inl h)))
      · exact hp' (.inr (.inl (.inr (.inl h))))
      · exact hp' (.inr (.inl (.inr (.inr (hW1 p h)))))
      · exact hp' (.inr (.inr (.inl h)))
      · exact hp' (.inr (.inr (.inr h)))
  · -- the runtime's memory after the call
    rcases hrt.2.2.2.2.1 p ho with h | h | h
    · exact hs1.own h
    · exact .inr (.inl (hunm h))
    · exact absurd ho (hnoE p h)
  · -- the machine, held under the runtime after the call
    refine (hO1.held.agree hk12 fun p hp ↦ hO1.foot_same hrt hp (hG p hp)).of_rt hlive
      fun p hp ho ↦ ?_
    rcases hrt.2.2.2.2.1 p ho with h | h | h
    · exact h
    · exact absurd h (not_isNone_of_isSome (hO1.foot hp).2.2)
    · exact absurd h (hG p hp)
  · -- the live blocks
    rw [hls b, hs1.live b]
    simp only [List.mem_append, List.not_mem_nil, not_false_eq_true, and_true]
    tauto
  · -- the new blocks: the step's, kept handed; the error's, handed by the call
    have hlater : ∀ {b : Region}, b ∈ σ1.live →
        Handed (c.S + 8) c.σ σ1 (InRegions c.h.blocks) c.m0 d1 b.1 b.2 →
        Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 d2 b.1 b.2 := fun hb hd ↦
      handed_later hd hk12 fun p hp ↦ not_own_of_live hrt.2.2.1 (hlive _ hb) hp
    rcases List.mem_append.1 hb with hb | hb
    · rcases hs1.handed b hb with h | hd
      · exact .inl h
      · exact .inr (hlater (hs1.held.live b hb).1 hd)
    · exact .inr (handed_earlier ((hha b hb).mono_gift fun _ h ↦ h.elim) hs1
        fun p h1 h2 ↦ out_window H hr1 h1 h2)
  · -- `TABLE`'s new blocks: the step's, kept handed
    exact handed_later (hs1.tableHanded b hb) hrt.1.2 fun p hp ↦
      not_own_of_live hrt.2.2.1 (hlive _ ((hs1.live b).2 (.inr (List.mem_append_right _ hb)))) hp


end

/-! ## The call from a cut -/

@[expose] public section

/-- The error's result words after `ExecError::new` with the error at `eo(%rsp)` (region 0 from
`R - 8`): ghost `gc` its capacity, `gp` the next word. -/
def errResAt (eo gc gp : Nat) : List (Nat × Nat × Nat) := [(0, eo + 8, gc), (0, eo + 16, gp)]

/-- `errResAt` at `192(%rsp)`, ghosts 40 and 42. -/
def errRes : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]

/-- The error's 104 bytes at `eo(%rsp)`, the call's own range in the frame (region 0, from
`R - 8`). -/
def errClimAt (eo : Nat) : List (Nat × Nat × Nat) := [(0, eo + 8, eo + 112)]

/-- `errClimAt` at `192(%rsp)`. -/
def errClim : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- The facts after `ExecError::new` with the machine at `s1`, the error at `eo(%rsp)`: the cut's
own `Q`, the direction flag, the error's capacity (ghost `gc`) below `2 ^ 63`, the exit's body
with the error and its fault's tag stored. -/
def PErrAt [Kraken.Labels] (c : HCtx) (eo gc : Nat) (s1 : SegMem GPow) (tag : Nat)
    (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Q g ∧ d.df = false ∧ (g gc).toNat < 2 ^ 63 ∧ ErrBodyS c s1 (ErrStoredAt c eo tag) d

/-- `PErrAt` at `192(%rsp)`, the capacity ghost 40. -/
def PErr [Kraken.Labels] (c : HCtx) (s1 : SegMem GPow) (tag : Nat) (Q : (Nat → BitVec 64) → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PErrAt c 192 40 s1 tag Q g d

end

/-- A value's low four bytes depend only on its low 32 bits. -/
theorem byteOf_low {x y : BitVec 64} (h : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) {i : Nat}
    (hi : i < 4) : Sym.byteOf x i = Sym.byteOf y i := by
  apply UInt8.toNat_inj.mp
  simp only [Sym.byteOf, UInt8.toNat_ofNat']
  interval_cases i <;> omega

theorem addr_add' (a : BitVec 64) (x z : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The error's capacity after the call, ghost `gc`: the word at region 0's `eo + 8`. -/
theorem gC_errResAt [Kraken.Labels] (eo gc gp : Nat) (env : Env) (d : MachineData) :
    gC [] [] (errResAt eo gc gp) env d gc =
      word d.dmem (env.base 0 + BitVec.ofNat 64 (eo + 8)) := by
  simp only [gC, errResAt, List.find?_nil, List.find?_cons, beq_self_eq_true]

public section

variable [Host] {k : Nat} {c : HCtx}

/-- **The call of `ExecError::new` from a cut, the machine stepped**: from a cut `A` (region 0
the frame, its regions data memory at the entry, none born) where the machine has stepped to `s1`
(`hs`, RSP `R`), the call leaf `S` (RSP `R - 8`; RDI the error at `eo(%rsp)`, RCX the fault at
`fo(%rsp)` whose tag `tag` the leaf stores, RSI the program; its writes in the frame; the error
and the fault in the frame above the return slot (`hEo`, `hFo`), apart (`hEF`)): at the cut after
it `B` (no new region) with `PErrAt` (the error's words ghosts `gc`, `gp`), or a stop entry in the
call. -/
theorem err_callAt (hE : ExecErrorNewSpec c.rt c.S) (H : PieceCore c) {eo fo gc gp : Nat}
    (hEo : 8 ≤ eo ∧ eo + 8 + errBytes ≤ frameRegBytes)
    (hFo : 8 ≤ fo ∧ fo + 8 + faultBytes ≤ frameRegBytes)
    (hEF : eo + errBytes ≤ fo ∨ fo + faultBytes ≤ eo) {σ1 : RtState} {h1 : SegHdrs}
    {s1 : SegMem GPow} {tb1 : Option GPowHdr} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A P g st) (hAborn : A.born = [])
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.R - 8#64, frameBytes + 8))
    (hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 st.data) (hown1 : s1.seg.own = c.s.seg.own) (hrsp0 : rspOf st.data = c.R)
    (hdf : st.data.df = false)
    {ret tag p : Nat} {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret)) (hBi : B.i = ret)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] (errResAt eo gc gp) A B p S lim (errClimAt eo) [] = true)
    (hlim : writesWithin S lim = true)
    (hlF : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a)
    (hcov : (A.dirty ++ lim ++ errClimAt eo).all
      (covered [] (exOf [] (errResAt eo gc gp)) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hrdi : S.reg .rdi = some (.ptr 0 ((eo + 8 : Nat) : Int)))
    (hrcx : S.reg .rcx = some (.ptr 0 ((fo + 8 : Nat) : Int)))
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c.prog)
    {tv : Sym} (htag : ∀ i < 4, findWrite 0 (fo + 8 + i) S.mem = some (tv, i))
    (htv : (tv.eval (A.envAt k g st.data)).toNat % 2 ^ 32 = tag) (htagLt : tag < 2 ^ 32)
    (htag5 : tag ≠ 5)
    (hBp : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBbd : ∀ d : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC [] [] (errResAt eo gc gp) (A.envAt k g st.data) d) d)).toNat < q.2)
    (hQ : ∀ d : MachineData, Q (gC [] [] (errResAt eo gc gp) (A.envAt k g st.data) d)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH B (PErrAt c eo gc s1 tag Q)
        (gC [] [] (errResAt eo gc gp) (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hEo' : eo + 8 + errBytes ≤ frameBytes + 8 := hEo.2
  have hFo' : fo + 8 + faultBytes ≤ frameBytes + 8 := hFo.2
  have HF := H.toHFrame
  have hwf := hA.wf
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hb0 : (A.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  -- The walk to the call wrote only in the frame.
  have hw1 : SameOutside st.data.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun hq ↦ hp (hlF p hq)
  -- The machine at the cut, on its segment; the call's precondition.
  have O := H.on.of_step hs (by rw [hrsp0, H.rsp]) hdf fun p hp ↦ W_ro HF hp
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hPc : SegCallPre c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 st1.data :=
    SegOn.call O F hrsp0 H.align hr1 hdf1 hk1 hw1
  -- Region 0's offset `j + 8` is `j(%rsp)`.
  have sub8 : ∀ j, c.R - 8#64 + BitVec.ofNat 64 (j + 8) = c.R + BitVec.ofNat 64 j := fun j ↦ by
    rw [FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  have hrdi1 : reg st1.data .rdi = c.R + BitVec.ofNat 64 eo := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((eo + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8]
  have hrcx1 : reg st1.data .rcx = c.R + BitVec.ofNat 64 fo := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((fo + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8]
  -- The error's and the fault's bytes: in the frame.
  have nE : errBytes = 104 := rfl
  have nF : faultBytes = 72 := rfl
  have hfE := frame_sub HF (j := eo + 8) (n := errBytes) (by omega) hEo.2 (by decide)
  have hfF := frame_sub HF (j := fo + 8) (n := faultBytes) (by omega) hFo.2 (by decide)
  rw [Nat.add_sub_cancel] at hfE hfF
  have nwE : NoWrap (c.R + BitVec.ofNat 64 eo) errBytes := hfE.1
  have eE : (c.R + BitVec.ofNat 64 eo).toNat = c.R.toNat - 8 + (eo + 8) := hfE.2.1
  have inE : ∀ p, InRange (c.R + BitVec.ofNat 64 eo) errBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfE.2.2
  have eF : (c.R + BitVec.ofNat 64 fo).toNat = c.R.toNat - 8 + (fo + 8) := hfF.2.1
  have inF : ∀ p, InRange (c.R + BitVec.ofNat 64 fo) faultBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfF.2.2
  -- A frame byte is not the runtime's at the cut.
  have hnoF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ σ1.own p := fun p hp ho ↦ by
    obtain ⟨hmp, hno, hnb⟩ := frame_byte HF hp
    rcases hs.own ho with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hmp h
    · exact hnb h
  have hmapE : ∀ {a : BitVec 64} {n : Nat}, (∀ p, InRange a n p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p) → Mapped st1.data.dmem a n :=
    fun hin i hi ↦ hk01 _ (frame_byte HF (hin _ (inRange_off0 hi))).1
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have hsites := H.sitesOff_step hs hr1 fun p hp ↦ hw1 p hp
  have key : ErrNewPre c.rt c.S σ1 st1.data := by
    unfold ErrNewPre
    rw [hrdi1, hrcx1, hrsi]
    refine ⟨hPc.rt, hPc.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
      fun l hl i hi hin ↦ H.frame.got l hl i hi (inE _ hin), ?_⟩, hmapE inF,
      ⟨hfF.1, ?_, fun i hi ho ↦ hnoF _ (inF _ (inRange_off0 hi)) ho⟩, ?_,
      hsites.1, hsites.2, H.errConstsAt_step hs hr1 fun p hp ↦ hw1 p hp⟩
    · rw [List.mem_singleton.1 hr] at hin
      exact hnoF p (inE p hin) ho
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eE]
      omega
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eF]
      omega
    · unfold Apart
      rw [eE, eF]
      omega
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := B) (σ := []) (res := [])
    (resM := errResAt eo gc gp) (p := p) (cp := []) (H' := NoH) (P' := PErrAt c eo gc s1 tag Q)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) c) hm hpc (hE σ1) key hBi hok ?_)
    fun st2 h2 ↦ .done _ h2
  intro st2 hq
  obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha⟩ := hq
  rw [hrdi1] at hrt hno' hnew
  -- What the call changes: the error, the callees' outer memory, unmapped bytes.
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) (errClimAt eo) a ∨ Out c a ∨ Unm c.m0 a := by
    intro a hne
    have hc : σ1.own a ∨ scratch st1.data c.S a ∨ InRange (c.R + BitVec.ofNat 64 eo) errBytes a ∨
        (st1.data.dmem.get? a).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 a hn)
    rcases hc with h | h | h | h
    · rcases hs.own h with h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr h)
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff nwE, eE] at h
      refine .inl (FrameAddress.inLim_of h0 ?_ ?_) <;>
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] <;> omega
    · exact .inr (.inr (isNone_of_kept hk01 h))
  -- The error's capacity, ghost `gc`.
  obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
  have hcap :
      (gC [] [] (errResAt eo gc gp) (A.envAt k g st.data) st2.data gc).toNat < 2 ^ 63 := by
    rw [gC_errResAt, hb0, sub8, FrameAddress.word_of_wordAt hcapW,
      FrameAddress.toNat_ofNat_lt (by omega)]
    exact hlt
  -- The fault's tag, stored by the walk, copied into the error.
  have htag1 : ∀ i < 4, st1.data.dmem.get? (c.R + BitVec.ofNat 64 fo + BitVec.ofNat 64 i) =
      some (Sym.byteOf (BitVec.ofNat 64 tag) i) := by
    have hbw := hm.bytesAt_write (r := 0) (o := fo + 8) (n := 4) (v := tv)
      (b := c.R - 8#64) (sz := frameBytes + 8) h0 (by omega) htag
    intro i hi
    rw [← sub8 fo, hbw i (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg some (byteOf_low (by
      rw [htv, FrameAddress.toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt htagLt]) hi)
  have hf' : ∀ i < 4, st2.data.dmem.get? (c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 (24 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 tag) i) := fun i hi ↦ by
    have := hf i (by omega)
    rw [hrcx1] at this
    rw [this]
    exact htag1 i hi
  have htagW : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
      c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 tag :=
    fun ha ↦ wordAt_of_digits (by simpa using htagLt) fun i hi ↦ by
      rw [ha i hi, hf' i hi, Sym.byteOf, FrameAddress.toNat_ofNat_lt (by omega), Nat.pow_mul]
  -- The step to the call: the walk's writes in the frame.
  have hs1 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 st1.data := by
    have hs2 : SegStep c.rt (c.S + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 c.W σ1 h1 s1 tb1
        st.data st1.data :=
      SegStep.of_writes hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2 hs.held.live hk1 hw1
        (fun p hp ↦ .inr (.inr hp)) hnoF (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
        hPc.held rfl
    refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 hown1 fun p h1 h2 ↦ ?_).mono
      fun p hp ↦ hp.elim id id
    unfold scratchRet at h1 h2
    rw [hrsp0, ← H.rsp] at h2
    exact absurd h1 h2
  have hF1 := (FrameOk.of_step H.on H.frame H.lookupsOff hs1).1
  have hbody := errBody_call HF hEo.2 hs1 (fun _ h ↦ h) hPc.toSegOn hF1 hr1 hrt hno' hls hha
    (fun b hb ↦ by rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩ <;> simp_all; omega)
  refine ⟨⟨FrameAddress.rc_frame hA hAborn hmap0 chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hrt.1.2, fun r hr ↦ hrt.1.1 r hr⟩,
    (fun _ h ↦ by cases h), fresh2_none hBp, (fun q hq ↦ by rw [hBal] at hq; cases hq),
    hBbd st2.data,
    fun a ha ↦ .inl (covered_all (gC_gok [] [] (errResAt eo gc gp) _ _) hcov
      (ha.elim id False.elim)),
    hQ st2.data, hdf2, hcap, hbody.res fun eb' heb' ↦ ?_⟩
  subst heb'
  refine ⟨⟨cap, ptr, tag, 0, 0, hcapW, hlt, hptr, htagW fun i _ ↦ addr_add' _ 24 i,
    fun h ↦ absurd h htag5, ?_⟩, htagW fun i _ ↦ ?_⟩
  · rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
  · rw [addr_add' c.R (eo + 24) i, addr_add' c.R eo (24 + i),
      show eo + 24 + i = eo + (24 + i) by omega]

/-- **The call of `ExecError::new` from a cut, the machine stepped**, the error at `192(%rsp)`
and the fault at `528(%rsp)`: `err_callAt`'s instance. -/
theorem err_call (hE : ExecErrorNewSpec c.rt c.S) (H : PieceCore c) {σ1 : RtState} {h1 : SegHdrs}
    {s1 : SegMem GPow} {tb1 : Option GPowHdr} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A P g st) (hAborn : A.born = [])
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.R - 8#64, frameBytes + 8))
    (hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 st.data) (hown1 : s1.seg.own = c.s.seg.own) (hrsp0 : rspOf st.data = c.R)
    (hdf : st.data.df = false)
    {ret tag p : Nat} {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret)) (hBi : B.i = ret)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] errRes A B p S lim errClim [] = true) (hlim : writesWithin S lim = true)
    (hlF : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a)
    (hcov : (A.dirty ++ lim ++ errClim).all (covered [] (exOf [] errRes) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrcx : S.reg .rcx = some (.ptr 0 536)) (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c.prog)
    {tv : Sym} (htag : ∀ i < 4, findWrite 0 (536 + i) S.mem = some (tv, i))
    (htv : (tv.eval (A.envAt k g st.data)).toNat % 2 ^ 32 = tag) (htagLt : tag < 2 ^ 32)
    (htag5 : tag ≠ 5)
    (hBp : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBbd : ∀ d : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC [] [] errRes (A.envAt k g st.data) d) d)).toNat < q.2)
    (hQ : ∀ d : MachineData, Q (gC [] [] errRes (A.envAt k g st.data) d)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH B (PErr c s1 tag Q)
        (gC [] [] errRes (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 :=
  err_callAt (eo := 192) (fo := 528) (gc := 40) (gp := 42) hE H (by decide) (by decide)
    (by decide) hA hAborn h0 hmap0 hs hown1 hrsp0 hdf hm hpc hBi hok hlim hlF hcov hrsp hrdi hrcx
    hrsi htag htv htagLt htag5 hBp hBal hBbd hQ


/-! ## The exit -/

/-- **The handler's end at an exit cut** `B` (region 0 the frame; RSP `R`, the registers `kept`
the entry's): a frame byte outside the handler's writes `fw` is in none of `B`'s dirty ranges
(`hd`), not the callees' outer memory and mapped, so it is the entry's. -/
theorem exit_endG (H : HFrame c) {fw : BitVec 64 → Prop} {kept : List Reg64} {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st)
    (h0 : (B.envAt k g st.data).regions[0]? = some (c.R - 8#64, frameBytes + 8))
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hsv : ∀ r ∈ kept, B.S.reg r = some (.var r.idx))
    (hdf : st.data.df = false)
    (hd : ∀ p, InLim (B.envAt k g st.data) B.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → fw p) :
    HandlerEnd c fw kept st.data where
  rsp := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  saved r hr := (hA.m.regs r _ (hsv r hr)).trans (hA.fixed.regs r)
  df := hdf
  keep p hp hfw := hA.frame p fun h ↦ by
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hp
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · exact hfw (hd p h hp)
    · exact h
    · exact FrameAddress.out_frame H _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact not_isNone_of_isSome hm h

/-- **The body where memory reads the same.** -/
theorem ErrBodyS.of_same {s' : SegMem GPow} {Res : List Region → MachineData → Prop}
    {m1 m2 : MachineData} (h : ErrBodyS c s' Res m1)
    (he : ∀ p, m2.dmem.get? p = m1.dmem.get? p)
    (hres : ∀ eb, Res eb m1 → Res eb m2) : ErrBodyS c s' Res m2 := by
  obtain ⟨σ', h', tb', eb, ⟨hk, hinv, hla, hso, hown, hgs⟩, hH, hg, hts, hls, hfr, htf, hem, hnot,
    hr⟩ := h
  have hk12 : Kept m1.dmem m2.dmem := fun p hp ↦ by rw [he]; exact hp
  exact ⟨σ', h', tb', eb, ⟨fun p hp ↦ hk12 p (hk p hp), c.rt.inv_frame σ' _ _ hinv fun p _ ↦ he p,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk12, fun p hp ↦ (he p).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := fun _ ↦ False) hgs (fun p _ ↦ he p)
      fun _ _ _ _ h ↦ h⟩,
    hH.agree hk12 fun p _ ↦ he p, hg, hts, hls,
    fun b hb ↦ (hfr b hb).imp_right fun hd ↦ ⟨fun i hi ↦ by rw [he]; exact hd.1 i hi, hd.2⟩,
    fun b hb ↦ ⟨fun i hi ↦ by rw [he]; exact (htf b hb).1 i hi, (htf b hb).2⟩, hem, hnot,
    hres eb hr⟩

omit [Host] in
/-- `ErrStoredAt` where memory reads the same. -/
theorem ErrStoredAt.of_same {o tag : Nat} {eb : List Region} {m1 m2 : MachineData}
    (h : ErrStoredAt c o tag eb m1) (he : ∀ p, m2.dmem.get? p = m1.dmem.get? p) :
    ErrStoredAt c o tag eb m2 := by
  obtain ⟨⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6, h7⟩, hw⟩ := h
  have hag : ∀ {a : BitVec 64} {n : Nat}, ∀ i < n,
      m2.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun _ _ ↦ he _
  exact ⟨⟨cap, ptr, tg, cap', ptr', h1.of_agree hag, h2, h3.of_agree hag, h4.of_agree hag,
    fun h ↦ (h5 h).imp (·.of_agree hag) (·.of_agree hag), h6, h7⟩, hw.of_agree hag⟩

/-- **From the cut after `ExecError::new` to an error exit `E`**, the error at `eo(%rsp)`: a
leaf at `E` that writes nothing; there the handler ends with `ErrOut`, the machine at `s1`, the
error stored. -/
theorem err_outAt (H : HFrame c) {eo gc : Nat} {s1 : SegMem GPow} {tag : Nat}
    {Q : (Nat → BitVec 64) → Prop}
    {fw : BitVec 64 → Prop} {kept : List Reg64} {A E : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 8 (Out c) NoH A (PErrAt c eo gc s1 tag Q) g st)
    {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + E.i)) {p : Nat}
    (hok : edgeOk2 [] A E p S [] = true) (hcov : A.dirty.all (covered [] [] A E) = true)
    (hEp : E.rs.length ≤ p) (hEal : E.aliases = [])
    (hEbd : ∀ q ∈ E.bounds,
      (q.1.eval (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q (gOf [] (A.envAt k g st.data)))
    (h0 : (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data).regions[0]? =
      some (c.R - 8#64, frameBytes + 8))
    (hrsp : E.S.reg .rsp = some (.ptr 0 8)) (hsv : ∀ r ∈ kept, E.S.reg r = some (.var r.idx))
    (hd : ∀ p, InLim (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data) E.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → fw p) :
    At2 k c.m0 8 (Out c) NoH E (fun g _ ↦ Q g) (gOf [] (A.envAt k g st.data)) st' ∧
      ErrOut c fw kept s1 (ErrStoredAt c eo tag) st'.data := by
  obtain ⟨-, hdf, -, hbody⟩ := hA.p
  have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have hB : At2 k c.m0 8 (Out c) NoH E (fun g _ ↦ Q g) (gOf [] (A.envAt k g st.data)) st' :=
    hA.next (B := E) (σ := []) (p := p) (lim := []) hm hpc hok (fresh2_none hEp)
      (fun q hq ↦ by rw [hEal] at hq; cases hq) hEbd
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim))) hQ
  exact ⟨hB, ErrOut.of_body (exit_endG H hB h0 hrsp hsv (hm.df.trans hdf) hd)
    (hbody.of_same hsame fun _ h ↦ h.of_same hsame)⟩

/-- **From the cut after `ExecError::new` to an error exit `E`**, the error at `192(%rsp)`:
`err_outAt`'s instance. -/
theorem err_out (H : HFrame c) {s1 : SegMem GPow} {tag : Nat} {Q : (Nat → BitVec 64) → Prop}
    {fw : BitVec 64 → Prop} {kept : List Reg64} {A E : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 8 (Out c) NoH A (PErr c s1 tag Q) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + E.i)) {p : Nat}
    (hok : edgeOk2 [] A E p S [] = true) (hcov : A.dirty.all (covered [] [] A E) = true)
    (hEp : E.rs.length ≤ p) (hEal : E.aliases = [])
    (hEbd : ∀ q ∈ E.bounds,
      (q.1.eval (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q (gOf [] (A.envAt k g st.data)))
    (h0 : (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data).regions[0]? =
      some (c.R - 8#64, frameBytes + 8))
    (hrsp : E.S.reg .rsp = some (.ptr 0 8)) (hsv : ∀ r ∈ kept, E.S.reg r = some (.var r.idx))
    (hd : ∀ p, InLim (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data) E.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → fw p) :
    At2 k c.m0 8 (Out c) NoH E (fun g _ ↦ Q g) (gOf [] (A.envAt k g st.data)) st' ∧
      ErrOut c fw kept s1 (ErrStored c tag) st'.data :=
  err_outAt H hA hm hpc hok hcov hEp hEal hEbd hQ h0 hrsp hsv hd

end

#guard_axioms err_call
#guard_axioms err_out
#guard_axioms err_callAt
#guard_axioms err_outAt

end ProverX64V3Clmul.Execute.SegWalk
