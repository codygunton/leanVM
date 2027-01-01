module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Run

/-!
# `walk::<Segment>`'s witness hints (x86-64): before the pop's call and after it

`pop_cuts`: from the pop's `chk`, every run comes to the call (`AtCall`), from there to the next instruction (`AfterPop`) or to a stop,
and from there to the hint's end (`PopEnd`), which is `pop_run`'s. So at both instructions the segment is the one before the pop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH)
open Witness (putRunSeg)

@[expose] public section

/-- **The segment is `s0`**, the machine's. -/
def SegIs [Kraken.Labels] (c : HCtx) (s0 : SegMem GPow) (d : MachineData) : Prop :=
  ∃ σ hdr tb, SegHeld σ d.dmem c.sa hdr s0 c.pg c.pgt c.ga c.n c.gh tb

/-- **At the pop's call** `iC`: RDI the result at `ro(%rsp)`, RSI the stream, RDX `len`; the segment `s0`. -/
structure AtCall [Host] (k iC ro : Nat) (c : HCtx) (sp : BitVec 64) (len : Nat) (s0 : SegMem GPow) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + iC)
  rsp : rspOf st.data = c.R
  rdi : reg st.data .rdi = c.R + BitVec.ofNat 64 ro
  rsi : reg st.data .rsi = blk sp c.sid
  rdx : (reg st.data .rdx).toNat = len
  seg : SegIs c s0 st.data

/-- **After the pop** at `iR`: the segment still `s0`; the pop failed, its fault's tag at `ro(%rsp)` and the cursor as before, or it gave
`vs`, which `ro(%rsp)` names, and the cursor is the new one. -/
structure AfterPop [Host] (k iR ro : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (len : Nat) (s0 : SegMem GPow) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + iR)
  rsp : rspOf st.data = c.R
  seg : SegIs c s0 st.data
  res : (∃ f x, popStream r.streams c.sid len = .error f ∧ r.streams[c.sid]? = some x ∧ WordAt st.data.dmem (blk sp c.sid + 32#64) 8 x.next ∧
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 ro) 4 (faultTag f)) ∨
    ∃ vs str' x, popStream r.streams c.sid len = .ok (vs, str') ∧ str'[c.sid]? = some x ∧ WordAt st.data.dmem (blk sp c.sid + 32#64) 8 x.next ∧
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 ro) 4 (2 ^ 32 - 1) ∧ WordAt st.data.dmem (c.R + BitVec.ofNat 64 (ro + 16)) 8 vs.length ∧
      ∃ ptr : BitVec 64, WordAt st.data.dmem (c.R + BitVec.ofNat 64 (ro + 8)) 8 ptr.toNat ∧
        ∀ j (hj : j < vs.length), WordE st.data.dmem (ptr + BitVec.ofNat 64 (24 * j)) vs[j]

/-- **The hint's end**: `pop_run`'s postcondition. -/
abbrev PopEnd [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (es : Nat → BitVec 64 × Nat) (b len : Nat) (s0 : SegMem GPow)
    (Q : PopCode) (F : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  (st'.pc = Host.addrOf (k + 250) ∧ b + len ≤ maxCells ∧ ∃ vs st0, popStream r.streams c.sid len = .ok (vs, st0) ∧
      WitnessNext c F kept (putRunSeg s0 b vs) sp st0 es st'.data) ∨
    (c.sid < r.streams.size ∧ b + len ≤ maxCells ∧ ∃ f, popStream r.streams c.sid len = .error f ∧
      ∃ g', At2 k c.m0 8 (Out c) NoH Q.errP (PErr c s0 (faultTag f) (GhP c r sp b len)) g' st') ∨
    ρ.Stp st'

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {len b : Nat} {s0 : SegMem GPow}

/-- **The pop, at its call and after it.** The premises are `pop_run`'s. -/
theorem pop_cuts (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) (Q : PopCode) {iC : Nat} (hQ : CallCut Q iC) (L : LoopCode) (hLi : L.i = Q.hd)
    (hsr : SegMem.SameRanges c.s s0) (hroom : Room ρ s0 1 1) (hl : len < 2 ^ 32) {F : BitVec 64 → Prop}
    (hF : ∀ p, fw c p → F p)
    (hD : ∀ g d p, c.sid < r.streams.size → GhR c sp g →
      InLim (Q.popRet.envAt k g d) Q.popRet.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → F p)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH Q.chk (PC c r sp b len s0) g st) :
    Eventually ρ.tr (fun before ↦ AtCall k iC Q.ro c sp len s0 before ∧
      Eventually ρ.tr (fun after ↦ ρ.Stp after ∨ (AfterPop k Q.pr Q.ro c r sp len s0 after ∧
        Eventually ρ.tr (PopEnd ρ k c r sp es b len s0 Q F) after)) before) st := by
  have ho := hsr.1
  obtain ⟨hg, hdf, -, σ0, h0, tb0, hsB⟩ := hA.p
  obtain ⟨S, ⟨cs, lv, hw, hlv⟩, ⟨hS0, hSr, hSdi, hSsi, hSdx⟩, cs', S', hw', hL⟩ := hQ
  have hcert := hp.cut3 (B := Q.chk) hg.toGhR rfl rfl st.data.dmem
  refine hp.walk hA hcert hw (allOf_of_forall fun lf hlf ↦ ?_) (allOf_of_forall fun lf hlf st1 ⟨hm1, hcd, hpc1⟩ ↦ ?_)
  · rcases hlv lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  rcases hlv lf hlf with ⟨-, hc⟩ | ⟨hs, rfl⟩
  · -- the stream's bounds panic: not so
    have h0 := PutKit.allOf_mem (P := fun p : SBool × Bool ↦ p.1.eval (Q.chk.envAt k g st.data) = p.2) hcd hc
    rw [bnd_eval H hg rfl rfl, decide_eq_true_eq] at h0
    exact absurd hsid (Nat.not_lt.2 h0)
  rw [hs] at hpc1
  have hro := Q.roOk
  obtain ⟨b0, -, -⟩ := base_gh (k := k) (B := Q.chk) rfl hg.toGhR (d := st.data)
  have hsame : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hm1.sameOutside_within hA.wf hS0 q fun ⟨_, hq, _⟩ ↦ by cases hq
  refine .done _ ⟨⟨hpc1, ?_, ?_, ?_, ?_, σ0, h0, tb0, (hsB.of_same hsame).held⟩, ?_⟩
  · show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hSr]
    show (Q.chk.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [b0]
    exact BitVec.sub_add_cancel _ _
  · show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hSdi]
    show (Q.chk.envAt k g st.data).base 0 + BitVec.ofInt 64 ((Q.ro + 8 : Nat) : Int) = _
    rw [b0, BitVec.ofInt_natCast, FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  · show st1.data.regs.get64 .rsi = _
    rw [hm1.regs .rsi _ hSsi]
    exact streamSym_eval hg.sp hg.sid
  · rw [show reg st1.data .rdx = (Sym.un (.bytes 0 4) .W64 (.var 36)).eval (Q.chk.envAt k g st.data) from hm1.regs .rdx _ hSdx]
    simp only [Sym.eval, UnOp.apply]
    unfold Sym.bytesOf
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    show (g 36).toNat % 2 ^ (8 * 4) % 2 ^ 64 = len
    rw [hg.len, FrameAddress.toNat_ofNat_lt (by omega)]
    omega
  -- From the call: the same walk's leaf as `chk`'s.
  have hcert1 := hp.cut3 (B := Q.chk) hg.toGhR rfl rfl st1.data.dmem
  refine ProverAsm.Runtime.walkE hp.ok hp.code hw' hA.wf ⟨rfl, trivial⟩ (hcert1.rd _ _) (hcert1.wr _ _) hpc1 hm1
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨res, hmod⟩ : ∃ res, popStream r.streams c.sid len = res := ⟨_, rfl⟩
  cases res with
  | ok p =>
    obtain ⟨vs, str'⟩ := p
    refine (pop_ok hp hpop hps H Q ho hl hA hmod hm2 hL hpc2).monoR fun st3 h3 ↦ ?_
    rcases h3 with hA3 | h3
    swap
    · exact .inl h3
    obtain ⟨hg3, -, -, vs', str'', hmod', ptr, hok, hptr, hlen, -, hvals, hst, σ1, h1, tb1, hs1⟩ := hA3.p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hmod.symm.trans hmod'))
    obtain ⟨_, _, _, _, _, _, he⟩ := popStream_ok hmod
    have hsz : c.sid < str'.size := by rw [he]; simpa using hsid
    refine .inr ⟨⟨hA3.pc, cut_rsp rfl rfl hA3 hg3.toGhR, ⟨σ1, h1, tb1, hs1.held⟩, .inr ⟨vs, str', str'[c.sid], hmod, Array.getElem?_eq_getElem hsz,
      (hst c.sid hsz).next, hok, hlen, ptr, hptr, fun j hj ↦ (hvals j hj).1⟩⟩, ?_⟩
    exact (ok_next hp hO hG hSp H Q L hLi hsr hroom hl hF (fun g d p hg ↦ hD g d p hsid hg) hA3).monoR fun _ h ↦ h.elim .inl fun h ↦ .inr (.inr h)
  | error f =>
    refine (pop_fail hp hfail H Q hl hA hsid hmod hm2 hL hpc2 ho).monoR fun st3 h3 ↦ ?_
    rcases h3 with hA3 | h3
    swap
    · exact .inl h3
    obtain ⟨hg3, -, -, f', hmod', σ1, h1, tb1, ef, hop, hfault⟩ := hA3.p
    obtain rfl : f = f' := Except.error.inj (hmod.symm.trans hmod')
    have hcur : WordAt st3.data.dmem (blk sp c.sid + 32#64) 8 r.streams[c.sid].next :=
      (H.streams.stream c.sid hsid).next.of_agree fun i hi ↦ by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
        obtain ⟨hmp, hno, hseg, htb, hW⟩ := (H.block hsid).keep H.toHFrame (32 + i) (by omega)
        exact hop.keeps0 hmp hno hseg htb hW
    refine .inr ⟨⟨hA3.pc, cut_rsp rfl rfl hA3 hg3.toGhR, ⟨σ1, h1, tb1, hop.held⟩, .inl ⟨f, _, hmod, Array.getElem?_eq_getElem hsid, hcur, hfault.1⟩⟩, ?_⟩
    exact (fail_err hp hE H Q ho hsid hA3).monoR fun _ h ↦
      h.elim (fun ⟨hrun, f, hmod, hA4⟩ ↦ .inr (.inl ⟨hsid, hrun, f, hmod, _, hA4⟩)) fun h ↦ .inr (.inr h)

end

#guard_axioms pop_cuts

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
