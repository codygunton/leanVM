module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceSeed
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Model.End.WitnessName
import ProverAsm.Model.Shim.Main
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the state at the interpreter's call, in the caller's own terms

`seed_run` speaks of the call from the entry that has the dispatch's `TOPOLOGY`, at the walk's runtime. Here the call
`c` is the caller's: the real runtime, the entry's memory.

- `StartProgram.publicInput`: the public input of `start`'s program;
- `EndAt`: at the interpreter's call: the arguments, the return address, the callee's precondition;
- `endAt_of`: `RealCall` is `EndAt` of the caller's call;
- `tables_same`: `isa::g_pow`'s `TABLES`, built at the entry, have the same bytes there;
- **`seed_end`**: from the entry to `EndAt`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_name)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverX64V3Clmul.DispKit (SetupStops)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre walkFrame)
open LeanVM.Parameters (E)

@[expose] public section

/-- The caller's call: the real runtime and state, the program's names and main frame. -/
abbrev callOf (rt : Runtime) (S : Nat) (σ : RtState) (p : ProverAsm.Model.Shim.Program) (m : MachineData) : Call :=
  ⟨rt, S, σ, p.decoded.witness.map (·.1), p.decoded.mainFrame, m⟩

/-- **At the interpreter's call** of the caller's call `c`: `ks` and `ke` are the places of `segments::run` and
`walk::<Mem>`, `s` the walk's state, `pb` the plan's buffers; at `segments::run`, `D` of the
callee's blocks, and the precondition for each write set in `W`. -/
def EndAt [Host] (rt : Runtime) (c : Call) (plan : Plan) (pr : LeanVM.Semantics.LeanIsaProgram)
    (s : WalkState ProverAsm.Model.Hints.GPow) (W : BitVec 64 → Prop) (D : (BitVec 64 → Prop) → List Region → Prop) (S T k ke ks : Nat) (seg : Bool) (r : RtState)
    (t : Option Hints.GPowHdr) (st : MachineState) : Prop :=
  (rspOf st.data = c.fr.base ∧ reg st.data .rdi = c.fr.base + 216#64 ∧ reg st.data .rsi = c.fr.base + 600#64 ∧
    reg st.data .rdx = c.fr.base + 1496#64 ∧ reg st.data .rcx = c.fr.base + 808#64 ∧ reg st.data .r8 = c.vec) ∧
  NoWrap (reg st.data .rsi) 48 ∧ ∃ pb bl : List Region, (∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) ∧
    if seg then
      st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
        (∀ W' : BitVec 64 → Prop, (∀ q, W' q → W q) → SegRunPre (fixedKit (eoReads c pb) rowsHeld) (topoEnv W') rt S r plan pr T s [] bl t st.data) ∧ D (eoReads c pb) bl
    else
      st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧ reg st.data .r9 = c.fr.base + 88#64 ∧
        WalkMemPre (fixedKit (eoReads c pb) rowsHeld) rt (S + 2448) r plan pr s [] .never bl t st.data

end

public section

/-- **The public input of `start`'s program** is the statement's. -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.publicInput {x : Input} {program : ProverAsm.Model.Shim.Program}
    (hv : ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) :
    program.decoded.publicInput = (x.input.word0, x.input.word1) := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, -, rfl⟩ := h
  obtain ⟨p, hok, -, -, hpub, -⟩ := ProverAsm.Model.Shim.start_okOr hv henc hmf hI hH hA hNB hNL hS hE hV
  have hpq : q = p := by
    unfold ProverAsm.Model.End.startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  subst hpq
  exact hpub

/-- The walk's shared reads are those of a call with the same program, frame and program's blocks. -/
theorem reads_eq [Kraken.Labels] {c c' : Call} {pb : List Region} (h1 : c'.prog = c.prog)
    (h2 : c'.fr.base = c.fr.base)
    (h3 : programBlocks c'.m0.dmem c'.prog = programBlocks c.m0.dmem c.prog) :
    eoReadsOf c' (elemsBlocks c.m0.dmem c.wit 0 c.n) pb = eoReads c pb := by
  funext q
  unfold eoReadsOf eoReads callerBlksOf callerBlks
  rw [h3, h1, h2]

/-- The plan's 48 bytes do not wrap. -/
private theorem plan_noWrap {b : BitVec 64} (h : NoWrap b (frameSize + 8)) : NoWrap (b + 600#64) 48 := by
  have hf : frameSize = 2896 := rfl
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, show (600#64 : BitVec 64).toNat = 600 from rfl]
  omega

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {Z : BitVec 64 → Prop}
  {σ0 σ r : RtState} {m0 m : MachineData} {rt : Runtime} {S n : Nat} {H Hq : BitVec 64 → Prop} {x : Input}
  {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k ke ks St Sp Sd : Nat}
  {Stp Cs : MachineState → Prop} {d w : DataMem}

/-- `segments::run`'s label is at its place. -/
private theorem segRun_at (h : Placed SegmentsRun.code ks) : Kraken.label! segRunLabel = Host.addrOf ks := by
  have h1 := h.label SegmentsRun.entry_at
  rw [show SegmentsRun.entryOffset = 0 from rfl, Nat.add_zero] at h1
  exact h1

/-- `walk::<Mem>`'s label is at its place. -/
private theorem walkMem_at (h : Placed ExecuteMem.code ke) :
    Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke := by
  have h1 := h.label ExecuteMem.entry_at
  rw [show ExecuteMem.entryOffset = 0 from rfl, Nat.add_zero] at h1
  exact h1

/-- **`RealCall` in the caller's terms**, for the places `ks`, `ke` of the two callees' labels. -/
theorem endAt_of [WalkMem.SitesLaw] {c c' : Call} {cp : Compiled} {wit : List (String × List (List E))}
    {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E} {W : BitVec 64 → Prop} {D : (BitVec 64 → Prop) → List Region → Prop} {t : Option Hints.GPowHdr} {T : Nat}
    {Hq : BitVec 64 → Prop}
    {st : MachineState} (ls : Kraken.label! segRunLabel = Host.addrOf ks)
    (le : Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke) (hf : c'.fr.base = c.fr.base)
    (hve : c'.vec = c.vec) (hpr : c'.prog = c.prog)
    (hb : programBlocks c'.m0.dmem c'.prog = programBlocks c.m0.dmem c.prog) (hnw : NoWrap c.fr.base (frameSize + 8))
    (h : RealCall k c' cp wit (elemsBlocks c.m0.dmem c.wit 0 c.n) pr v0 v1 rt S T W D seg r Hq t st) :
    EndAt rt c (planNew cp wit).1 pr (seedState cp wit c'.mf v0 v1) W D S T k ke ks seg r t st := by
  obtain ⟨d0, pb, bl', hd, hpb, -, hc⟩ := h
  have e1 : rspOf st.data = c'.fr.base := hd.rsp
  have e2 : reg st.data .rdi = c'.fr.base + 216#64 := hd.rdi
  have e3 : reg st.data .rsi = c'.fr.base + 600#64 := hd.rsi
  have e4 : reg st.data .rdx = c'.fr.base + 1496#64 := hd.rdx
  have e5 : reg st.data .rcx = c'.fr.base + 808#64 := hd.rcx
  rw [hf] at e1 e2 e3 e4 e5
  rw [reads_eq hpr hf hb, hf] at hc
  have e6 : NoWrap (reg st.data .rsi) 48 := by
    rw [e3]
    exact plan_noWrap hnw
  refine ⟨⟨e1, e2, e3, e4, e5, hd.r8.trans hve⟩, e6, pb, bl', hpb, ?_⟩
  cases seg with
  | true => exact ⟨hc.1.1.trans ls, hc.1.2, hc.2⟩
  | false => exact ⟨hc.1.1.trans le, hc.1.2, hc.2.1, hc.2.2.1⟩

/-- **`TABLES`, built at the entry `m`, have the same bytes** where the walk's shared memory holds, and are there. -/
theorem tables_same {h0 : HistPre (onceVocab tb cell off σs ms m.dmem).whole σ H m (· ∈ onceBuf m)}
    (h : (callVocab tb cell off σs ms m.dmem σ H m h0 w).Sh.At r d Hq)
    (ht : WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0) :
    GPowTablesAt r d ∧ WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 ∧
      ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → d.get? q = m.dmem.get? q := by
  obtain ⟨⟨H1, ⟨hr, hk⟩, -, -, -⟩, -, -⟩ := h
  obtain ⟨hs, -⟩ := hk.1 ht.2
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 hr
  have same : ∀ q, TablesMem m.dmem q → d.get? q = m.dmem.get? q := fun q hq ↦ (hs q hq).2
  refine ⟨hv.ready.tables, ht.of_agree fun i hi ↦ same _ (.inl ?_), same⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

/-- **From the entry of `execute_once` to the interpreter's call**, or a stop, in the caller's terms; the plan matches
the statement's program, and `TABLES` are kept. -/
theorem seed_end [CallShape] (hpl : Placed code k) (hke : Placed ExecuteMem.code ke)
    (hks : Placed SegmentsRun.code ks)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms m.dmem).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H
      x p bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x p) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) (hcap : VecHdrAt m.dmem (reg m .r9) ⟨0, 8⟩ 0)
    (hel : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 p.decoded.witness.length,
      b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live)
    (hmf : p.decoded.mainFrame < maxCells) (hnm : (p.decoded.witness.map (·.1)).Nodup)
    (hTa : WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0)
    (hset : SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms m.dmem rt (S + segRunFrame) σ H p m h.histPre) σ tb cell off St Sp
      Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame))
    (htls : TlsGetAddrSpec rt (S + segRunFrame) tb) (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x p bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) p { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions proveImage.fixed q) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
      (GPowTablesAt r st.data.dmem ∧ WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q →
          st.data.dmem.get? q = m.dmem.get? q) ∧
      EndAt rt (callOf rt (S + segRunFrame) σ p m) (planNew (p.decoded.compiled p.decoded.hints) p.decoded.witness).1
        x.prog (seedState (p.decoded.compiled p.decoded.hints) p.decoded.witness p.decoded.mainFrame x.input.word0
          x.input.word1) (HeapByte Z σ0 m0) (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (p.decoded.compiled p.decoded.hints) p.decoded.witness).1 x.prog (planNew (p.decoded.compiled p.decoded.hints) p.decoded.witness).1.streams st.data) S T k ke ks
        seg r t st) ⟨m, Host.addrOf k⟩ := by
  have hnw := frame_noWrap (entry_of_shared h hsp hv hO hP callRepr_name).1
  have hn : (p.decoded.witness.map (·.1)).length = p.decoded.witness.length := List.length_map _
  have hbuf : onceBuf m = [] := (onceBuf_hdr hcap).symm.trans (by simp [VecHdr.block])
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc (elemsBlocks m.dmem (reg m .rdx) 0 p.decoded.witness.length) w
      p.decoded.witness (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) p { m with dmem := w })) := fun V w keep ↦ by
    have hlen : ∀ i < p.decoded.witness.length, ∀ b ∈ (reg m .rdx + BitVec.ofNat 64 (48 * i), 48) ::
        elemBlocks m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i)), ∀ j < b.2,
        w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun i hi b hb j hj ↦ by
      refine keep _ fun hx ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (names_of (h.preVocab hX) callRepr_name hi).1.1.2.2.2 j hj (.inr (.inl (.inl hx)))
      · have hb' := hel b (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩)
        exact (mem_view.mp hb').2 ⟨_, hx, inRange_add hj⟩
    have e := elems_same h.slice hlen
    have hsl : ProverAsm.Statement.SliceAt 48 8 callRepr.witnessElem w (reg m .rdx).toNat p.decoded.witness := ⟨h.slice.1, h.slice.2.1, h.slice.2.2.1, fun i hi ↦ by
      have h1 := h.slice.2.2.2 i hi
      have h2 := hlen i hi
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1 ⊢
      exact callRepr.witnessElem_frame h1 (h2 _ (List.mem_cons_self ..)) fun b hb ↦ h2 b (List.mem_cons_of_mem _ hb)⟩
    rw [← e]
    exact hn ▸ witSrc_seed (c := onceCall V rt (S + segRunFrame) σ (HeldMem σ H) p { m with dmem := w }) (fun b hb ↦ by
      have hb : b ∈ elemsBlocks w (reg m .rdx) 0 p.decoded.witness.length := hn ▸ hb
      exact (h.rt.2.2.1.2.2 b (mem_view.mp (hel b (e ▸ hb))).1).2.1) rfl hsl
  refine (seed_run hpl h hsp hv hO hCl hC hP hlive hvec (fun b hb ↦ ⟨hel b hb, hbuf ▸ List.not_mem_nil⟩) hws hmf hnm (.of_setups hset.alloc hset) hcs hst hD hX hXO hI hfmt hnew htls L hte henv
    hvi).mono fun st a ↦ a.imp_right fun ⟨w, T, r, t, Hq, _, _, b1, hb, _, _, _, hc⟩ ↦ ⟨T, r, t, tables_same b1 hTa, ?_⟩
  rw [← hn] at hc
  exact endAt_of (c := callOf rt (S + segRunFrame) σ p m)
    (c' := onceCall (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) p
      { m with dmem := w }) (segRun_at hks) (walkMem_at hke) rfl rfl rfl hb hnw hc

end

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.publicInput
#guard_axioms endAt_of
#guard_axioms tables_same
#guard_axioms seed_end

end ProverX64V3Clmul.Execute.ExecOnce
