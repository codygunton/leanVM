module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.CallsFrom
public import ProverX64V3Clmul.Execute.ExecOnce.EntryFrom
public import ProverX64V3Clmul.Execute.ExecOnce.TopoHist
import ProverX64V3Clmul.Execute.ExecOnce.PlanSrc
import ProverX64V3Clmul.Execute.WalkMem.InsPlan
import ProverAsm.Model.End.PlanFacts
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the interpreter's call

`calls_of_entry`: from `ExecuteOncePre` the machine reaches the call of `segments::run` or of `walk::<Mem>` (`AtCalls`),
or a stop in `Stp`. The call is that of the entry `m2`, which has the `TOPOLOGY` that the dispatch detected
(`hist_restart`); `m2` differs from the entry in these bytes only.

- `dispatch_of_entry_of`: the part up to 381 for names with `PoolOf W`;
- `OnceStop`, `onceStop_ok`: the stops of a process that can set its pool up, and that a dispatch may reach
  (`StopsOk`): an allocation failure, a stop inside a setup, or the entry at which the dispatcher raises a claim's
  panic;
- `PlanSite`: what `Plan::new`'s dispatch takes of the entry, the image and the pool's contracts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverX64V3Clmul.DispKit (ColdStop PoolEndsOf)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem (InsMatch)

@[expose] public section

/-- **A stop of `execute_once`**: an allocation failure, a stop inside one of the two setups, or the entry at which the
dispatcher raises a claim's panic again. -/
def OnceStop [Host] (st : MachineState) : Prop := ColdStop st ∨ st.pc = Kraken.label! resumeUnwindLabel

/-- The image's bytes that the runtime does not own: the statics and the thread-locals. -/
abbrev ImgRw [Kraken.Labels] (tb : BitVec 64) : BitVec 64 → Prop :=
  InRegions (proveImage.writable ++ proveImage.cells tb)

/-- The shared memory's names at an entry `m` in the ready state: `TABLES`, built in `w0`, keeps its bytes. -/
abbrev onceVocab [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) :
    ExecVocab := (readyVocab tb cell off σs ms).tabled w0

/-- The walk's names up to the dispatch, with the history since the entry `m`. -/
abbrev planVocab [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) (σ : RtState)
    (H : BitVec 64 → Prop) (m : MachineData)
    (h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)) : ExecVocab :=
  preVocab (onceVocab tb cell off σs ms w0) σ H m (· ∈ onceBuf m) h0 (ImgRw tb)

/-- The walk's names after the dispatch: `TOPOLOGY` has the bytes of `w`. -/
abbrev callVocab [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) (σ : RtState)
    (H : BitVec 64 → Prop) (m : MachineData) (h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m))
    (w : DataMem) : ExecVocab := topoVocab (onceVocab tb cell off σs ms w0) σ H m (· ∈ onceBuf m) h0 (ImgRw tb) w

/-- The walk's call up to the dispatch, from the entry `m`. -/
noncomputable abbrev planCall [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem)
    (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program)
    (m : MachineData) (h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)) : Call :=
  onceCall (planVocab tb cell off σs ms w0 σ H m h0) rt S σ (HeldMem σ H) program m

/-- **What `Plan::new`'s dispatch takes** at the call `c`, the real runtime `rt` in the state `σ`: the image, the
read-only data of the site, the contracts of the setups and of the pool with room for a claim (`Sd`), the closure. -/
structure PlanSite [Host] (Stp : MachineState → Prop) (rt : Runtime) (c : Call) (σ : RtState) (tb cell : BitVec 64)
    (off St Sp Sd : Nat) : Prop where
  img : EoImage c tb off σ
  lab : EoLabRo c
  plan : EoPlanRo c
  vt : EoVt c
  vtNw : NoWrap (addrOf Disp.eoK.vt) (vtableCall + 8)
  roomT : rt.budget ≤ St ∧ St + 8 ≤ c.S
  roomP : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S
  topo : TopologyInitSpec rt St tb
  pool : PoolInitSpec rt Sp tb off
  /-- The two setups return with the direction flag clear. -/
  flag : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off
  roomD : Sd + drainFrame ≤ c.S
  budget : rt.budget ≤ Sd + drainFrame
  drain : DrainSpecMachine rt Sd cell off
  lone : LoneLib rt tb
  clos : ∀ tb', ClosFn rt Sd tb' Stp

end

public section

/-- **A dispatch may reach these stops.** -/
theorem onceStop_ok [Host] : StopsOk OnceStop := by
  have ha : ∀ l ∈ ProverAsm.Statement.allocFailureEntries, l ∈ stopEntries := by decide +kernel
  have hr : resumeUnwindLabel ∈ stopEntries := by decide +kernel
  refine ⟨fun st h ↦ ?_, .inr fun _ h ↦ .inr h⟩
  rcases h with (⟨l, hl, h⟩ | h) | h
  · exact ⟨l, ha l hl, h⟩
  · exact h.1
  · exact ⟨_, hr, h⟩

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}
  {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S n : Nat}
  {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {k St Sp Sd : Nat} {Stp Cs : MachineState → Prop}

omit [Host] in
/-- What the plan's proof takes of the program's size and its hints' number. -/
private theorem seed_sizes (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hmf : program.decoded.mainFrame < maxCells) :
    let cp := program.decoded.compiled program.decoded.hints
    (cp.hints.flatMap (·.2)).length < 2 ^ 32 ∧ 32 * cp.hints.length < 2 ^ 64 ∧ 0 < cp.prog.size ∧
      cp.prog.size + 2 < 2 ^ 32 ∧
      max (cp.prog.size + 2) program.decoded.mainFrame < ProverAsm.Model.Hints.maxIndex := by
  intro cp
  have hF := hsp.fits hv
  obtain ⟨-, hEn⟩ := hsp.plan hv program.decoded.witness
  have hsz : cp.prog.size = program.decoded.prog.length := by simp [cp, ProverAsm.Model.Shim.Decoded.compiled]
  have hmf' : program.decoded.mainFrame < 2 ^ 28 := hmf
  have hsize := hF.size
  have hentries : program.decoded.hints.length < 2 ^ 32 := hF.entries
  have hlen : cp.hints.length = program.decoded.hints.length := rfl
  have hp : cp.prog.size = 2 ^ x.prog.logSize := hEn.size
  have h1 : 2 ^ x.prog.logSize < 2 ^ 30 := by rw [← hp, hsz]; exact hsize
  have h4 : x.prog.logSize < 30 := (Nat.pow_lt_pow_iff_right (by decide)).mp h1
  have h5 : 2 ^ x.prog.logSize ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
  have h6 : 0 < 2 ^ x.prog.logSize := Nat.two_pow_pos _
  refine ⟨Nat.lt_of_le_of_lt hF.good.count (by decide), by omega, by omega, by omega, ?_⟩
  exact Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le (m := 2 ^ 30) (by omega) (by decide), Nat.lt_trans hmf' (by decide)⟩

omit [Host] in
/-- **A hint in a memory with the same bytes on the reads.** -/
theorem hintIn_same {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {y : RHint} (hh : HintIn R d a y)
    (hag : ∀ p, R p → d'.get? p = d.get? p) : HintIn R d' a y := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hintIn_move hh hag
  refine ⟨g1, g2, g3, g4, g5, g6, fun s hs ↦ ?_⟩
  obtain ⟨⟨⟨p, w1, w2, w3, w4⟩, r1, r2⟩, hl⟩ := hh.2.2.2.2.2.2 s hs
  have e8 : ∀ i, a + 24#64 + 8#64 + BitVec.ofNat 64 i = a + 24#64 + BitVec.ofNat 64 (8 + i) := fun i ↦ by
    rw [BitVec.add_assoc (a + 24#64), BitVec.ofNat_add]
  have w1' : WordAt d' (a + 24#64) 8 p.toNat := w1.of_agree fun i hi ↦ hag _ (r1 i (by omega))
  refine ⟨⟨⟨p, w1', w2.of_agree fun i hi ↦ ?_, fun i hi ↦ ?_, w4⟩, r1, fun q hq ↦ ?_⟩, hl⟩
  · rw [e8]
    exact hag _ (r1 (8 + i) (by omega))
  · have hlen : s.toUTF8.toList.length = s.utf8ByteSize := ProverAsm.Model.Shim.length_toUTF8_toList s
    exact (hag _ (r2 p w1 i (hlen ▸ hi))).trans (w3 i hi)
  · obtain rfl : q = p := BitVec.eq_of_toNat_eq (hq.2.symm.trans w1'.2)
    exact r2 q w1

/-- `GPow::new`'s read-only constants, from the image's regions at the entry. -/
private theorem hintRo_of {c : Call} (hro : EntryRo c) (hI : SegRunImage c.m0.dmem)
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8) :
    HintRo c (· = c.m0.dmem) := by
  have mem : ∀ r ∈ WalkMem.constRegs, r ∈ segRunImageRegions := fun r hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  exact {
    look := fun l hl ↦ ⟨hro.area _ (mem _ (List.mem_append_left _ (List.mem_map_of_mem hl))), (hI.lookups l hl).2⟩
    frob := hro.area _ (mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    errno := ⟨hro.area (Hints.errnoSlot, 8) (mem _ (List.mem_append_right _ (by simp))), hte⟩
    bytes := fun d hd ↦ hd ▸ ⟨fun l hl ↦ (hI.lookups l hl).1, hI.frob⟩ }

/-- **From the dispatch's end to the interpreter's call**, for the call of a shared precondition. The state at 381 can
have its events named by another call `c0` with the same main frame (`hlq`, `hev`: the lists' hints at `lq`). -/
theorem calls_of_shared [WalkMem.SitesLaw] {V : ExecVocab} {c0 : Call} {R : BitVec 64 → Prop} {M : DataMem → Prop} {b1 E : List Region}
    {g : Nat → BitVec 64} {ph : Nat → PartHdr} {ctrl : BitVec 64} {N : Nat} {lq lq' : Nat → BitVec 64}
    {st : MachineState} {hk : VecHdr} {wb : List Region} {ops : BitVec 64}
    (hpl : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hS : EntrySeg (onceCall V rt S σ H program m) (program.decoded.compiled program.decoded.hints)
      program.decoded.witness wb hk lq' ops) (hmf : program.decoded.mainFrame < maxCells)
    (L : OnceLib (plainRt rt V.Sh) S) (hl : EoLabs (onceCall V rt S σ H program m))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : EnvLookupP (onceCall V rt S σ H program m))
    (hN' : NamesOk (onceCall V rt S σ H program m) program.decoded.hints R) (hmf0 : c0.mf = program.decoded.mainFrame)
    (hlq : HintsAt (onceCall V rt S σ H program m) m.dmem (program.decoded.compiled program.decoded.hints) lq)
    (hev : ∀ d, EoDone c0 program.decoded.prog.length program.decoded.hints ctrl N g E d →
      ListsAt d (g 34) program.decoded.hints.length lq (listLen program.decoded.hints)
        (listFirst program.decoded.prog.length program.decoded.hints))
    (hx : PlanParts R (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M
      (fun _ ↦ False) b1 g E (EoDone c0 program.decoded.prog.length program.decoded.hints ctrl N g E) ph)
    (hp : PlanDone k (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M (fun _ ↦ False)
      b1 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      AtCalls k (onceCall V rt S σ H program m) (program.decoded.compiled program.decoded.hints)
        program.decoded.witness wb x.prog x.input.word0 x.input.word1 seg st') st := by
  obtain ⟨hwf, hEn⟩ := hsp.plan hv program.decoded.witness
  obtain ⟨s1, s2, s3, s4, s5⟩ := seed_sizes hsp hv hmf
  have hS' : EntrySeg (onceCall V rt S σ H program m) (program.decoded.compiled program.decoded.hints)
      program.decoded.witness wb hk lq ops := { hS with hints := hlq }
  have hflag : (rspOf m + 8#64, 1) ∈ onceWr m := by simp [onceWr]
  have hsa : SegArg (onceCall V rt S σ H program m) seg :=
    { word := h.flag
      area := obj_area h (o := (rspOf m + 8#64, 1)) (List.mem_append_left _ hflag) Nat.one_pos
      res := Apart.symm' ((List.pairwise_cons.mp h.apart).1 (rspOf m + 8#64, 1) (by simp))
      vec := Apart.symm'
        ((List.pairwise_cons.mp (List.pairwise_cons.mp h.apart).2).1 (rspOf m + 8#64, 1) (by simp)) }
  have hpub := obj_area h (o := (reg m .r8, 48)) (by simp [onceWr, onceRd]) (Nat.succ_pos _)
  have word : ∀ j < 6, WordAt m.dmem (reg m .r8 + BitVec.ofNat 64 (8 * j)) 8
      ((ProverAsm.Statement.publicInputWords x.input).getD j 0) := fun j hj ↦
    ⟨fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpub.1 _ (by omega), h.pub j hj⟩
  exact calls_of_381 (pr := x.prog) (v0 := x.input.word0) (v1 := x.input.word1) (seg := seg) (c0 := c0)
    (ctrl := ctrl) (N := N) hpl hS' hl hN' L (hintRo_of hS.ro hS.image hte) henv hsa (hsp.fits hv).good.noPrint hwf
    (hEn.insMatch _) s1 s2 s3 s4 s5 (Nat.lt_trans hmf (by decide)) hmf0
    ⟨word 0 (by decide), word 1 (by decide), word 2 (by decide)⟩
    ⟨word 3 (by decide), word 4 (by decide), word 5 (by decide)⟩ hev hx hp

/-- **`dispatch_of_entry_at` for names with `PoolOf W`** (`hp0`), with a new pool in `W` (`hW`). -/
theorem dispatch_of_entry_of {V : ExecVocab} {W : BitVec 64 → Prop} (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off) (hp0 : ∀ r Hq d, V.Sh.At r d Hq → PoolOf W d) (hpl : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR) (hmf : program.decoded.mainFrame < maxCells)
    (hnm : (program.decoded.witness.map (·.1)).Nodup) {w : DataMem} (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms w) (hw : ∀ r Hq d, V.Sh.At r d Hq → TopoCold d → TopoCold w) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (onceCall V rt S σ H program m) σ tb cell off St Sp Sd)
    (hfmt : TwiceFormatSpec (plainRt rt V.Sh) S) (hnew : ExecErrorNewAllocSpec (plainRt rt V.Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : OnceLib (plainRt rt V.Sh) S)
    (hlink : ∀ r Hq Lb d, (onceCall V rt S σ H program m).fr.RtNow (plainView r Hq) Lb d →
      (onceCall V rt S σ H program m).fr.Keeps d → V.Sh.At r d.dmem Hq →
      HeldLinkOf (PoolOf W) V.Sh (readyVocab tb cell off σs ms) rt (ImgRw tb) r d Hq) :
    ∃ ctrl N, HintMapAt (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) m.dmem (reg m .rsi)
        program.decoded.hints ctrl N ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (g : Nat → BitVec 64) (b1 E : List Region) (ph : Nat → PartHdr)
        (M : DataMem → Prop) (T : Nat),
        PlanParts (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) (onceCall V rt S σ H program m)
            program.decoded.prog.length program.decoded.hints M (fun _ ↦ False) b1 g E
            (EoDone (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints ctrl N g E) ph ∧
          PlanDone k (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M (fun _ ↦ False)
            b1 g st ∧ T < 2 ^ 64 ∧ TopologyAt T st.data.dmem) ⟨m, Host.addrOf k⟩ := by
  have hF := hsp.fits hv
  obtain ⟨he, he1, hidx, -⟩ := entry_of_shared h hsp hv hO hP hN
  have hro := reads_off h
  have hlm := h.rt.2.2.1.2.2
  have hPI := hP.program h.prog he.prog.2.1 (fun b hb ↦ (hlm b (h.blLive b hb)).2.1) fun b hb ↦ (hlm b (h.blLive b hb)).1
  obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
  have he2 : Entry2 (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints ctrl N :=
    Entry2.of_map hro hM (fun e he ↦ by
      simpa [ProverAsm.Model.Shim.Decoded.compiled] using hF.good.pcLt e he) hF.entries
  have hone : ¬ (onceCall V rt S σ H program m).GivenTwice := by
    rintro ⟨i, hi, j, hj, hE⟩
    have hi' : i < (program.decoded.witness.map (·.1)).length := hi
    have := (hnm.getElem?_inj (Nat.lt_trans hj hi')).mp hE
    omega
  refine ⟨ctrl, N, hM, (head_run hpl he he1 he2 hidx L.bcmp hfmt hnew L.calloc L.malloc (htls.plain _)
    hD.lone.plt).bind fun s1 a1 ↦ ?_⟩
  rcases a1 with ⟨g, a1⟩ | a1 | a1
  rotate_left
  · obtain ⟨-, -, e, -, hE, -⟩ := a1.err
    exact hE.elim (fun h ↦ absurd h.2 (Nat.not_le_of_lt hmf)) fun h ↦ absurd h.2.2 hone
  · exact .done _ (.inl (hset.alloc _ (a1.abort hone hmf)))
  have hmap : ∀ q, (InRange (reg m .rsi) 216 q ∨ InRegions bl q) → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact he.prog.1 j hj
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact (hlm b (h.blLive b hb)).1 j hj
  have hgot : ∀ q, (InRange (reg m .rsi) 216 q ∨ InRegions bl q) → GotApart q 1 := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact h.progGot.at_byte hq
    · exact (h.rt.2.2.2.2.1.2.1 b (h.blLive b hb)).at_byte hq
  have hcnt : (program.decoded.hints.flatMap (·.2)).length < 2 ^ 32 := (seed_sizes hsp hv hmf).1
  exact (dispatch_381_of (σs := σs) (ms := ms) hpl he he2 hD.lab hD.vtNw hD.flag hW hp0 hset hw hcs hD.roomT hD.roomP hD.topo hD.pool rfl
    hD.img hro hmap hgot hM hcnt hD.plan hD.vt hD.roomD hD.budget hst hD.drain hD.lone hD.clos hlink a1).mono
    fun s2 a2 ↦ a2.imp_right fun ⟨b1, E, ph, hx, hp, T, hT, ht⟩ ↦ ⟨_, b1, E, ph, _, T, hx, hp, hT, ht⟩

/-- **`dispatch_of_entry` for the stops of a call in the memory `w`** (`StartStopsAt`; `hw` as in `dispatch_381_at`). -/
theorem dispatch_of_entry_at {V : ExecVocab} (hpl : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR) (hmf : program.decoded.mainFrame < maxCells)
    (hnm : (program.decoded.witness.map (·.1)).Nodup) {w : DataMem} (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms w) (hw : ∀ r Hq d, V.Sh.At r d Hq → TopoCold d → TopoCold w) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (onceCall V rt S σ H program m) σ tb cell off St Sp Sd)
    (hfmt : TwiceFormatSpec (plainRt rt V.Sh) S) (hnew : ExecErrorNewAllocSpec (plainRt rt V.Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : OnceLib (plainRt rt V.Sh) S)
    (hlink : ∀ r Hq Lb d, (onceCall V rt S σ H program m).fr.RtNow (plainView r Hq) Lb d →
      (onceCall V rt S σ H program m).fr.Keeps d → V.Sh.At r d.dmem Hq →
      HeldLink V.Sh (readyVocab tb cell off σs ms) rt (ImgRw tb) r d Hq) :
    ∃ ctrl N, HintMapAt (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) m.dmem (reg m .rsi)
        program.decoded.hints ctrl N ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (g : Nat → BitVec 64) (b1 E : List Region) (ph : Nat → PartHdr)
        (M : DataMem → Prop) (T : Nat),
        PlanParts (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) (onceCall V rt S σ H program m)
            program.decoded.prog.length program.decoded.hints M (fun _ ↦ False) b1 g E
            (EoDone (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints ctrl N g E) ph ∧
          PlanDone k (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M (fun _ ↦ False)
            b1 g st ∧ T < 2 ^ 64 ∧ TopologyAt T st.data.dmem) ⟨m, Host.addrOf k⟩ :=
  dispatch_of_entry_of (W := fun _ ↦ True) (fun hu ↦ ⟨fun hS hs hc ↦ ((hset.pool hu).run hS hs hc).of_true⟩) (fun _ _ _ _ _ _ _ ↦ trivial) hpl h hsp hv hO hP hN hmf hnm hset hw hcs hst hD hfmt hnew htls L
    fun r Hq Lb d h1 h2 h3 ↦ (hlink r Hq Lb d h1 h2 h3).of

/-- **From the entry to the end of `Plan::new`'s dispatch** (381), or a stop. The names of the witness are distinct and
the main frame is in bounds, so no early error returns. `hlink`: the walk's shared memory takes the dispatch's step. -/
theorem dispatch_of_entry {V : ExecVocab} (hpl : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR) (hmf : program.decoded.mainFrame < maxCells)
    (hnm : (program.decoded.witness.map (·.1)).Nodup) (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (onceCall V rt S σ H program m) σ tb cell off St Sp Sd)
    (hfmt : TwiceFormatSpec (plainRt rt V.Sh) S) (hnew : ExecErrorNewAllocSpec (plainRt rt V.Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : OnceLib (plainRt rt V.Sh) S)
    (hlink : ∀ r Hq Lb d, (onceCall V rt S σ H program m).fr.RtNow (plainView r Hq) Lb d →
      (onceCall V rt S σ H program m).fr.Keeps d → V.Sh.At r d.dmem Hq →
      HeldLink V.Sh (readyVocab tb cell off σs ms) rt (ImgRw tb) r d Hq) :
    ∃ ctrl N, HintMapAt (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) m.dmem (reg m .rsi)
        program.decoded.hints ctrl N ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (g : Nat → BitVec 64) (b1 E : List Region) (ph : Nat → PartHdr)
        (M : DataMem → Prop) (T : Nat),
        PlanParts (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) (onceCall V rt S σ H program m)
            program.decoded.prog.length program.decoded.hints M (fun _ ↦ False) b1 g E
            (EoDone (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints ctrl N g E) ph ∧
          PlanDone k (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M (fun _ ↦ False)
            b1 g st ∧ T < 2 ^ 64 ∧ TopologyAt T st.data.dmem) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨w, hs, hw⟩ := hset.exists_at
  exact dispatch_of_entry_at hpl h hsp hv hO hP hN hmf hnm hs (fun _ _ d _ ↦ hw d) hcs hst hD hfmt hnew htls L hlink

/-- **`calls_of_entry`, where `TOPOLOGY`'s stops are asked only if it is not set at the call** (`StartStopsAt` for the call's own memory). -/
theorem calls_of_entry_at [WalkMem.SitesLaw] (Q : MachineData → VecHdr → List Region → Prop) (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR)
    (hSeg : ∀ V w, SameOutside m.dmem w InTopo →
      ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      ∃ hk wb lq ops, Q { m with dmem := w } hk wb ∧
        EntrySeg (onceCall V rt S σ (HeldMem σ H) program { m with dmem := w })
          (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk lq ops)
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms m.dmem) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt S σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) S) (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : ∀ Sh, OnceLib (plainRt rt Sh) S)
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w })) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (hk : VecHdr) (wb : List Region),
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x
          program bl seg { m with dmem := w } ∧
        TopologyAt T w ∧ T < 2 ^ 64 ∧ SameOutside m.dmem w InTopo ∧
        Q { m with dmem := w } hk wb ∧
        EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        AtCalls k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program
            { m with dmem := w }) (program.decoded.compiled program.decoded.hints)
          program.decoded.witness wb x.prog x.input.word0 x.input.word1 seg st) ⟨m, Host.addrOf k⟩ := by
  have hXS : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ImgRw tb q := fun q hq ↦ hq.elim stat_image (hXO q)
  have hXT : ∀ q, InTopo q → ImgRw tb q := fun q hq ↦
    hXS q (.inl (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq))
  have h1 := h.preVocab hX
  obtain ⟨ctrl, N, hM, hrun⟩ := dispatch_of_entry_at (σs := σs) (ms := ms) hpl h1 hsp hv hO hP hN hmf hnm hset
    (fun _ _ _ hs hc ↦ Classical.byContradiction fun hn ↦ hn (topoCold_of (hs.2.1 hn) hc)) hcs hst hD
    (hfmt _) (hnew _) htls (L _) fun r Hq Lb d b1 b2 b3 ↦ heldLink_topo hI h.histPre hX hXS rfl rfl b1 b2 b3
  refine hrun.bind fun s2 a2 ↦ ?_
  rcases a2 with a2 | ⟨g, b1, E, ph, M, T, hx, hp, hT, ht⟩
  · exact .done _ (.inl a2)
  obtain ⟨h2, ht2, hout, hsame, hp2, hx2⟩ := hist_restart h hI hX hXT hp hx hT ht
  have hro := reads_off h1
  have hbl : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  have hbl2 : bl = programBlocks (atTopo m s2.data.dmem).dmem (reg m .rsi) := h2.prog.2.2
  have hcnt : (program.decoded.hints.flatMap (·.2)).length < 2 ^ 32 := (seed_sizes hsp hv hmf).1
  -- the hints of the lists, at the first call's pointers
  have hlq : HintsAt (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ
      (HeldMem σ H) program (atTopo m s2.data.dmem)) (atTopo m s2.data.dmem).dmem
      (program.decoded.compiled program.decoded.hints)
      (hintPtr (planCall tb cell off σs ms w0 rt S σ H program m h.histPre) ctrl N) := fun j hj i hi ↦ by
    have h3 := (PlanJob.hint_vec (c := planCall tb cell off σs ms w0 rt S σ H program m h.histPre) hM hj).2.2.2.2 i hi
    have h4 := hintIn_same h3 (d' := (atTopo m s2.data.dmem).dmem) fun q hq ↦ hsame.same q (hro.own q hq)
    have e : (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) =
        ProgIn (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ
          (HeldMem σ H) program (atTopo m s2.data.dmem)) :=
      funext fun q ↦ congrArg (fun b ↦ InRange (reg m .rsi) 216 q ∨ InRegions b q) hbl2
    rw [← e]
    exact h4
  obtain ⟨hk, wb, lq', ops, hb, hS⟩ := hSeg _ _ hout h2
  have hl : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ (HeldMem σ H) program
      (atTopo m s2.data.dmem)) := ⟨hsame.area.mpr hD.lab.table, hsame.area.mpr hD.lab.lcpi⟩
  have hc := calls_of_shared (R := fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q)
    (c0 := planCall tb cell off σs ms w0 rt S σ H program m h.histPre) (ctrl := ctrl) (N := N) hpl h2 hsp hv hS
    hmf (L _) hl hte (henv _ hout h2)
    (namesOk_of_shared h2 hP) rfl hlq
    (fun d hd ↦ listsAt_events hM (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
      (Nat.lt_of_le_of_lt (hmFold_fits hcnt) (by decide))) hd.ev) hx2 hp2
  exact hc.mono fun s3 a3 ↦ a3.elim (fun a3 ↦ .inl (hset.alloc _ a3)) fun a3 ↦
    .inr ⟨(atTopo m s2.data.dmem).dmem, T, hk, wb, h2, ht2, hT, hout, hb, hS.live, hl, a3⟩

/-- **From the entry of `execute_once` to the interpreter's call**, or a stop. `hX`: the statics and the thread-locals
are the shared memory's. `henv`: the environment's lookup, at the entry with the dispatch's `TOPOLOGY`. `hSeg`: what the
calls take of the entry, for the lanes' header and the witness's blocks that `Q` names (`entrySeg_of`,
`entrySeg_seed`). -/
theorem calls_of_entry [WalkMem.SitesLaw] (Q : MachineData → VecHdr → List Region → Prop) (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR)
    (hSeg : ∀ V w, SameOutside m.dmem w InTopo →
      ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      ∃ hk wb lq ops, Q { m with dmem := w } hk wb ∧
        EntrySeg (onceCall V rt S σ (HeldMem σ H) program { m with dmem := w })
          (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk lq ops)
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt S σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) S) (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : ∀ Sh, OnceLib (plainRt rt Sh) S)
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w })) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (hk : VecHdr) (wb : List Region),
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x
          program bl seg { m with dmem := w } ∧
        TopologyAt T w ∧ T < 2 ^ 64 ∧ SameOutside m.dmem w InTopo ∧
        Q { m with dmem := w } hk wb ∧
        EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        AtCalls k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program
            { m with dmem := w }) (program.decoded.compiled program.decoded.hints)
          program.decoded.witness wb x.prog x.input.word0 x.input.word1 seg st) ⟨m, Host.addrOf k⟩ :=
  calls_of_entry_at Q hpl h hsp hv hO hP hN hSeg hmf hnm (hset.atMem _) hcs hst hD hX hXO hI hfmt hnew htls L hte henv

#guard_axioms onceStop_ok
#guard_axioms hintIn_same
#guard_axioms calls_of_shared
#guard_axioms dispatch_of_entry
#guard_axioms calls_of_entry

end

end ProverX64V3Clmul.Execute.ExecOnce
