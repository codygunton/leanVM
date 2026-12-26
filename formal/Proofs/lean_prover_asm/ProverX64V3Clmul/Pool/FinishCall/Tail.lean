module

public import ProverX64V3Clmul.Pool.FinishCall.Parts
public import ProverX64V3Clmul.Trace.Append.Caller
public import ProverX64V3Clmul.Trace.Append.Between
public import ProverX64V3Clmul.Trace.Append.Contract
public import ProverX64V3Clmul.Trace.Append.RowsStep

/-!
# `finish`'s tail in `segments::run` (x86-64)

From `RowSet::append`'s call site (`L747`, `4663`) to `L752` (`4679`): `RowSet::append(rows, parts,
L)` (`[R+992]`, RBX, `[R+16]`), then `free(parts)` unless there is no output (`[R+24] = [R+104]`),
then `free(buffer)` (`[R+536]`) unless its capacity (`[R+528]`) is `0`.

`TailPre`: the state at the call site. `RowSet::append`'s precondition is the caller's
(`AppendCallPre`): `TailPre.call` gives it at the call, with the caller's values `G`, together with
what the frees need from the append: it writes none of the frame and the stack (`AppW`), and keeps
the parts' and the buffer's blocks live (`KeepBlk`), which hold none of the `RowSet`'s bytes
(`TG.Wr`). `TailPost`: the call's state, the append's postcondition, the runtime's frame
(`KeccakGkr.Frame`) from the call site: memory changes only on the stack, in the runtime's memory, in
`AppW` and in the blocks freed; and the rows appended (`Appended`), after the frees.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (CallG AppendCallPre AppW RowSetAppendPost RowSetAppendSpec append_call_pre
  Appended Tbl)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval)

@[expose] public section

section
variable [Kraken.Labels]

/-- What the frees give the runtime back. -/
def Freed (pp bp : BitVec 64) (L bc nb : Nat) (q : BitVec 64) : Prop :=
  (L ≠ 0 ∧ InRange pp (24 * L) q) ∨ (bc ≠ 0 ∧ InRange bp nb q)

/-- **`RowSet::append`'s precondition from the call site** `m`: at the call `m1` (the call site with
the return address, RDI `rows`, RSI the parts, RDX `L`) the caller's values `G` with `AppendCallPre`,
its thread's block `tbk`, `WORKER_ID` at `cell`, `SCRATCH` at the `@DTPOFF` `off`; the
append writes neither the stack nor the frame, and keeps the parts' and the buffer's blocks live, which
hold none of the `RowSet`'s bytes. -/
def AppCall (rt : Runtime) (T Sap Sw Sd : Nat) (tbk cell : BitVec 64) (off : Nat)
    (R rows pp bp : BitVec 64) (σ : RtState) (L bc nb : Nat) (m : MachineData) : Prop :=
  ∀ m1 : MachineData, reg m1 .rsp = R - 8#64 → reg m1 .rdi = rows → reg m1 .rsi = pp →
    reg m1 .rdx = BitVec.ofNat 64 L → m1.df = false → Kept m.dmem m1.dmem →
    SameOutside m.dmem m1.dmem (InRange (R - 8#64) 8) →
    ∃ G : CallG, G.tbk = tbk ∧ G.cell = cell ∧ G.off = off ∧ G.σ = σ ∧
      AppendCallPre rt Sap Sw Sd G m1 ∧
      (∀ q, scratchRet m T q ∨ InRange R 2448 q → ¬ AppW (G.ghost m1.dmem) m1 q) ∧
      (L ≠ 0 → (G.ghost m1.dmem).KeepBlk (pp, 24 * L)) ∧ (bc ≠ 0 → (G.ghost m1.dmem).KeepBlk (bp, nb)) ∧
      ∀ q, Freed pp bp L bc nb q → ∀ t : Tbl, ¬ ((G.ghost m1.dmem).g t).Wr t G.sf q

/-- **At `RowSet::append`'s call site** (`4663`), the frame at `R` (RSP), the runtime at `σ`, the
stack of `T` bytes below RSP; `L` outputs, their base `base`, the parts at `pp` (RBX), the `RowSet`
`rows`; the buffer at `bp` of `nb` bytes, its capacity `bc`. -/
structure TailPre (rt : Runtime) (T Sap Sw Sd Sf : Nat) (tbk cell : BitVec 64) (off : Nat)
    (R rows base pp bp : BitVec 64) (σ : RtState) (L bc nb : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  df : m.df = false
  rbx : reg m .rbx = pp
  tLo : T ≤ R.toNat
  rHi : R.toNat + 2448 ≤ 2 ^ 64
  sap : Sap + 232 ≤ T
  sf : Sf + 8 ≤ T
  pre : RtPre rt T σ m
  frame : ∀ i < 2448, (m.dmem.get? (R + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (R + BitVec.ofNat 64 i)
  partsOff : L ≠ 0 → ∀ q, InRange pp (24 * L) q → ¬ scratchRet m T q ∧ ¬ InRange R 2448 q
  bufOff : bc ≠ 0 → ∀ q, InRange bp nb q → ¬ InRange R 2448 q
  frameGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (R - 8#64) 2456 (gotAddr l + BitVec.ofNat 64 i)
  wRows : WordAt m.dmem (R + BitVec.ofNat 64 992) 8 rows.toNat
  wL : WordAt m.dmem (R + BitVec.ofNat 64 16) 8 L
  wBase : WordAt m.dmem (R + BitVec.ofNat 64 24) 8 base.toNat
  wEnd : WordAt m.dmem (R + BitVec.ofNat 64 104) 8 (base + BitVec.ofNat 64 (584 * L)).toNat
  L55 : L < 2 ^ 55
  endNw : base.toNat + 584 * L < 2 ^ 64
  wCap : WordAt m.dmem (R + BitVec.ofNat 64 528) 8 bc
  wBuf : WordAt m.dmem (R + BitVec.ofNat 64 536) 8 bp.toNat
  partsLive : L ≠ 0 → (pp, 24 * L) ∈ σ.live
  bufLive : bc ≠ 0 → (bp, nb) ∈ σ.live
  ne : L ≠ 0 → bc ≠ 0 → (pp, 24 * L) ≠ (bp, nb)
  call : AppCall rt T Sap Sw Sd tbk cell off R rows pp bp σ L bc nb m

/-- **At `L752`** from the call site `m`: RSP the frame, the direction flag clear, the frame's
words from `8` kept; the append's call `m1` (the call site with the return address) with the
caller's values `G`, its return `m2`; the runtime's frame from `m`: memory changed only on the
stack, in the runtime's memory, in what the append writes (`AppW`) and in the blocks freed; the
blocks the append keeps live, but the freed, live; a block live since made of bytes the runtime may own
(`FreshN`); the rows appended (`Appended`), all six tables. -/
def TailPost (rt : Runtime) (T Sap Sw Sd : Nat) (tbk R pp bp : BitVec 64) (σ : RtState)
    (L bc nb : Nat) (m m' : MachineData) : Prop :=
  reg m' .rsp = R ∧ m'.df = false ∧
    (∀ i, 8 ≤ i → i < 2448 → m'.dmem.get? (R + BitVec.ofNat 64 i) = m.dmem.get? (R + BitVec.ofNat 64 i)) ∧
    ∃ (G : CallG) (m1 m2 : MachineData) (σ' : RtState), G.tbk = tbk ∧ G.σ = σ ∧
      AppendCallPre rt Sap Sw Sd G m1 ∧ Kept m.dmem m1.dmem ∧
      SameOutside m.dmem m1.dmem (InRange (R - 8#64) 8) ∧
      RowSetAppendPost rt Sap (G.ghost m1.dmem) m1 m2 ∧
      KeccakGkr.Frame rt σ σ' (scratchRet m T)
        (fun q ↦ AppW (G.ghost m1.dmem) m1 q ∨ Freed pp bp L bc nb q) m m' ∧
      (∀ b ∈ σ.live, (G.ghost m1.dmem).KeepBlk b → b ≠ (pp, 24 * L) → b ≠ (bp, nb) → b ∈ σ'.live) ∧
      (∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
        (G.ghost m1.dmem).FreshN (Tbl.kec.idx + 1) m1 q) ∧
      Appended Sap (Tbl.kec.idx + 1) (G.ghost m1.dmem) m1 σ' m'.dmem

end

/-! ## The frees -/

section
variable [Kraken.Labels]

/-- The frees' walks' environment: the frame, `free`'s GOT slot (read-only). -/
abbrev fEnv (R : BitVec 64) (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(R - 8#64, 2456), (gotAddr "free", 8)] (fun _ ↦ 0) ret with roRegions := [1] }

theorem fEnv_word {R : BitVec 64} {m : MachineData} {ret : BitVec 64} {o v : Nat}
    (h : WordAt m.dmem (R + BitVec.ofNat 64 o) 8 v) :
    (Sym.load 0 (o + 8) 8).eval (fEnv R m ret) = BitVec.ofNat 64 v :=
  load_eval (by show WordAt m.dmem (R - 8#64 + BitVec.ofNat 64 (o + 8)) 8 v; rw [fr_add]; exact h)

end

section
variable [Host] {k : Nat} {rt : Runtime}

/-- **A `free` or none** (`4669` or `4674`): the walk `w` from `pc0` tests `c`, true to `pc1`, false
to `free(rdi)` returning to `pc1`. With `P` (`c` true) nothing changes; else the block `(b, n)`,
live and off the stack and the frame, is given back. -/
theorem free_or_skip (hp : Placed code k) {T Sf : Nat} (hfree : FreeSpec rt Sf) {pc0 pc1 : Nat}
    {c : SBool} {rdiS : Sym} {S0 S1 : SState}
    (hw : run code tjt tailCuts pc0 tailFS =
      some [⟨[(c, true)], S0, .at pc1⟩, ⟨[(c, false)], S1, .call "free" pc1⟩])
    (h0 : S0.reg .rsp = some (.ptr 0 8) ∧ S0.mem = [])
    (h1 : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some rdiS ∧ S1.mem = [⟨0, 0, 8, .retAddr⟩])
    {R : BitVec 64} (hT : T ≤ R.toNat) (hR : R.toNat + 2448 ≤ 2 ^ 64) (hsf : Sf + 8 ≤ T)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (R - 8#64) 2456 (gotAddr l + BitVec.ofNat 64 i))
    {σx : RtState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + pc0))
    (hrsp : reg st.data .rsp = R) (hdf : st.data.df = false) (hpre : RtPre rt T σx st.data)
    (hfm : ∀ i < 2456, (st.data.dmem.get? (R - 8#64 + BitVec.ofNat 64 i)).isSome)
    {P : Prop} [Decidable P] (hc : c.eval (fEnv R st.data (Host.addrOf (k + pc1)).toBitVec) = decide P)
    {b : BitVec 64} {n : Nat} (hb : rdiS.eval (fEnv R st.data (Host.addrOf (k + pc1)).toBitVec) = b)
    (hlive : ¬ P → (b, n) ∈ σx.live)
    {Q : MachineState → Prop}
    (cont : ∀ st' σy, st'.pc = Host.addrOf (k + pc1) → reg st'.data .rsp = R → st'.data.df = false →
      KeccakGkr.Frame rt σx σy (scratchRet st.data T) (fun q ↦ ¬ P ∧ InRange b n q) st.data st'.data →
      σy.live = (if P then σx.live else σx.live.erase (b, n)) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have h8 : 8 ≤ R.toNat := by omega
  have hrspT : (rspOf st.data).toNat = R.toNat := by rw [show rspOf st.data = R from hrsp]
  have hgs := hpre.2.2.2.2.1
  have hgf := hgs.1 "free" (by simp [runtimeSyms])
  let env := fEnv R st.data (Host.addrOf (k + pc1)).toBitVec
  have hfnw : NoWrap (R - 8#64) 2456 := by
    unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le h8]; omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, hfnw⟩, ⟨fun i hi ↦ (hgf.1.1 i hi), hgf.2.1⟩, trivial⟩ ?_
    have a01 : Apart (R - 8#64) 2456 (gotAddr "free") 8 :=
      ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi ↦
        hgot "free" (by simp [runtimeSyms]) i hi
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at this
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 by omega) with rfl
    cases h2
    exact a01
  have hm0 : Match env tailFS st.data := by
    have hm1 := match_ofMachine_ro (m := st.data) (regions := [(R - 8#64, 2456), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + pc1)).toBitVec) (ro := [1]) (sregions := [2456, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [(.label "free@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · exact hm1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
        exact (congrArg (fun j ↦ st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j)) (Nat.zero_add i)).trans
          (ProverX64V3Clmul.Trace.Append.got_bytes hgs i hi)
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    · show (Kraken.Labels.label! "free@GOTPCREL").toBitVec = gotAddr "free" + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      rfl
  refine walk_then hp hw hwf ⟨trivial, by walk_ret, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- `c`: no `free`.
    rintro st' ⟨hm', ⟨hc', -⟩, hpc'⟩
    have hP : P := of_decide_eq_true (hc.symm.trans hc')
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf h0.2
    refine cont st' σx hpc' ((hm'.regs .rsp _ h0.1).trans (by
        show R - 8#64 + BitVec.ofInt 64 8 = R
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]))
      (hm'.df.trans hdf) ((KeccakGkr.Frame.refl hpre).congr hd) (by simp [hP])
  · -- `free(rdi)`.
    rintro st1 ⟨hm1, ⟨hc', -⟩, hpc1⟩
    have hP : ¬ P := of_decide_eq_false (hc.symm.trans hc')
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
    have hrsp1 : rspOf st1.data = R - 8#64 := (hm1.regs .rsp _ h1.1).trans (BitVec.add_zero _)
    have hso1 : SameOutside st.data.dmem st1.data.dmem (InRange (R - 8#64) 8) := fun q hq ↦
      hm1.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb', e1, e2⟩ ↦ by
        rw [h1.2.2, List.mem_singleton] at hw'
        subst hw'
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le h8]; omega)).mpr
          ⟨by omega, by omega⟩)
    have hret : ∀ q, InRange (R - 8#64) 8 q → scratchRet st.data T q := fun q hq ↦ by
      rw [KeccakGkr.scratchRet_iff (by omega) (by omega), hrspT]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le h8]; omega),
        KeccakGkr.toNat_sub_of_le h8] at hq
      omega
    have hf01 := KeccakGkr.Frame.of_writes (σ := σx) hpre hk1 hso1 hret
    have hpre1 : RtPre rt Sf σx st1.data := by
      refine ProverX64V3Clmul.Trace.Append.RtPre.of_frame' hpre hf01 (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega)
        (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega) (fun q hq ↦ ?_) fun q hq ↦ hq.elim
      rw [KeccakGkr.scratchRet_iff (by omega) (by omega), hrspT]
      rw [KeccakGkr.scratchRet_iff (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega)
        (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega), hrsp1, KeccakGkr.toNat_sub_of_le h8] at hq
      omega
    have hrdi : reg st1.data .rdi = b := (hm1.regs .rdi _ h1.2.1).trans hb
    have hl1 : (reg st1.data .rdi, n) ∈ σx.live := by rw [hrdi]; exact hlive hP
    have hlm := hpre1.2.2.1.2.2 _ hl1
    refine call_leaf (env := env) hpc1 (hfree σx n) ⟨⟨hpre1, .inr ⟨hl1, hlm.1, hlm.2.1⟩⟩, hm1.df.trans hdf⟩ ?_
    rintro st2 hpc2 hrsp2 ⟨⟨σy, hpost, -⟩, hdf2⟩
    rw [hrdi] at hpost
    rcases hpost with ⟨h0', -⟩ | ⟨-, hrp, hl⟩
    · exact absurd h0' (by have := hlm.2.2.1; rwa [hrdi] at this)
    have hf12 := KeccakGkr.Frame.of_post hrp
    refine cont st2 σy hpc2 ?_ hdf2 ((hf01.trans hf12).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (by simp [hP, hl])
    · show rspOf st2.data = R
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    · rcases hq with hq | hq
      · exact hret q hq
      · rw [KeccakGkr.scratchRet_iff (by omega) (by omega), hrspT]
        rw [KeccakGkr.scratch_iff (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega), hrsp1,
          KeccakGkr.toNat_sub_of_le h8] at hq
        omega
    · rcases hq with hq | hq
      · exact hq.elim
      · exact ⟨hP, hq⟩

end


/-! ## The tail -/

section
variable [Host] {k : Nat} {rt : Runtime}

omit [Host] in
theorem tail_frame_mapped [Kraken.Labels] {T Sap Sw Sd Sf off : Nat}
    {tbk cell R rows base pp bp : BitVec 64} {σ : RtState} {L bc nb : Nat} {m : MachineData}
    (h : TailPre rt T Sap Sw Sd Sf tbk cell off R rows base pp bp σ L bc nb m) :
    ∀ i < 2456, (m.dmem.get? (R - 8#64 + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hT := h.tLo
  have hR := h.rHi
  have hsap := h.sap
  have hsrsp : rspOf m = R := h.rsp
  rcases (show i < 8 ∨ 8 ≤ i by omega) with hi8 | hi8
  · have := h.pre.1.2.2 (T - 8 + i) (by omega)
    rwa [hsrsp, show R - BitVec.ofNat 64 T + BitVec.ofNat 64 (T - 8 + i) = R - 8#64 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le hT]; omega), KeccakGkr.toNat_sub_of_le hT,
        KeccakGkr.toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
        KeccakGkr.toNat_sub_of_le (by omega)]
      omega] at this
  · rw [show i = (i - 8) + 8 by omega, fr_add]
    exact (h.frame (i - 8) (by omega)).1

omit [Host] in
/-- A frame word from `8` is kept by a runtime frame on the stack that gives nothing of the frame. -/
theorem tail_frame_keep [Kraken.Labels] {T : Nat} {R : BitVec 64} {σ σx : RtState} {Gx : BitVec 64 → Prop}
    {m mx : MachineData} (hrsp : rspOf m = R) (hT : T ≤ R.toNat) (hR : R.toNat + 2448 ≤ 2 ^ 64)
    (hfr : ∀ i < 2448, (m.dmem.get? (R + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (R + BitVec.ofNat 64 i))
    (hf : KeccakGkr.Frame rt σ σx (scratchRet m T) Gx m mx)
    (hG : ∀ q, InRange R 2448 q → ¬ Gx q) :
    ∀ i, 8 ≤ i → i < 2448 → mx.dmem.get? (R + BitVec.ofNat 64 i) = m.dmem.get? (R + BitVec.ofNat 64 i) :=
  fun i h8 hi ↦ hf.get_eq (hfr i hi).2 (fun hs ↦ by
      rw [KeccakGkr.scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp,
        KeccakGkr.toNat_add_of_lt (by omega)] at hs
      omega) (hG _ (inRange_add (by omega) hi)) (hfr i hi).1

omit [Host] in
theorem tail_word [Kraken.Labels] {R : BitVec 64} {m mx : MachineData}
    (hk : ∀ i, 8 ≤ i → i < 2448 → mx.dmem.get? (R + BitVec.ofNat 64 i) = m.dmem.get? (R + BitVec.ofNat 64 i))
    {o v : Nat} (ho : 8 ≤ o) (ho' : o + 8 ≤ 2448) (hw : WordAt m.dmem (R + BitVec.ofNat 64 o) 8 v) :
    WordAt mx.dmem (R + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact hk _ (by omega) (by omega)

/-- **`finish`'s tail** (`4663` to `L752`, `4679`): `RowSet::append` from its caller's
precondition, then the two `free`s. -/
theorem tail_spec (hp : Placed code k) {T Sap Sw Sd Sf off : Nat}
    {tbk cell R rows base pp bp : BitVec 64} {σ : RtState} {L bc nb : Nat}
    (happ : RowSetAppendSpec rt Sap Sw Sd tbk cell off) (hfree : FreeSpec rt Sf)
    {st : MachineState} (h : TailPre rt T Sap Sw Sd Sf tbk cell off R rows base pp bp σ L bc nb st.data)
    (hpc : st.pc = Host.addrOf (k + 4663)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 4679) ∧
      TailPost rt T Sap Sw Sd tbk R pp bp σ L bc nb st.data st'.data)) st := by
  have hT := h.tLo
  have hR := h.rHi
  have hsap := h.sap
  have hsf := h.sf
  have hL := h.L55
  have hend := h.endNw
  have h8 : 8 ≤ R.toNat := by omega
  have hsrsp : rspOf st.data = R := h.rsp
  have hfm := tail_frame_mapped h
  let env : Env := renv R st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 4669)).toBitVec
  have hfnw : NoWrap (R - 8#64) 2456 := by
    unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le h8]; omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfnw⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' := (List.getElem?_eq_some_iff.mp h1).1
    have h2' := (List.getElem?_eq_some_iff.mp h2).1
    simp [env] at h1' h2'
    omega
  have hm : Match env scanFr st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hsrsp, trivial⟩ trivial trivial trivial
  obtain ⟨hsp0, hdi0, hsi0, hdx0, hmem0, hk0⟩ := tC_S
  refine walk_then hp tC_eq hwf (by walk_ret) hpc hm ⟨?_, trivial⟩
  rintro st1 ⟨hm1, -, hpc1⟩
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hrsp1 : rspOf st1.data = R - 8#64 := (hm1.regs .rsp _ hsp0).trans (BitVec.add_zero _)
  have hso1 : SameOutside st.data.dmem st1.data.dmem (InRange (R - 8#64) 8) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, e1, e2⟩ ↦ by
      rw [hmem0, List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le h8]; omega)).mpr
        ⟨by omega, by omega⟩)
  have hret : ∀ q, InRange (R - 8#64) 8 q → scratchRet st.data T q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hsrsp]; omega) (by rw [hsrsp]; omega), hsrsp]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le h8]; omega),
      KeccakGkr.toNat_sub_of_le h8] at hq
    omega
  have hrdi : reg st1.data .rdi = rows := by
    refine (hm1.regs .rdi _ hdi0).trans ?_
    show (Sym.load 0 (992 + 8) 8).eval env = _
    rw [renv_word h.wRows, ProverX64V3Clmul.Trace.ofNat_toNat']
  have hrbx1 : reg st1.data .rbx = pp :=
    (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk0 (by simp)).trans h.rbx
  have hrsi : reg st1.data .rsi = pp := (hm1.regs .rsi _ hsi0).trans h.rbx
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 L := by
    refine (hm1.regs .rdx _ hdx0).trans ?_
    show (Sym.load 0 (16 + 8) 8).eval env = _
    exact renv_word h.wL
  have hdf1 : st1.data.df = false := hm1.df.trans h.df
  obtain ⟨G, hGt, hGc, hGo, hGσ, hcp, happW, hkP, hkB, hfO⟩ :=
    h.call st1.data hrsp1 hrdi hrsi hrdx hdf1 hk01 hso1
  refine call_leafS (env := env) (l := rowSetAppendL) hpc1 (happ (G.ghost st1.data.dmem) hGt hGc hGo)
    (append_call_pre hcp) ?_ fun st' hs' ↦ .done _ (.inl hs')
  rintro st2 hpc2 hrsp2 hpost
  obtain ⟨hsv2, hdf2, σ', lines', hrp, hfr', hscr', hkeep, hnewL, happd⟩ := hpost
  have hrp' : RtPost rt (Sap + 224) σ σ' (AppW (G.ghost st1.data.dmem) st1.data) st1.data st2.data := by
    rw [← hGσ]; exact hrp
  have hrsp2' : rspOf st2.data = R := by rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hf01 := KeccakGkr.Frame.of_writes (σ := σ) h.pre hk01 hso1 hret
  have hf02 : KeccakGkr.Frame rt σ σ' (scratchRet st.data T) (AppW (G.ghost st1.data.dmem) st1.data)
      st.data st2.data := by
    refine (hf01.trans (KeccakGkr.Frame.of_post hrp')).mono (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with hq | hq
      · exact hret q hq
      · rw [KeccakGkr.scratchRet_iff (by rw [hsrsp]; omega) (by rw [hsrsp]; omega), hsrsp]
        rw [KeccakGkr.scratch_iff (by rw [hrsp1, KeccakGkr.toNat_sub_of_le h8]; omega), hrsp1,
          KeccakGkr.toNat_sub_of_le h8] at hq
        omega
    · rcases hq with hq | hq
      · exact hq.elim
      · exact hq
  have hsr2 : ∀ q, scratchRet st2.data T q → scratchRet st.data T q := fun q hq ↦ by
    unfold scratchRet at *; rwa [hrsp2', ← hsrsp] at hq
  have hpre2 : RtPre rt T σ' st2.data :=
    ProverX64V3Clmul.Trace.Append.RtPre.of_frame' h.pre hf02 (by rw [hrsp2']; omega)
      (by rw [hrsp2']; omega) hsr2 fun q hq hs ↦ happW q (.inl hs) hq
  have hfr : ∀ i < 2448, (st.data.dmem.get? (R + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (R + BitVec.ofNat 64 i) :=
    h.frame
  have hkeep2 := tail_frame_keep hsrsp hT hR hfr hf02 fun q hq ↦ happW q (.inr hq)
  have hrbx2 : reg st2.data .rbx = pp := (hsv2.1 .rbx rfl).trans hrbx1
  -- The parts' block, the buffer's: live after the append, apart from the stack.
  have hpl : L ≠ 0 → (pp, 24 * L) ∈ σ'.live := fun hL0 ↦
    hkeep _ (by rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]; exact h.partsLive hL0) (hkP hL0)
  have hbl : bc ≠ 0 → (bp, nb) ∈ σ'.live := fun hb0 ↦
    hkeep _ (by rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]; exact h.bufLive hb0) (hkB hb0)
  have hoffP : ∀ q, (L ≠ 0 ∧ InRange pp (24 * L) q) → ¬ scratchRet st.data T q := fun q ⟨hL0, hq⟩ hs ↦
    (h.partsOff hL0 q hq).1 hs
  have hoffF : ∀ q, InRange R 2448 q → ¬ Freed pp bp L bc nb q := by
    intro q hq hf
    rcases hf with ⟨hL0, hq'⟩ | ⟨hb0, hq'⟩
    · exact (h.partsOff hL0 q hq').2 hq
    · exact h.bufOff hb0 q hq' hq
  -- `free(parts)`.
  have hbase2 := tail_word hkeep2 (by decide) (by decide) h.wBase
  have hend2 := tail_word hkeep2 (by decide) (by decide) h.wEnd
  have hfm2 : ∀ i < 2456, (st2.data.dmem.get? (R - 8#64 + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ hf02.1 _ (hfm i hi)
  have hb64 : base.toNat < 2 ^ 64 := base.isLt
  obtain ⟨f0, f1, f2, f3, f4, g0, g1, g2, g3, g4⟩ := tF_S
  refine free_or_skip hp hfree tF1_eq ⟨f0, f1⟩ ⟨f2, f3, f4⟩ hT hR hsf
    h.frameGot (P := L = 0) (b := pp) (n := 24 * L) hpc2 hrsp2' hdf2 hpre2 hfm2 ?_ hrbx2
    (fun hL0 ↦ hpl hL0) ?_
  · show CmpOp.apply .eq .W64 ((Sym.load 0 (24 + 8) 8).eval _) ((Sym.load 0 (104 + 8) 8).eval _) = _
    rw [fEnv_word hbase2, fEnv_word hend2, ProverX64V3Clmul.Trace.eq_apply hb64 (BitVec.isLt _),
      KeccakGkr.toNat_add_of_lt (by omega)]
    by_cases e : L = 0 <;> simp [e]
  intro st3 σb hpc3 hrsp3 hdf3 hf23 hl3
  have hf03 := (hf02.trans hf23).mono (W' := scratchRet st.data T)
    (G' := fun q ↦ AppW (G.ghost st1.data.dmem) st1.data q ∨ (L ≠ 0 ∧ InRange pp (24 * L) q))
    (fun q hq ↦ hq.elim id (hsr2 q)) (fun q hq ↦ hq)
  have hsr3 : ∀ q, scratchRet st3.data T q → scratchRet st.data T q := fun q hq ↦ by
    unfold scratchRet at *; rwa [show rspOf st3.data = R from hrsp3, ← hsrsp] at hq
  have hpre3 : RtPre rt T σb st3.data :=
    ProverX64V3Clmul.Trace.Append.RtPre.of_frame' h.pre hf03 (by rw [show rspOf st3.data = R from hrsp3]; omega)
      (by rw [show rspOf st3.data = R from hrsp3]; omega) hsr3 fun q hq hs ↦ by
        rcases hq with hq | hq
        · exact happW q (.inl hs) hq
        · exact hoffP q hq hs
  have hkeep3 := tail_frame_keep hsrsp hT hR hfr hf03 fun q hq hg ↦ by
    rcases hg with hg | hg
    · exact happW q (.inr hq) hg
    · exact hoffF q hq (.inl hg)
  have hcap3 := tail_word hkeep3 (by decide) (by decide) h.wCap
  have hbuf3 := tail_word hkeep3 (by decide) (by decide) h.wBuf
  have hbc64 : bc < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt h.wCap
  -- `free(buffer)`.
  refine free_or_skip hp hfree tF2_eq ⟨g0, g1⟩ ⟨g2, g3, g4⟩ hT hR hsf
    h.frameGot (P := bc = 0) (b := bp) (n := nb) hpc3 hrsp3 hdf3 hpre3
    (fun i hi ↦ hf03.1 _ (hfm i hi)) ?_ ?_ ?_ ?_
  · show CmpOp.apply .eq .W64 ((Sym.load 0 (528 + 8) 8).eval _) (BitVec.ofNat 64 0) = _
    rw [fEnv_word hcap3, ProverX64V3Clmul.Trace.eq_apply hbc64 (by decide)]
  · show (Sym.load 0 (536 + 8) 8).eval _ = _
    rw [fEnv_word hbuf3, ProverX64V3Clmul.Trace.ofNat_toNat']
  · intro hb0
    rw [hl3]
    split
    · exact hbl hb0
    · rename_i hL0
      exact (List.mem_erase_of_ne fun e ↦ h.ne hL0 hb0 e.symm).mpr (hbl hb0)
  intro st4 σc hpc4 hrsp4 hdf4 hf34 hl4
  have hf04 := (hf03.trans hf34).mono (W' := scratchRet st.data T)
    (G' := fun q ↦ AppW (G.ghost st1.data.dmem) st1.data q ∨ Freed pp bp L bc nb q)
    (fun q hq ↦ hq.elim id (hsr3 q)) fun q hq ↦ by
      rcases hq with (hq | hq) | ⟨hb0, hq⟩
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨hb0, hq⟩)
  refine .done _ (.inr ⟨hpc4, hrsp4, hdf4, tail_frame_keep hsrsp hT hR hfr hf04 fun q hq hg ↦ ?_,
    G, st1.data, st2.data, σc, hGt, hGσ, hcp, hk01, hso1,
    ⟨hsv2, hdf2, σ', lines', hrp, hfr', hscr', hkeep, hnewL, happd⟩, hf04, fun b hb hkb hbp hbb ↦ ?_,
    fun b hb hn ↦ hnewL b ?_ (by rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]; exact hn), ?_⟩)
  · rcases hg with hg | hg
    · exact happW q (.inr hq) hg
    · exact hoffF q hq hg
  · have h' : b ∈ σ'.live := hkeep b (by rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]; exact hb) hkb
    rw [hl4]
    have h'' : b ∈ σb.live := by
      rw [hl3]; split
      · exact h'
      · exact (List.mem_erase_of_ne hbp).mpr h'
    split
    · exact h''
    · exact (List.mem_erase_of_ne hbb).mpr h''
  · -- A block live after the frees was live before them.
    have hb3 : b ∈ σb.live := by
      rw [hl4] at hb
      split at hb
      · exact hb
      · exact List.mem_of_mem_erase hb
    rw [hl3] at hb3
    split at hb3
    · exact hb3
    · exact List.mem_of_mem_erase hb3
  · -- The rows appended, kept by the frees.
    have hf24 := (hf23.trans hf34).mono (W' := scratchRet st.data T) (G' := Freed pp bp L bc nb)
      (fun q hq ↦ hq.elim (hsr2 q) (hsr3 q)) fun q hq ↦ hq
    refine (append_call_pre hcp).appended_after happd hf24 (fun q hq ↦ ⟨happW q (.inl hq), ?_, ?_⟩)
      (fun q hq ↦ ⟨?_, hfO q hq⟩) (fun b hb hp hnf ↦ ?_) (fun b hb ↦ ?_) (lines := lines') hscr' ?_
    · rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]; exact h.pre.2.2.2.1 q hq
    · refine hk01 q ?_
      have hq' : InRange (R - BitVec.ofNat 64 T) (T + 8) q := by
        unfold scratchRet at hq; rwa [hsrsp] at hq
      have := h.pre.1.2.2 (q - (R - BitVec.ofNat 64 T)).toNat hq'
      rwa [hsrsp, ← ProverX64V3Clmul.Trace.Append.addr_of_sub] at this
    · rw [show (G.ghost st1.data.dmem).σ0 = σ from hGσ]
      rcases hq with ⟨hL0, hq⟩ | ⟨hb0, hq⟩
      · exact ⟨_, h.partsLive hL0, hkP hL0, hq⟩
      · exact ⟨_, h.bufLive hb0, hkB hb0, hq⟩
    · have hne : ∀ {a : BitVec 64} {n : Nat}, (InRange a n b.1 → Freed pp bp L bc nb b.1) → b ≠ (a, n) :=
        fun hx e ↦ hnf (hx (by rw [e] at hp ⊢; simpa [InRange] using hp))
      have h1 : b ∈ σb.live := by
        rw [hl3]; split
        · exact hb
        · exact (List.mem_erase_of_ne (hne fun hin ↦ .inl ⟨‹_›, hin⟩)).mpr hb
      rw [hl4]; split
      · exact h1
      · exact (List.mem_erase_of_ne (hne fun hin ↦ .inr ⟨‹_›, hin⟩)).mpr h1
    · have h1 : b ∈ σb.live := by
        rw [hl4] at hb; split at hb
        · exact hb
        · exact List.mem_of_mem_erase hb
      rw [hl3] at h1; split at h1
      · exact h1
      · exact List.mem_of_mem_erase h1
    · exact fun h2 i hi q hq ↦ (hcp.fixed q (.inr ⟨h2, i, hi, hq⟩)).2.2.1

end

end

end ProverX64V3Clmul.Pool.FinishCall
