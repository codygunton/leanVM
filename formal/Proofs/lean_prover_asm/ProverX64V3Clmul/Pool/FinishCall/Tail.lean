module

public import ProverX64V3Clmul.Pool.FinishCall.Parts
public import ProverX64V3Clmul.Trace.Append.Caller
public import ProverX64V3Clmul.Trace.Append.Between
public import ProverX64V3Clmul.Trace.Append.Contract

/-!
# `finish`'s tail in `segments::run` (x86-64)

From `RowSet::append`'s call site (`L747`, `4663`) to `L752` (`4679`): `RowSet::append(rows, parts,
L)` (`[R+992]`, RBX, `[R+16]`), then `free(parts)` unless there is no output (`[R+24] = [R+104]`),
then `free(buffer)` (`[R+536]`) unless its capacity (`[R+528]`) is `0`.

`TailPre`: the state at the call site. `RowSet::append`'s precondition is the caller's
(`AppendCallPre`): `TailPre.call` gives it at the call, with the caller's values `G`, together with
what the frees need from the append: it writes none of the frame and the stack (`AppW`), and keeps
the parts' and the buffer's blocks live (`KeepBlk`). `TailPost`: the call's state, the append's
postcondition, the runtime's frame (`KeccakGkr.Frame`) from the call site: memory changes only on
the stack, in the runtime's memory, in `AppW` and in the blocks freed.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (CallG AppendCallPre AppW RowSetAppendPost RowSetAppendSpec append_call_pre InLive)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval)

@[expose] public section

section
variable [Kraken.Labels]

/-- **At `RowSet::append`'s call site** (`4663`), the frame at `R` (RSP), the runtime at `σ`, the
stack of `T` bytes below RSP; `L` outputs, their base `base`, the parts at `pp` (RBX), the `RowSet`
`rows`; the buffer at `bp` of `nb` bytes, its capacity `bc`. -/
structure TailPre (rt : Runtime) (T Sap Sw Sd Sf : Nat) (tbk R rows base pp bp : BitVec 64)
    (σ : RtState) (L bc nb : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  df : m.df = false
  rbx : reg m .rbx = pp
  tLo : T ≤ R.toNat
  rHi : R.toNat + 2448 ≤ 2 ^ 64
  sap : Sap + 232 ≤ T
  sf : Sf + 8 ≤ T
  pre : RtPre rt T σ m
  frame : ∀ i < 2448, (m.dmem.get? (R + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (R + BitVec.ofNat 64 i) ∧
    ¬ InLive σ (R + BitVec.ofNat 64 i)
  stackLive : ∀ q, scratchRet m T q → ¬ InLive σ q
  frameGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (R - 8#64) 2456 (gotAddr l + BitVec.ofNat 64 i)
  wRows : WordAt m.dmem (R + BitVec.ofNat 64 992) 8 rows.toNat
  wL : WordAt m.dmem (R + BitVec.ofNat 64 16) 8 L
  wBase : WordAt m.dmem (R + BitVec.ofNat 64 24) 8 base.toNat
  wEnd : WordAt m.dmem (R + BitVec.ofNat 64 104) 8 (base + BitVec.ofNat 64 (584 * L)).toNat
  L55 : L < 2 ^ 55
  wCap : WordAt m.dmem (R + BitVec.ofNat 64 528) 8 bc
  wBuf : WordAt m.dmem (R + BitVec.ofNat 64 536) 8 bp.toNat
  partsLive : L ≠ 0 → (pp, 24 * L) ∈ σ.live
  bufLive : bc ≠ 0 → (bp, nb) ∈ σ.live
  ne : L ≠ 0 → bc ≠ 0 → (pp, 24 * L) ≠ (bp, nb)
  call : ∀ m1 : MachineData, reg m1 .rsp = R - 8#64 → reg m1 .rdi = rows → reg m1 .rsi = pp →
    reg m1 .rdx = BitVec.ofNat 64 L → m1.df = false → Kept m.dmem m1.dmem →
    SameOutside m.dmem m1.dmem (InRange (R - 8#64) 8) →
    ∃ G : CallG, G.tbk = tbk ∧ G.σ = σ ∧ AppendCallPre rt Sap Sw Sd G m1 ∧
      (∀ q, scratchRet m T q ∨ InRange R 2448 q → ¬ AppW (G.ghost m1.dmem) m1 q) ∧
      (L ≠ 0 → (G.ghost m1.dmem).KeepBlk (pp, 24 * L)) ∧ (bc ≠ 0 → (G.ghost m1.dmem).KeepBlk (bp, nb))

/-- What the frees give the runtime back. -/
def Freed (pp bp : BitVec 64) (L bc nb : Nat) (q : BitVec 64) : Prop :=
  (L ≠ 0 ∧ InRange pp (24 * L) q) ∨ (bc ≠ 0 ∧ InRange bp nb q)

/-- **At `L752`** from the call site `m`: RSP the frame, the direction flag clear, the frame's
words from `8` kept; the append's call `m1` (the call site with the return address) with the
caller's values `G`, its return `m2`; the runtime's frame from `m`: memory changed only on the
stack, in the runtime's memory, in what the append writes (`AppW`) and in the blocks freed; the
blocks the append keeps live, but the freed, live. -/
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
      ∀ b ∈ σ.live, (G.ghost m1.dmem).KeepBlk b → b ≠ (pp, 24 * L) → b ≠ (bp, nb) → b ∈ σ'.live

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
    rintro st2 hpc2 hrsp2 ⟨⟨σy, hpost⟩, hdf2⟩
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

end

end ProverX64V3Clmul.Pool.FinishCall
