module

public import ProverAsm.Whir.Open.Target.Rings
public import ProverAsm.Whir.Open.Blocks.Spec
public import ProverAsm.Whir.Open.Claims.Spec
public import ProverAsm.Whir.Open.RingTerms.Last
import ProverAsm.Heavy

/-!
# The opening from its entry to its terms (x86-64)

`rings_terms`: from directive 2271 (`AtRings`) to 3438 (`AtRingTerms`), or a stop of the opening's stage. `entry_terms`: the same from the entry. `BuildFns`: the functions that this part calls, by their contracts or their code.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open Statement.TranscriptTier (duplexStack DuplexSpec)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **What the build of the terms calls.** `Sr`: the stack of the callees but of `BitFold::new`, which has its own besides; `Sd`: that of a drained job. -/
structure BuildFns [Host] (rt : Runtime) (ke Sr Sd S : Nat) (tb cell : BitVec 64) (sc : Scratches) : Prop where
  loop : Claims.LoopFns rt ke Sr
  memset : MemsetSpec rt Sr
  growRanges : GrowOneAbortFor ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel 16 8 rt Sr
  fold : ∃ kb, Placed ProverX64V3Clmul.Field.BitFoldNew.code kb
  blocks : ∃ kq, Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code kq
  tls : TlsGetAddrSpec rt Sr tb
  plt : PltJmp "__tls_get_addr"
  bcmp : BcmpSpecDf Sr
  drain : DrainSpecMachine rt Sd cell sc.off
  budget : ProverX64V3Clmul.Whir.EqualBlocks.frame + rt.budget ≤ Sd
  drainSize : Sd + drainFrame + 8 + openFrame ≤ S
  foldSize : ProverX64V3Clmul.BitFold.newStack Sr + (openFrame + 8) ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k ke : Nat}
  {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite}

/-- **The terms are built**, from directive 2271 to 3438. -/
theorem rings_terms (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hf : BuildFns rt ke Sr Sd S tb cell sc) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtRings rt S σ T pool wp tb cell sc a m0 σ' own st.data e pt pw ct cw)
    (hpc : st.pc = Host.addrOf (k + 2271)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3438) ∧ ∃ σ2 own2 l2, AtRingTerms rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data l2 e pt pw ct cw)) st := by
  have hSr : Sr + (openFrame + 8) ≤ S := by
    have h1 := hf.foldSize
    have : ProverX64V3Clmul.BitFold.newStack Sr = 6560 + Sr := rfl
    omega
  obtain ⟨kb, hkb⟩ := hf.fold
  obtain ⟨kq, hkq⟩ := hf.blocks
  refine (eventually_reaches (Blocks.blocks_open (calls := calls) E hkq hf.loop.malloc hf.tls hf.plt hf.bcmp hSr hf.drain hf.budget hf.drainSize h hpc hr)).bind fun z ⟨hz, r1⟩ ↦ ?_
  rcases hz with hz | ⟨c1, σ1, own1, l1, h1⟩
  · exact .done _ (.inl hz)
  refine (Claims.claims_loop (calls := calls) E hf.loop hSr hn h1 c1 (hr.trans r1)).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r2, c2, σ2, own2, h2⟩
  · exact .done _ (.inl hz)
  refine (Active.active_all (calls := calls) E hf.loop.malloc hf.loop.free hf.growRanges hSr hn h2 c2 r2).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r3, c3, σ3, own3, h3⟩
  · exact .done _ (.inl hz)
  exact (RingTerms.ring_all (calls := calls) E hkb hf.loop.malloc hf.memset hf.loop.memcpy hf.loop.free hf.loop.extend hf.loop.growPatterns hf.foldSize hn h3 c3 r3).mono fun z hz ↦ hz.imp_right fun ⟨r, c, σ4, own4, h⟩ ↦ ⟨r, c, σ4, own4, l1, h⟩

/-- **The opening from its entry to its terms**, at directive 3438, or a stop of its stage. Its conditions are not shown together: no state that has them all, `OpenImage` among them, is given. -/
theorem entry_terms (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (hPow : PowersSpec rt Sr)
    (hsp : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) (hf : BuildFns rt ke Sr Sd S tb cell sc) (calls : List LibSite) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ z ∨
      (Reaches ⟨m0, Host.addrOf k⟩ z ∧ z.pc = Host.addrOf (k + 3438) ∧ ∃ σ' own e pt pw ct cw l, AtRingTerms rt S σ T pool wp tb cell sc a m0 σ' own z.data l e pt pw ct cw)) ⟨m0, Host.addrOf k⟩ := by
  have h1 := hf.foldSize
  have h2 : ProverX64V3Clmul.BitFold.newStack Sr = 6560 + Sr := rfl
  refine (eventually_reaches (Target.entry_rings hp hE hI htb hn hc (by omega) hDS hDup hPow hsp calls)).bind fun z ⟨hz, r1⟩ ↦ ?_
  rcases hz with ⟨c1, σ1, own1, e, pt, pw, ct, cw, h1⟩ | hz
  · exact (rings_terms ⟨hE, hI, htb, hp, by omega⟩ hf hn h1 c1 r1).mono fun z hz ↦ hz.imp_right fun ⟨r, c, σ2, own2, l, h⟩ ↦ ⟨r, c, σ2, own2, e, pt, pw, ct, cw, l, h⟩
  · exact .done _ (.inl hz)

end

#guard_axioms rings_terms
#guard_axioms entry_terms

end ProverAsm.Whir.Open
