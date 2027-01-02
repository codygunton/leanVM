module

public import ProverAsm.Whir.Open.Join
public import ProverAsm.Whir.Open.Table.Rows
public import ProverAsm.Whir.Open.Args.Spec
public import ProverAsm.Whir.Open.Tail.Spec
import ProverAsm.Heavy

/-!
# The opening but for the recursive prover (x86-64)

- `terms_args`: from directive 3438 (`AtRingTerms`) to 3574 (`AtRecArgs`): the table of the basis and the recursive prover's arguments.
- `entry_args`: the same from the entry: the opening calls the recursive prover with the model's basis, or its stage stops.
- `opening_but_rec`: from the entry to the return (`OpenReturned`), over `RecRun`, which is what the run of the recursive prover has to give: it is a premise here, not proved.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverAsm.Model.Transcript (ProverState)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **What the opening needs of the recursive prover's run**, from its call at directive 3574 to 3575: with the arguments that the opening made, it comes back with a transcript `ps` and the result `al` of which `Q` holds, and it leaves what the
return frees (`AtRecBack`); or the opening's stage stops. -/
def RecRun [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (k : Nat) (calls : List LibSite) (Q : ProverState → Nat → Prop) : Prop :=
  ∀ (st : MachineState) (σ' : RtState) (own : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat), Reaches ⟨m0, Host.addrOf k⟩ st → st.pc = Host.addrOf (k + 3574) →
    AtRecArgs rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw →
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ z ∨
      (z.pc = Host.addrOf (k + 3575) ∧ ∃ σ2 own2 lines2 ps al, Q ps al ∧ AtRecBack rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines2 e pt pw ct cw ps al)) st

end

public section

variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k ke : Nat}
  {own : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite}

/-- **The table of the basis and the arguments of the recursive prover**, from directive 3438 to 3574. -/
theorem terms_args (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtRingTerms rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 3438)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3574) ∧ ∃ σ2 own2, AtRecArgs rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw)) st := by
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz : 0 < (openBasis a).a.size := by
    rw [(Table.table_cells b1).1]
    unfold Table.cellCount Table.rowLen
    omega
  refine (Table.table_room (calls := calls) E hmal hset hSr hn h hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, c1, σ1, own1, tp, h1⟩
  · exact .done _ (.inl hz)
  refine (Table.rows_start E hn h1 c1 r1).bind fun z ⟨r2, c2, q, lp, h2⟩ ↦ ?_
  refine (Table.rows_done E hn h2 c2 r2).bind fun z ⟨r3, c3, h3⟩ ↦ ?_
  exact (Args.args_made E hfree hSr hsz h3 c3 r3).mono fun z hz ↦ .inr hz

/-- **The opening from its entry to the recursive prover's call**, or a stop of its stage. Its conditions are not shown together: no state that has them all, `OpenImage` among them, is given. -/
theorem entry_args (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (hPow : PowersSpec rt Sr)
    (hsp : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) (hf : BuildFns rt ke Sr Sd S tb cell sc) (calls : List LibSite) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ z ∨
      (Reaches ⟨m0, Host.addrOf k⟩ z ∧ z.pc = Host.addrOf (k + 3574) ∧ ∃ σ' own e pt pw ct cw l, AtRecArgs rt S σ T pool wp tb cell sc a m0 σ' own z.data l e pt pw ct cw)) ⟨m0, Host.addrOf k⟩ := by
  have h1 := hf.foldSize
  have h2 : ProverX64V3Clmul.BitFold.newStack Sr = 6560 + Sr := rfl
  refine (entry_terms hp hE hI htb hn hc hDS hDup hPow hsp hf calls).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r, c, σ1, own1, e, pt, pw, ct, cw, l, h⟩
  · exact .done _ (.inl hz)
  exact (terms_args ⟨hE, hI, htb, hp, by omega⟩ hf.loop.malloc hf.memset hf.loop.free (by omega) hn h c r).mono fun z hz ↦ hz.imp_right fun ⟨r, c, σ2, own2, h⟩ ↦ ⟨r, c, σ2, own2, e, pt, pw, ct, cw, l, h⟩

/-- **The whole opening but for the recursive prover**: from its entry to its return, over `RecRun`, or a stop of its stage. Its conditions are not shown together: no state that has them all is given. -/
theorem opening_but_rec {Q : ProverState → Nat → Prop} (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (hPow : PowersSpec rt Sr)
    (hsp : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) (hf : BuildFns rt ke Sr Sd S tb cell sc) (calls : List LibSite) (hrec : RecRun rt S σ T pool wp tb cell sc a m0 k calls Q) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ z ∨ ∃ ps al, Q ps al ∧ OpenReturned rt S σ T pool wp tb cell sc a m0 ps al z) ⟨m0, Host.addrOf k⟩ := by
  have h1 := hf.foldSize
  have h2 : ProverX64V3Clmul.BitFold.newStack Sr = 6560 + Sr := rfl
  have E : OpenEnv rt S σ T pool wp tb cell sc a m0 k := ⟨hE, hI, htb, hp, by omega⟩
  refine (entry_args hp hE hI htb hn hc hDS hDup hPow hsp hf calls).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r, c, σ1, own1, e, pt, pw, ct, cw, l, h⟩
  · exact .done _ (.inl hz)
  refine (hrec z σ1 own1 l e pt pw ct cw r c h).bind fun y hy ↦ ?_
  rcases hy with hy | ⟨c2, σ2, own2, l2, ps, al, hQ, hb⟩
  · exact .done _ (.inl hy)
  exact (Tail.tail E.home E.args E.got hp hf.loop.free (by omega) hb c2).mono fun _ hz ↦ .inr ⟨ps, al, hQ, hz⟩

end

#guard_axioms terms_args
#guard_axioms entry_args
#guard_axioms opening_but_rec

end ProverAsm.Whir.Open
