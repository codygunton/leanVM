import ProverX64V3Clmul.Mle.EvalPar.Proof
import ProverX64V3Clmul.Mle.FillTab.Proof
import ProverX64V3Clmul.Ntt.Replicate.FnProof
import ProverAsm.Heavy

/-!
# C12.11: the dispatches of `source::replicate`, `fill_eq_table` and `mle_eval_par` are reached from their entries

Clauses 7, 8 and 9 of `Deployment.C12.Target.publishedDispatchOpening` take as a premise the state of a pooled dispatch: at the
opening store (`ReplicateFn.AtOpen`) or at `POOL`'s test (`FillTab.AtDisp`, `EvalPar.AtGo`). Here the run from the function's
entry reaches it, with two threads or more and two tasks or more, or ends at a stop of the callees (`Stp`). No run returns, and
none goes to the inline path.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.Room ProverAsm.Statement

/-- A dispatch's thread count is a word, from the workers' array. -/
theorem threads_lt [Kraken.Labels] {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : ProverAsm.Runtime.PoolAt p wp T d) : T < 2 ^ 64 := by
  have h := (ProverX64V3Clmul.Runtime.PoolAt.array h).2
  unfold NoWrap workerBytes at h
  omega

section Replicate
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.ReplicateFn

/-- **`source::replicate`'s opening is reached** from its entry, with two threads and two tasks or more. It calls nothing that may
stop. -/
theorem to_replicate [Host] {k : Nat} (hp : Placed SourceReplicate.code k) {rt : Runtime} {X : RX} (h : X.Pre rt) {St : Nat}
    (htls : TlsGetAddrSpec rt St (X.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ X.S) (hT : 2 ≤ X.T)
    (hN : 2 ≤ ntask X.cap) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ σ1, AtOpen k rt X σ1 o) ⟨X.m0, Kraken.label! fnLabel⟩ := by
  have hS : 176 ≤ X.S := by omega
  refine entry hp h htls hplt hSt fun σ1 st hA ↦ task_spec hp h hS hA (fun _ h1 _ ↦ ?_)
    fun _ _ _ hG ↦ (pool_lock hp h hS hT hG).mono fun _ h ↦ ⟨σ1, h⟩
  have := threads_lt (h.poolAt hT)
  rw [Nat.mod_eq_of_lt this] at h1
  omega

end Replicate

section Fill
open ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.FillTab ProverX64V3Clmul.Field.MultilinearFillEqTable LeanVM.Parameters

/-- **`fill_eq_table`'s `POOL` test is reached** from its entry, with two threads or more, `16` coordinates or more and two
chunks of rows or more, or the run ends at a stop of the callees. -/
theorem to_fill [Host] {Stp : MachineState → Prop} {k kf kt : Nat} {rt : Runtime} {S Sc : Nat} {X : Disp} (hp : Placed code k)
    (hpF : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kf)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt)
    {G : Label → MachineState → Prop} (hmal : ∀ n, 0 < n → MallocVia rt rt (G "malloc") Stp Sc n)
    (hNam : FailNames G Stp (fillCalls k)) (hfew : ¬ FewThreads X.T → ∀ st, AtStop st → Stp st)
    (hfree : FreeSpec rt Sc) (htls : TlsGetAddrSpec rt Sc X.tb) (hplt : PltJmp "__tls_get_addr")
    {Sd : Nat} (hd : DrainSpecMachine rt Sd X.cell X.off) (hSd : Sd + drainFrame ≤ Sc)
    (h24 : 24 ≤ Sd) (hbud : rt.budget ≤ Sd) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hT : 2 ≤ X.T) (hn : 16 ≤ r.length)
    (hN : ∀ lo hi, 2 ≤ (layout m0 lo hi (rowsOf (2 ^ (r.length - 10)) (32 * X.T % 2 ^ 64)) r).tasks) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ ∃ σc linesc lo hi R dz, AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz o)
      ⟨m0, Kraken.label! entryLabel⟩ := by
  have hlt := threads_lt (hpre.disp.pool hT).pool
  refine headR hp hpF hpre (fun h ↦ absurd hn (by omega)) fun _ st h ↦
    low_spec hp hpF hmal hNam (fun _ ↦ .inl) hpre h fun st σc lo h ↦
      high_spec hp hmal hNam (fun _ ↦ .inl) hpre
        (fun S' σ' lines' r' _ ↦ fill_specIn hp hpF hpT hmal hNam hfew hfree htls hplt hd hSd h24 hbud r' S' σ' lines') h
        fun st σc linesc hi h ↦
          rows_spec hp (fun hT st hs ↦ .inl (hfew hT st hs)) htls hplt hpre h fun st σc linesc R hR h ↦
            task_spec hp hpre h (fun st' h1 _ ↦ ?_) fun st' _ _ h' ↦ .done _ (.inr ⟨_, _, _, _, _, _, h'⟩)
  have := hN lo hi
  rw [Nat.mod_eq_of_lt hlt] at h1
  rw [← hR] at this
  omega

end Fill

section Eval
open LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp mleDisp FillTabIn)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqIn)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)
open ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.EvalPar

/-- **`mle_eval_par`'s `POOL` test is reached** from its entry, with two threads or more and two rows or more of a table that
the serial `mle_eval` does not take, or the run ends at a stop of the callees. With `AtGo` the other premises of `pool_path`. -/
theorem to_evalPar [Host] {k : Nat} (hp : Placed code k) {rt0 rt2 rt3 rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off T : Nat} {σ : RtState} {pool wp : BitVec 64} {sc : Scratches} {table : List K} {point : List E}
    {m : MachineData} {G : Label → MachineState → Prop} {Stp : MachineState → Prop}
    (h02 : Weaker rt0 rt2) (h23 : Weaker rt2 rt3) (h3 : Weaker rt3 rt) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hPE : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off → r.length = min point.length 10 →
      PackedEqIn Stp rt0 rt2 Sc (mleDisp T pool wp cell sc thr) r)
    (hFill : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off →
      r.length = point.length - min point.length 10 → FillTabIn Stp rt3 Sc (mleDisp T pool wp cell sc thr) r)
    (hmal : MallocVia rt2 rt3 (G "malloc") Stp Sc (24 * 2 ^ (point.length - min point.length 10)))
    (hpm : PosixMemalignVia rt3 rt (G "posix_memalign") Stp Sc 128 (128 * T))
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (hS : stackNeed Sc ≤ S) (hSc : 160 ≤ Sc)
    (hbad : ¬ ParFits table.length point.length → ∀ st, AtStop st → Stp st)
    (hfew : ¬ FewThreads T → ∀ st, AtStop st → Stp st) (hNam : FailNames G Stp (parCalls k))
    (hpre : MleEvalParPre rt0 S σ T pool wp cell sc table point m) (hT : 2 ≤ T) (hbig : ¬ SmallTable table.length point.length)
    (hN : 2 ≤ table.length / 2 ^ lvOf point) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨
        let X := mleDisp T pool wp cell sc σ.thr
        Base rt S Sc σ X sc.lines m ∧ Ent rt S Sc σ X sc.lines m table point ∧ EntJ S σ X sc.lines m ∧
          EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, sc.lines⟩ [] (addrOf mleEvalVtableLabel) m ∧
          ∃ σc linesc p hi sl dz, AtGo 220 k rt S σ X sc.lines m σc linesc point table.length p hi sl dz o)
      ⟨m, Kraken.label! mleEvalParLabel⟩ := by
  subst htb hoff
  have hpre2 := MleEvalParPre.weak h02 hpre
  have hpre3 := MleEvalParPre.weak h23 hpre2
  have hpre4 := MleEvalParPre.weak h3 hpre3
  have hb0 := hpre4.base hS
  have hS304 : 304 ≤ S := by unfold stackNeed at hS; omega
  refine entry (StpE := Stp) hp (fun h ↦ absurd h hbig) hS304 rfl rfl hpre (fun h ↦ ?_)
    (fun h st hs ↦ .inl (hbad (fun hf ↦ h hf.takes) st hs)) (fun h ↦ absurd h hbig) fun st hA' ↦ ?_
  · rcases h with rfl | h
    · simp at hN
    · exact absurd h hbig
  refine packed_call (hPE pool wp sc σ.thr _ rfl rfl (by rw [List.length_take]; omega)) hS hSc hpre hA'
    (fun _ h ↦ .inl h) fun st' hpc hrsp hpost ↦ ?_
  have he := hpre2.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  have he3 := hpre3.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  have he4 := hpre4.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  obtain ⟨σc, linesc, p, hH⟩ := packed_mid (hpre2.base hS) he.n hA' hpc hrsp hpost
  refine high_spec hp h23 hmal (hFill pool wp sc σ.thr _ rfl rfl (length_drop_lv point)) hNam he he3 hH (fun _ h ↦ .inl h)
    fun st2 σ2 l2 hi hS2 ↦ ?_
  refine slots_spec hp h3 hpm he3 he4 hS2 (fun h st hs ↦ .inl (hfew h st hs)) hNam (fun _ h ↦ .inl h)
    fun st3 σ3 l3 sl hT3 ↦ ?_
  refine task_spec hp htls hplt he4 hb0 hT3 (fun st4 σ4 dz h1 _ ↦ ?_)
    fun st4 σ4 dz _ _ h4 ↦ .done _ (.inr ⟨hb0, he4, hpre4.entJ, hpre4.entryOk, _, _, _, _, _, _, h4⟩)
  have hlt : T < 2 ^ 64 := threads_lt (hb0.disp.pool hT).pool
  rw [show (mleDisp T pool wp cell sc σ.thr).T = T from rfl, Nat.mod_eq_of_lt hlt] at h1
  omega

end Eval

#guard_axioms to_replicate
#guard_axioms to_fill
#guard_axioms to_evalPar

end Deployment.C12.Openings
