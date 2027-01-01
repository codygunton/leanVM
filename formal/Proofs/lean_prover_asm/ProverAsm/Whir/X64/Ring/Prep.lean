module

public import ProverAsm.Whir.X64.Ring.Sample

/-!
# The ring switch from its start to the challenges' copy

`to_cA`: from `RingPre` at the fragment's start (`start_at`, `c0`), the claims' phase (`c0_call` to `cB_step`),
the samples (`draws`) and the challenges' copy (`rC15_call`) reach `cA` with `PA`, or a stop.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex tb : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **To the challenges' copy**: from the fragment's start, `cA` with `PA`, or an end: a refused allocation
(`RingEnd`), or a panic where the packed witness does not fit the claim's point. -/
theorem to_cA (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) (hmal : MallocSpec rt Sr) (hmc : MemcpySpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) (hDup : DuplexSpec) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st (rtRel σ0.own)) ∨
        RingEnd k ⟨m0, Host.addrOf (k + c0.i)⟩ st ∨ (¬ Packed m0 point.length ∧ AtStop st))
      ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : 8 ≤ S := by omega
  have h0 := (start_at (k := k) h hS (Out := OutR S σ0 b point.length m0) (H := fun _ _ => False)
    (P := P0 m0) (fun _ hO hin => hO.2 (inRegions_out hin)) rfl).toRel (rel := rtRel σ0.own)
  have hoff := ringOut_off h hS h0
  have toJ : ∀ {g st}, At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cJ
      (PJ rt σ0 sc m0 sHat point) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 8 (OutR S σ0 b point.length m0)
        (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g st (rtRel σ0.own)) ∨
        RingEnd k ⟨m0, Host.addrOf (k + c0.i)⟩ st ∨ (¬ Packed m0 point.length ∧ AtStop st)) st := fun hJ =>
    (cJ_call hp h hSr hoff hmc hJ).bind fun _ ⟨_, hK⟩ =>
    (cK_call hp h hSr hoff hmc hK).bind fun _ ⟨_, hB⟩ =>
    (cB_step hp h hS hoff hB).bind fun _ ⟨_, hE⟩ =>
    (draws hp h hDS hoff hDup hE).bind fun _ ⟨_, hR⟩ =>
    (rC15_call hp h hSr hoff hmc hR).mono fun _ hc => .inl hc
  refine (eventually_reaches (c0_call hp h hSr hmal h0)).bind fun st1 ⟨⟨g1, hA1, hn1⟩, hr1⟩ => ?_
  refine (eventually_reaches (cM_step hp h hS hoff hA1)).bind fun st2 ⟨h2, hr2⟩ => h2.elim (fun ⟨g2, hA2⟩ => ?_)
    fun ⟨h0, hr, hs⟩ => .done _ (.inr (.inl ⟨89, by decide, st1, hA1.pc, hn1 h0, hr, hs⟩))
  refine (eventually_reaches (cN_call hp h hSr hoff htls hplt hidx hA2)).bind fun st3 ⟨⟨g3, hA3⟩, hr3⟩ => ?_
  refine (eventually_reaches (cT_call hp h hSr hoff hmc hA3)).bind fun st4 ⟨h4, hr4⟩ => h4.elim (fun ⟨g4, hA4⟩ => ?_)
    fun hs => .done _ (.inr (.inr hs))
  refine (cS_call hp h hSr hoff hmal hA4).bind fun st5 h5 => h5.elim (fun ⟨g5, hA5, hn5⟩ => ?_) fun ⟨_, hJ⟩ => toJ hJ
  refine (cP_call hp h hSr hoff hmc hA5).bind fun st6 h6 => h6.elim (fun ⟨g6, hA6⟩ => ?_)
    fun ⟨h0, hr, hs⟩ => .done _ (.inr (.inl ⟨167, by decide, st5, hA5.pc, (hn5 h0).pre (((hr1.trans hr2).trans hr3).trans hr4), hr, hs⟩))
  exact (cQ_step hp h hS hA6).bind fun _ ⟨_, hJ⟩ => toJ hJ

end

end ProverAsm.Whir.X64.Ring
