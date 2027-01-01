module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PolySpec
public import ProverAsm.Runtime.X64.ReserveStop.Handoff

/-!
# The last polynomial and its `grind` (7687 to 7698), with each stop on the path of its reserve call

`poly_stop`: from the loop's head with `PolyPre`, the run reaches `PolyPost` at 7698, or `W` (the stops
of the `grind` call that are not its reserve's), or the entry of a reserve call (`AtWhirReserve … false`: the
reserve at `kr`, RDX `24`, return address `ka + 60` of `add_scalar` or `kg + 499` of `grind`, a live
header at RDI) with the arms of `reserve_stop` (`ReserveCases`), whose block arm goes on in the same way
through the calls still to come (`HandoffN`, `xs.length + 1` of them: one `add_scalar` for each scalar,
then `grind`).

The walk is `add_step`, `next_step` and `last_step` of `PolySpec`, with the callees' stops a parameter:
the contracts `hA` and `hG` are `CalleeStop`s, i.e. what `add_scalar_stop_spec` and `grind_stop` give.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.GrindSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Statement.Commit.X64 (frameAt Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)
open ProverAsm.Runtime.X64.ReserveStop

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S S' Sa : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)}
  {h : PsHeap} {xs : List E} {ps : BitVec 64} {m : MachineData}

/-- **The loop of `add_scalar` and the `grind` after it, with the stops of their reserve calls told
apart.** -/
theorem poly_stop {kr kf ks ka kg : Nat} {W : MachineState → Prop} (hp : Placed code k)
    (hA : ∀ σ sponge proof openings h x, CalleeStop (AddScalarPre rt Sa σ sponge proof openings h x)
      (AddScalarPost rt Sa σ sponge proof openings h x) kr kf (ka + 60) (fun _ => False)
      (Kraken.Labels.label! addScalarSym))
    (hG : ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      CalleeStop (GrindPre rt S' tb cell σ T p wp sc sponge proof openings h)
        (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) kr kf (kg + 499) W
        (Kraken.Labels.label! grindSym))
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSa : addScalarStack Sa + 8 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (h1 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m) :
    Eventually (step1 Host.exe) (HandoffN kr kf (AtWhirReserve kr ks ka kg false)
      (fun s => (s.pc = Host.addrOf (k + 7698) ∧
        PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m s.data) ∨ W s)
      (xs.length + 1)) ⟨m, Host.addrOf (k + 7687)⟩ := by
  have hARa : ∀ s : MachineState, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf (ka + 60) →
      reg s.data .rdx = 24#64 → AtWhirReserve kr ks ka kg false s := fun s a b c => ⟨a, c, Or.inr b⟩
  have hARg : ∀ s : MachineState, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf (kg + 499) →
      reg s.data .rdx = 24#64 → AtWhirReserve kr ks ka kg false s := fun s a b c => ⟨a, c, Or.inl b⟩
  induction xs generalizing σ sponge proof h m with
  | nil => exact absurd rfl h1.ne
  | cons x xs ih =>
    refine add_step (R := HandoffN kr kf (AtWhirReserve kr ks ka kg false) _ (xs.length + 1 + 1))
      (R0 := HandoffN kr kf (AtWhirReserve kr ks ka kg false) _ (xs.length + 1))
      (fun s hs => HandoffN.succ _ s hs)
      (Stp := fun σ sponge proof openings h x m' s =>
        ReserveAtK kr kf (ka + 60) (RetOf (AddScalarPost rt Sa σ sponge proof openings h x) m') s)
      hp (fun σ sponge proof openings h x m' hP => (hA σ sponge proof openings h x m' hP).mono
        fun _ hh => hh.elim .inl fun hh => hh.elim .inr False.elim) htb hSa hSS h1 ?_ ?_
    · intro st hpc ⟨σ', pv, hd⟩
      refine (next_step hp (by omega) h1 hpc hd).bind fun st' ⟨e1, e2, e3, e4, h3⟩ => ?_
      obtain ⟨d', pc'⟩ := st'
      simp only at e1 e2 e3 e4 h3
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
      · have hr' : rspOf d' = rspOf st.data := e2.trans hd.2.2.2.1.symm
        obtain ⟨⟨mc, q1, q2, q3⟩, q4⟩ := hd.2.1
        refine last_step (R := HandoffN kr kf (AtWhirReserve kr ks ka kg false) _ 1)
          (R0 := HandoffN kr kf (AtWhirReserve kr ks ka kg false) _ 0) (fun s hs => HandoffN.succ _ s hs)
          (Stp := fun σ T p wp sc sponge proof openings h m' s =>
            ReserveAtK kr kf (kg + 499) (RetOf (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) m') s ∨
              W s)
          hp (fun σ T p wp sc sponge proof openings h htb hoff m' hP =>
            (hG σ T p wp sc sponge proof openings h htb hoff m' hP).mono
              fun _ hh => hh.elim .inl fun hh => .inr hh) htb hoff (by omega) hSS
          (siteAt_congr hd.1 e1 hr' (e4.trans hd.1.df.symm))
          ⟨⟨mc, by rw [e1]; exact q1, by rw [hr']; exact q2, q3⟩, by rw [e1, hr']; exact q4⟩ ?_ ?_
        · intro st2 hpc2 hq
          exact .done _ (HandoffN.of_q (.inl ⟨hpc2, post_cons hd e1 e2 e3 hq⟩) 0)
        · intro m' s hs kont
          exact .done _ (hs.elim (fun hs => ReserveAtK.toHandoff hARg hs kont)
            fun hw => HandoffN.of_q (.inr hw) 1)
      · exact (ih h3).mono fun st2 h4 =>
          HandoffN.map (fun s h5 => h5.imp_left fun h6 => ⟨h6.1, post_cons hd e1 e2 e3 h6.2⟩) _ st2 h4
    · intro m' s hs kont
      exact .done _ (ReserveAtK.toHandoff hARa hs kont)

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
