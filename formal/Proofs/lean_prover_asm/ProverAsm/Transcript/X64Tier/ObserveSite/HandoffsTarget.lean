import ProverAsm.Transcript.X64Tier.ObserveSite.HandoffsStatement
import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Contract.Prove.TranscriptSizes
import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Layout.X64.Build.Size.Spec
import ProverAsm.Runtime.X64.ReserveFs
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Transcript.X64Tier.ObserveSite.PolySpec
import ProverAsm.Bus.X64.BalanceCallees.Send
import Spec.LeanIsa
import Spec.Verifier.Lib
import ProverAsm.Heavy

/-!
# C3.07: the frozen `C307HandoffProvenance` from the held `handoffProvenance`

`Deployment.C3.Target.C307HandoffProvenance` is the frozen text of `drafts/targets/C3Live.lean:138`, word for word, with
the names it uses that main lacks (`bytesRequested`, `newProofCap`, `rawVecStopAt`, `refusedGrow`, `reserveStopFrom`,
`C307ReserveProvenance`, `atWhirReserve`), each as in the drafts, under the file's opens. The held end
(`Deployment.C3.handoffProvenance`, by `ObserveSite.whir_handoffs`) differs from it in two places, and
`handoffProvenance_frozen` derives the frozen text from it with one named hypothesis for each:

- `hRoom`: the held end takes `Sr + 136 ≤ S` (the stack of `send`'s reserve call) and `Sr + 80 ≤ Sa` (of
  `add_scalar`'s); the frozen text has neither. `hRoom` says that the frozen premises imply them: not implied by the
  frozen arithmetic premises; truth on any host not shown. `C307HandoffProvenanceRoom` is the frozen text with the
  two bounds as premises, and `handoffProvenanceRoom` proves it from the held end with `hDecided` alone.
- `hDecided`: at a reserve entry the held end has the arms of `reserve_stop` with the block arm (the allocator returns
  non-null) going on to the next reserve call (`HandoffN`); the frozen text needs the run to stop at the reserve entry
  it names (`reserveStopFrom`, whose refusal arm has RAX `0` at the return). `hDecided` says that at a reserve entry
  the refusal arm is either null on every path or every path goes on to the continuation.

The frozen text's premises `C307ReserveProvenance`, `ObserveSpec`, `SendSpec rt (S - 8)`, `AddScalarSpec rt Sa` and
`GrindSpec rt Sg tb cell off` are not used: the held end derives its callees from `RuntimeContracts` and the placed code.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Transcript
-- The frozen file also opens `ProverAsm.Contract.Prove.EntryImage (At2656)`, for C3.02 only; main has no `At2656`.
open ProverAsm.Contract.Layout (DropTraceSpec)
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches CommitPre)
open ProverAsm.Commit.X64.Ood.Entry (OodStart startLoc)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul

private def bytesRequested (m : MachineData) : Nat := (reg m .rsi).toNat + (reg m .rdx).toNat
private def newProofCap (oldLen oldCap additional : Nat) : Nat := max 8 (max (oldLen + additional) (2 * oldCap))

/-- C3.07, classified stop destinations of the pinned `RawVec` copy. The ABI is
shared: error tag at the destination alone is not evidence of `malloc`/`realloc`
failure. -/
private def rawVecStopAt [Kraken.Labels] (align : BitVec 64) (s : MachineState) : Prop :=
  s.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg s.data .rdi = align

/-- C3.07, same-run allocation failure, from the placed `finish_grow` entry.
The scopes of the dynamic evidence are nested `Eventually`s, so a null return from
an unrelated reserve or another run cannot be substituted. `finish_grow` enforces
`RCX < 2^63` before either call. RAX must be zero at *the* corresponding return:
18 for realloc, 28 for malloc (`FinishGrowFs.postR/postM`). That run then reaches
`handle_error` with alignment one. The reserve must supply the return slot back
to directive 19; C12.18 supplies the actual allocator call, not an arbitrary
`AllocStop`. -/
private def refusedGrow [Host] (kr kf : Nat) (m : MachineState) : Prop :=
  m.pc = Host.addrOf kf ∧ retOf m.data = Host.addrOf (kr + 19) ∧
  0 < (reg m.data .rcx).toNat ∧ (reg m.data .rcx).toNat < 2 ^ 63 ∧
  let n := reg m.data .rcx
  let fresh := reg m.data .rsi = 0
  Eventually (step1 Host.exe) (fun entered =>
    entered.pc = (if fresh then Kraken.label! "malloc" else Kraken.label! "realloc") ∧
    (if fresh then reg entered.data .rdi = n else
      reg entered.data .rdi = reg m.data .rdx ∧ reg entered.data .rsi = n) ∧
    retOf entered.data = Host.addrOf (kf + (if fresh then 28 else 18)) ∧
    Eventually (step1 Host.exe) (fun returned =>
      returned.pc = retOf entered.data ∧ reg returned.data .rax = 0 ∧
      rspOf returned.data = rspOf entered.data + 8#64 ∧
      Eventually (step1 Host.exe) (rawVecStopAt 1) returned) entered) m

private def reserveStopFrom [Host] (kr kf : Nat) (h : ProverAsm.Statement.TranscriptTier.VecHdr)
    (m : MachineState) : Prop :=
  let n := newProofCap (reg m.data .rsi).toNat h.cap.toNat (reg m.data .rdx).toNat
  Eventually (step1 Host.exe) (fun s =>
    (2 ^ 64 ≤ bytesRequested m.data ∧ s.pc = Host.addrOf (kr + 28) ∧
      Eventually (step1 Host.exe) (rawVecStopAt 0) s) ∨
    (bytesRequested m.data < 2 ^ 64 ∧ 2 ^ 63 ≤ n ∧ s.pc = Host.addrOf kf ∧
      reg s.data .rcx = BitVec.ofNat 64 n ∧ retOf s.data = Host.addrOf (kr + 19) ∧
      Eventually (step1 Host.exe) (rawVecStopAt 0) s) ∨
    (bytesRequested m.data < 2 ^ 64 ∧ n < 2 ^ 63 ∧ reg s.data .rcx = BitVec.ofNat 64 n ∧
      refusedGrow kr kf s)) m

/-- C3.07, refinement at the real byte-reserve call. The u64 sum overflow is
observed at the `ReserveFs.ovf` cut 28, while the too-large computed capacity is
observed at `finish_grow` entry (before any allocator call). The bound is checked
against the live header, including both capacity doubling and length addition.
The successful arm is the existing `ReservePostFor`; the two capacity failures
never masquerade as a null return. Pinned sources `ReserveFs.{entry_step,post_step,
ovf_step}` and `FinishGrowFs.{entry_step,mal_step,postR_step,postM_step}`. -/
def C307ReserveProvenance [Host] : Prop :=
  ∀ kr kf rt S Sr σ h (m : MachineData),
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    MallocSpec rt Sr → ReallocSpec rt Sr → Sr + 80 ≤ S →
    ProverAsm.Statement.RawVec.ReservePreFor 1 1 false rt S σ h m →
    let n := newProofCap (reg m .rsi).toNat h.cap.toNat (reg m .rdx).toNat
    Eventually (step1 Host.exe) (fun s =>
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
        ProverAsm.Statement.RawVec.ReservePostFor 1 1 rt S σ h m s.data) ∨
      (2 ^ 64 ≤ bytesRequested m ∧ s.pc = Host.addrOf (kr + 28) ∧
        Eventually (step1 Host.exe) (rawVecStopAt 0) s) ∨
      (bytesRequested m < 2 ^ 64 ∧ 2 ^ 63 ≤ n ∧ s.pc = Host.addrOf kf ∧
        reg s.data .rcx = BitVec.ofNat 64 n ∧ retOf s.data = Host.addrOf (kr + 19) ∧
        Eventually (step1 Host.exe) (rawVecStopAt 0) s) ∨
      (bytesRequested m < 2 ^ 64 ∧ n < 2 ^ 63 ∧ reg s.data .rcx = BitVec.ofNat 64 n ∧
        refusedGrow kr kf s)) ⟨m, Host.addrOf kr⟩

open ProverAsm.Contract.Whir.AddScalarSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Contract.GrindSite
open ProverAsm.Transcript.X64Tier.ObserveSite.Whir (GrindBack)

/-- The failed proof-buffer reservation must be reached on this caller's trace,
with the actual header, additional byte count and callee return address. The
polynomial site does not call `send` directly. -/
private def atWhirReserve [Host] (kr ks ka kg : Nat) (fromSend : Bool)
    (s : MachineState) : Prop :=
  s.pc = Host.addrOf kr ∧ reg s.data .rdx = 24 ∧
  (retOf s.data = Host.addrOf (kg + 499) ∨
    (if fromSend then retOf s.data = Host.addrOf (ks + 28) else retOf s.data = Host.addrOf (ka + 60)))

/-- C3.07, same-run reserve outcomes at both actual WHIR calls. The scalar
transport/loop contracts supply their proper frame, stack, live proof and
GrindReady hypotheses. The error arm must visit the specific reserve call
before proving a capacity guard or following the corresponding NULL return;
`AtStop`/`AllocStop` alone cannot discharge it. The placement of the called
transcript bodies is explicit. C3.06/C12 own the connected grind runtime and
allocator premises; `site_grind_spec` and `poly_spec` give the normal paths.
Return sites: Send 28 (`BalanceCallees/Send.lean`), AddScalar 60
(`AddScalar/Reserve.lean`), Grind 499 (`Grind/Reserve.lean`). -/
def C307HandoffProvenance [Host] : Prop :=
  ∀ k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp (sc : Scratches)
    sponge bytes openings heap ps (m : MachineData),
    Placed Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    Placed Transcript.ProverStateSend.code ks → Placed Transcript.ProverStateAddScalar.code ka →
    Placed Transcript.ProverStateGrind.code kg → Placed Transcript.FiatShamirStateObserve.code ko →
    Placed Transcript.FiatShamirStateDuplex.code kd → Placed Keccak.LanesFirstNonce.code kn →
    Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    RuntimeContracts rt Sr Sw tb cell off → Sr + 80 ≤ Sg → Sg ≤ Sw → grindClaimStack ≤ Sg →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    C307ReserveProvenance → ObserveSpec →
    ProverAsm.Contract.Bus.BalanceCallees.SendSpec rt (S - 8) → AddScalarSpec rt Sa →
    GrindSpec rt Sg tb cell off → sc.tbs 0 = tb → sc.off = off → S ≤ grindStack Sg + 8 →
    (∀ x, observeStack + 16 ≤ S → SitePre rt S σ sponge bytes openings heap x ps m →
      GrindReady rt Sg tb cell σ T p wp sc sponge bytes openings heap ps whirSite.frame m →
      Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3210) ∧
          GrindBack rt S Sg tb cell σ T p wp sc sponge bytes openings heap x ps m s.data) ∨
        (atWhirReserve kr ks ka kg true s ∧ ∃ h,
          ProverAsm.Statement.RawVec.RawVecAt s.data.dmem (reg s.data .rdi) h ∧ reserveStopFrom kr kf h s))
        ⟨m, Host.addrOf (k + 3193)⟩) ∧
    (∀ xs, addScalarStack Sa + 8 ≤ S →
      PolyPre rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m →
      Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 7698) ∧
          PolyPost rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m s.data) ∨
        (atWhirReserve kr ks ka kg false s ∧ ∃ h,
          ProverAsm.Statement.RawVec.RawVecAt s.data.dmem (reg s.data .rdi) h ∧ reserveStopFrom kr kf h s))
        ⟨m, Host.addrOf (k + 7687)⟩)

/-! ## From the held end -/

open ProverAsm.Runtime.X64.ReserveStop

/-- **No run reaches `False`**: a step's effects end in a state. -/
private theorem all_exists {P : MachineState → Prop} :
    ∀ e : Kraken.Effects MachineData, e.All P → ∃ a, P a := by
  intro e
  induction e with
  | done a => exact fun h => ⟨a, h⟩
  | @undefined α _ cont ih => exact fun h => ih (Kraken.NondetSupportingType.from_hash 0) (h _)
  | require_read_access _ ok ih => exact fun h => ih () h
  | require_write_access _ ok ih => exact fun h => ih () h
  | require_exec_access _ ok ih => exact fun h => ih () h
  | _ => exact fun h => h.elim

private theorem not_eventually_false [Host] {s : MachineState} :
    ¬ Eventually (step1 Host.exe) (fun _ => False) s := by
  intro h
  induction h with
  | done _ h => exact h
  | step _ _ ht _ ih =>
    obtain ⟨a, ha⟩ := all_exists _ ht
    exact ih a ha

section
variable [Host] {kr kf : Nat}

/-- The arms of the reserve whose block arm cannot be taken are the frozen `reserveStopFrom`. -/
private theorem stop_of_cases {h : VecHdr} {s : MachineState}
    (hc : ReserveCases kr kf h (fun _ => False) s) : reserveStopFrom kr kf h s := by
  by_cases hb : 2 ^ 64 ≤ (reg s.data .rsi).toNat + (reg s.data .rdx).toNat
  · exact (hc.1 hb).mono fun _ ⟨h1, h2⟩ => .inl ⟨hb, h1, h2⟩
  have hb' : (reg s.data .rsi).toNat + (reg s.data .rdx).toNat < 2 ^ 64 := by omega
  by_cases hn : 2 ^ 63 ≤ newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat
  · exact (hc.2.1 hb' hn).mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => .inr (.inl ⟨hb', hn, h1, h2, h3, h4⟩)
  have hn' : newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat < 2 ^ 63 := by omega
  refine (hc.2.2 hb' hn').mono fun t ⟨⟨h1, h2, h3⟩, hR⟩ => .inr (.inr ⟨hb', hn', h2, ?_⟩)
  have h8 : 8 ≤ newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat := Nat.le_max_left _ _
  have hrcx : (reg t.data .rcx).toNat = newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat := by
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, h3, by omega, by omega, hR.mono fun e ⟨hE, hret⟩ => ?_⟩
  have hret' : Eventually (step1 Host.exe) (fun r => r.pc = retOf e.data ∧ reg r.data .rax = 0 ∧
      rspOf r.data = rspOf e.data + 8#64 ∧ Eventually (step1 Host.exe) (rawVecStopAt 1) r) e :=
    hret.mono fun _ ⟨r1, r2, r3⟩ => by
      rcases r3 with ⟨r0, rs⟩ | ⟨-, rf⟩
      · exact ⟨r1, r0, r2, rs⟩
      · exact absurd rf not_eventually_false
  by_cases hf : reg t.data .rsi = 0
  · obtain ⟨e1, e2, e3⟩ := hE.1 hf
    simp only [hf, ite_true]
    exact ⟨e1, e2, e3, hret'⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hE.2 hf
    simp only [hf, ite_false]
    exact ⟨e1, ⟨e2, e3⟩, e4, hret'⟩

/-- **`HandoffN` to the frozen arms**: each reserve entry on the way either stops (the frozen arm) or goes on to the
next level, by `hDecided`. -/
private theorem frozen_of_handoff
    (hDecided : ∀ (h : VecHdr) (K : MachineState → Prop) (s : MachineState),
      ReserveCases kr kf h K s → ReserveCases kr kf h (fun _ => False) s ∨ Eventually (step1 Host.exe) K s)
    {AR AR' Q : MachineState → Prop} (hAR : ∀ s, AR s → AR' s) :
    ∀ (n : Nat) (s : MachineState), HandoffN kr kf AR Q n s →
      Eventually (step1 Host.exe) (fun s => Q s ∨ (AR' s ∧ ∃ h,
        ProverAsm.Statement.RawVec.RawVecAt s.data.dmem (reg s.data .rdi) h ∧ reserveStopFrom kr kf h s)) s
  | 0, _, hq => .done _ (.inl hq)
  | _ + 1, _, .inl hq => .done _ (.inl hq)
  | n + 1, s, .inr ⟨ha, h, hr, hc⟩ =>
    (hDecided h _ s hc).elim (fun hs => .done _ (.inr ⟨hAR s ha, h, hr, stop_of_cases hs⟩))
      fun hk => hk.bind fun r hr => frozen_of_handoff hDecided hAR n r hr

end

/-- **C3.07's frozen handoff text with the held end's two stack bounds**: `C307HandoffProvenance` with
`Sr + 136 ≤ S` (`send`'s reserve call) and `Sr + 80 ≤ Sa` (`add_scalar`'s) added as premises after `¬ ThreadRo …`. -/
def C307HandoffProvenanceRoom [Host] : Prop :=
  ∀ k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp (sc : Scratches)
    sponge bytes openings heap ps (m : MachineData),
    Placed Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    Placed Transcript.ProverStateSend.code ks → Placed Transcript.ProverStateAddScalar.code ka →
    Placed Transcript.ProverStateGrind.code kg → Placed Transcript.FiatShamirStateObserve.code ko →
    Placed Transcript.FiatShamirStateDuplex.code kd → Placed Keccak.LanesFirstNonce.code kn →
    Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    RuntimeContracts rt Sr Sw tb cell off → Sr + 80 ≤ Sg → Sg ≤ Sw → grindClaimStack ≤ Sg →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    Sr + 136 ≤ S → Sr + 80 ≤ Sa →
    C307ReserveProvenance → ObserveSpec →
    ProverAsm.Contract.Bus.BalanceCallees.SendSpec rt (S - 8) → AddScalarSpec rt Sa →
    GrindSpec rt Sg tb cell off → sc.tbs 0 = tb → sc.off = off → S ≤ grindStack Sg + 8 →
    (∀ x, observeStack + 16 ≤ S → SitePre rt S σ sponge bytes openings heap x ps m →
      GrindReady rt Sg tb cell σ T p wp sc sponge bytes openings heap ps whirSite.frame m →
      Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3210) ∧
          GrindBack rt S Sg tb cell σ T p wp sc sponge bytes openings heap x ps m s.data) ∨
        (atWhirReserve kr ks ka kg true s ∧ ∃ h,
          ProverAsm.Statement.RawVec.RawVecAt s.data.dmem (reg s.data .rdi) h ∧ reserveStopFrom kr kf h s))
        ⟨m, Host.addrOf (k + 3193)⟩) ∧
    (∀ xs, addScalarStack Sa + 8 ≤ S →
      PolyPre rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m →
      Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 7698) ∧
          PolyPost rt S Sg tb cell σ T p wp sc sponge bytes openings heap xs ps m s.data) ∨
        (atWhirReserve kr ks ka kg false s ∧ ∃ h,
          ProverAsm.Statement.RawVec.RawVecAt s.data.dmem (reg s.data .rdi) h ∧ reserveStopFrom kr kf h s))
        ⟨m, Host.addrOf (k + 7687)⟩)

/-- **The frozen text with the two bounds, from the held end**, given `hDecided`. -/
theorem handoffProvenanceRoom [Host]
    -- The frozen text names the reserve entry where the run stops (`reserveStopFrom`, refusal with RAX `0`); the held
    -- end has at each reserve entry the block arm going on to the next call (`HandoffN`). This hypothesis fixes at
    -- the entry whether the allocator's return is null on every path or every path goes on.
    (hDecided : ∀ (kr kf : Nat) (h : VecHdr) (K : MachineState → Prop) (s : MachineState),
      ReserveCases kr kf h K s → ReserveCases kr kf h (fun _ => False) s ∨ Eventually (step1 Host.exe) K s) :
    C307HandoffProvenanceRoom := by
  intro k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp sc sponge bytes openings heap ps m
    hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hS hSa _ _ _ _ _ htb hoff hSS
  obtain ⟨h1, h2⟩ := Deployment.C3.handoffProvenance k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p
    wp sc sponge bytes openings heap ps m hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hS hSa htb hoff hSS
  have hAR : ∀ (b : Bool) s, AtWhirReserve kr ks ka kg b s → atWhirReserve kr ks ka kg b s := fun _ _ h => h
  exact ⟨fun x hSo hs hg => (h1 x hSo hs hg).bind (frozen_of_handoff (hDecided kr kf) (hAR true) 2),
    fun xs hSa' hpp => (h2 xs hSa' hpp).bind (frozen_of_handoff (hDecided kr kf) (hAR false) (xs.length + 1))⟩

/-- **The frozen C3.07 handoff text from the held end**, given `hRoom` and `hDecided`. -/
theorem handoffProvenance_frozen [Host]
    -- The frozen premises give the two stack bounds of the held end (`Sr + 136 ≤ S` for `send`'s reserve call,
    -- `Sr + 80 ≤ Sa` for `add_scalar`'s), which the frozen text omits: not implied by the frozen arithmetic premises;
    -- truth on any host not shown. `C307HandoffProvenanceRoom` is the frozen text with the two bounds added.
    -- The frozen text's bound variables; those that only its conclusion uses are written with `_` and their types.
    (hRoom : ∀ k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off (_σ : RtState) (_T : Nat) (_p _wp : BitVec 64)
    (sc : Scratches) (_sponge : LeanVM.Protocol.Compile.Sponge) (_bytes : List UInt8) (_openings : List (List UInt8))
    (_heap : PsHeap) (_ps : BitVec 64) (_m : MachineData),
    Placed Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    Placed Transcript.ProverStateSend.code ks → Placed Transcript.ProverStateAddScalar.code ka →
    Placed Transcript.ProverStateGrind.code kg → Placed Transcript.FiatShamirStateObserve.code ko →
    Placed Transcript.FiatShamirStateDuplex.code kd → Placed Keccak.LanesFirstNonce.code kn →
    Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    RuntimeContracts rt Sr Sw tb cell off → Sr + 80 ≤ Sg → Sg ≤ Sw → grindClaimStack ≤ Sg →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    C307ReserveProvenance → ObserveSpec →
    ProverAsm.Contract.Bus.BalanceCallees.SendSpec rt (S - 8) → AddScalarSpec rt Sa →
    GrindSpec rt Sg tb cell off → sc.tbs 0 = tb → sc.off = off → S ≤ grindStack Sg + 8 →
      Sr + 136 ≤ S ∧ Sr + 80 ≤ Sa)
    (hDecided : ∀ (kr kf : Nat) (h : VecHdr) (K : MachineState → Prop) (s : MachineState),
      ReserveCases kr kf h K s → ReserveCases kr kf h (fun _ => False) s ∨ Eventually (step1 Host.exe) K s) :
    C307HandoffProvenance := by
  intro k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp sc sponge bytes openings heap ps m
    hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hRP hO hSe hAd hG htb hoff hSS
  obtain ⟨hS, hSa⟩ := hRoom k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp sc sponge bytes openings
    heap ps m hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hRP hO hSe hAd hG htb hoff hSS
  exact handoffProvenanceRoom hDecided k kr kf ks ka kg ko kd kn kc rt S Sg Sa Sr Sw tb cell off σ T p wp sc sponge bytes
    openings heap ps m hp hpr hpf hps hpa hpg hpo hpd hpn hpc hC hS0 hSw hcl hA hB hS hSa hRP hO hSe hAd hG htb hoff hSS

#guard_axioms handoffProvenanceRoom
#guard_axioms handoffProvenance_frozen

end Deployment.C3.Target
