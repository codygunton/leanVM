module

public import ProverAsm.Commit.X64.Keep.RunRoom
public import ProverAsm.Commit.X64.Keep.CommitField
public import ProverAsm.Runtime.X64.CommitStage
public import ProverAsm.Commit.X64.Keep.CalleesNamed
public import ProverAsm.Contract.Commit.RoomNamed
public import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Keccak.X64.Scalar
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# The commitment's stops with their places

`commit_visits`: from the commitment's start (3267) the run visits the windows from the last one down (`Visits`), each at its call of `transform`, and reaches
3673 with `CommitEnd`, or a named stop of `commitStage`:

- the window's `malloc` (3496) returned null, and the run is at `handle_error`;
- an allocation inside `new`, `standard` or `finish` returned null, and the run is at `handle_error`. The stop names the callee's call and
  the allocation in its code (`newStage`, `standardStage`, `finishStage`);
- or an allocation of a claim of `transform` was refused (`transformCalls`), and the run is at the stop after it, inside a call of
  `transform` that the run makes.

`commit_claims` is the same without the calls. `commit_named` has any stop entry inside `transform` (`commitPlaces`).

The run may start earlier, at any state `s0` from which a possible run comes to the commitment's start. The sizes
are such that the code does not panic (`Sized`), which `CommitSizes` gives (`sized_of_sizes`, `commit_named_sizes`).

The proof takes the stops as "a named stop, or a state that no run from `s0` reaches" (`Tied`). At a callee's entry the second part ends the run, if
no run from `s0` comes there. Else the callee's contract gives the run to its stop. At the end the second part is gone.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room LeanVM.Parameters
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Prove.CpuProveExecution

public section

/-! ## Runs -/

section
variable [Host] {G : Stage} {s0 a b c : MachineState}

/-- **A named stop of `G` from `s0`, or a state that no run from `s0` reaches.** -/
@[expose] def Tied (G : Stage) (s0 s : MachineState) : Prop := StageStop G s0 s ∨ ¬ Reaches s0 s

/-- **A callee of the stage with the ends of its run**, from its contract with these ends: a call that no run from `s0` makes ends at its
entry, and each other call's stop is a named stop of `G`. -/
theorem tied_call {d : SubSite} (hm : d ∈ G.subs) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : ∀ m, P m → Eventually (step1 Host.exe) (fun s => (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) ∨
      d.Ends ⟨m, Kraken.label! d.entry⟩ s) ⟨m, Kraken.label! d.entry⟩) : SpecVia (Tied G s0) (Kraken.label! d.entry) P Q := fun m hP => by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! d.entry⟩
  · exact (h m hP).mono fun s hs => hs.imp_right fun hs => .inl (.sub hm hr rfl hs)
  · exact .done _ (.inr (.inr hr))

/-- The same for a callee whose contract has the stops `Stp`, and whose ends are these stops in a run from its call. -/
theorem tied_place {Stp : MachineState → Prop} {l : Label} (hm : SubSite.place l Stp ∈ G.subs) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecVia Stp (Kraken.label! l) P Q) : SpecVia (Tied G s0) (Kraken.label! l) P Q :=
  tied_call hm fun m hP => (eventually_reaches (h m hP)).mono fun _ ⟨hs, hr⟩ => hs.imp_right fun he => ⟨hr, he⟩

/-- The states that no run from `s0` reaches go at the end, for a run from a state that `s0` reaches. -/
theorem untied {Q : MachineState → Prop} (h0 : Reaches s0 a) (h : Eventually (step1 Host.exe) (fun s => Q s ∨ Tied G s0 s) a) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ StageStop G s0 s) a :=
  (eventually_reaches h).mono fun _ ⟨hs, hr⟩ => hs.imp_right fun hs => hs.resolve_right fun hn => hn (h0.trans hr)

end

/-! ## The run -/

section
variable [Host] {k kn ks kf : Nat} {rt : Runtime} {S : Nat} {s0 : MachineState}

/-- `finish` keeps a node at least. -/
theorem finBytes_pos {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : 0 < finBytes m0 := by
  have h1 : 1 ≤ codeLogOf m0 := by
    have := (plan_vals h).2.2.1
    unfold codeLogOf
    omega
  unfold finBytes cutOf
  rw [← pow_succ', Nat.shiftRight_eq_div_pow]
  split
  · have : 2 ^ 5 ≤ 2 ^ (codeLogOf m0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 2 ^ 2 ≤ 2 ^ (codeLogOf m0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

omit [Host] in
/-- **The sizes that the build gives do not panic**: at most `2^28` codewords' rows of at most `64` words. -/
theorem sized_of_sizes {msg : List K} {m : MachineData} (h : ProverAsm.Contract.Prove.CommitSizes msg m) (h4 : frameWord m 136 ≤ 4) :
    Sized m := by
  have h1 : codeLogOf m ≤ 28 := by
    have := h.logLe
    show frameWord m 1992 - 6 + frameWord m 136 ≤ 28
    omega
  refine ⟨h.logGe, ?_⟩
  have h2 : 2 ^ codeLogOf m * rowWordsOf (nLanesOf m) ≤ 2 ^ 28 * 64 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1) (Nat.min_le_right _ _)
  omega

/-- **The window's `malloc`**: from its call, a null answer is kept with the run, and a call that no run from `s0` reaches ends here. -/
theorem malloc_tied {Tr : SubSite} {Sa n : Nat} (hmal : MallocSpec rt Sa) (hn : 0 < n) {σ : RtState} {m : MachineData}
    (hm : RtPre rt Sa σ m ∧ (reg m .rdi).toNat = n ∧ CallRule m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      ((∃ σ', Allocated rt Sa σ σ' m s.data (reg s.data .rax) n (MallocAligned n) Host.refuses) ∧ s.data.df = false) ∧
        rspOf s.data = rspOf m + 8#64 ∧ Reaches s0 ⟨m, Kraken.label! "malloc"⟩ ∧ Reaches ⟨m, Kraken.label! "malloc"⟩ ⟨s.data, retOf m⟩) ∨
      Tied (commitWith Tr k kn ks kf) s0 s) ⟨m, Kraken.label! "malloc"⟩ := by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! "malloc"⟩
  · refine (eventually_reaches (mallocTo_of hmal hn σ m hm)).mono fun s ⟨⟨h1, h2, ⟨h3, _⟩, h4⟩, hrs⟩ => .inl ⟨h1, h2, ⟨h3, h4⟩, h2, hr, ?_⟩
    rw [← h1]
    exact hrs
  · exact .done _ (.inr (.inr hr))

/-- **From the start to the windows**, the stops tied to `s0`. -/
theorem keep_to_windows_tied {Tr : SubSite} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hz : Sized m0) {lanes Sn Sd Sa : Nat}
    (hSn : Sn + 8 ≤ S)
    (hnew : ∀ nl rw dw lw, NewArgs nl rw dw lw → SpecVia (Tied (commitWith Tr k kn ks kf) s0) (Kraken.label! newLabel) (NewPre rt Sn σ0 nl rw dw lw)
      (NewPostAligned rt Sn σ0 lanes nl rw dw lw)) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ σ dim, SpecVia (Tied (commitWith Tr k kn ks kf) s0) (Kraken.label! standardLabel) (StandardPre rt Sd σ dim)
      fun m m' => StandardPost rt Sd σ dim m m' ∧ StandardCaps dim m m')
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
      ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
        (relK σ0 T sc m0)) ∨ Tied (commitWith Tr k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have no : ∀ {s}, KeepStop False m0 s → False := fun h => h.2.elim And.left fun h => h hz
  -- `cP` to `cL`, through `malloc` and the pins
  have rP : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ Tied (commitWith Tr k kn ks kf) s0 s) st := fun g st hA => by
    refine (cP_stepIn (X := fun c r => rspOf r = rspOf c + 8#64 ∧ Reaches s0 ⟨c, Kraken.label! "malloc"⟩ ∧
      Reaches ⟨c, Kraken.label! "malloc"⟩ ⟨r, retOf c⟩) .rfl hp h hSa (fun _ _ h => absurd hz h)
      (fun b _ σ m hm => malloc_tied hmal (winWords_pos h b) hm.1) hA).bind fun s hs => hs.elim (fun ⟨g', hM⟩ => ?_) fun hs => .done _ (.inr hs)
    obtain ⟨c, hret, ⟨hrsp, hc, hr⟩, hg⟩ := hM.p.2
    have hpc : s.pc = Host.addrOf (k + cM.i) := hM.pc
    have hM' := At2.weaken hM fun h => h.1
    by_cases h42 : g' 42 = 0#64
    · refine (eventually_reaches (cM_stepIn (Stp := FailStop) hp h hS hJ hM' fun _ _ h => h)).mono fun st ⟨hs, hrs⟩ => hs.imp_right fun hs => .inl ?_
      refine .lib commitWith_malloc hs ⟨⟨c, Kraken.label! "malloc"⟩, s, ⟨hc, rfl, hret⟩, ?_, hpc, hrsp, hg.symm.trans h42, trivial, hrs⟩
      have e : (⟨s.data, retOf c⟩ : MachineState) = s := by rw [hret, ← hpc]
      rwa [e] at hr
    · exact cM_stepIn hp h hS hJ hM' fun h0 => absurd h0 h42
  -- `cS` to `cP`: the shape and the plan, with no stop
  have rS : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ Tied (commitWith Tr k kn ks kf) s0 s) st := fun g st hA => by
    refine (cS_step (F := False) hp h hS hA).bind fun s hs => hs.elim (fun ⟨_, hQ⟩ => ?_) fun hs => (no hs).elim
    refine (cQ_step (F := False) hp h hS hQ).bind fun s hs => ?_
    rcases hs with ⟨_, hR⟩ | ⟨_, hP⟩ | hs
    · refine (cR_step (F := False) hp h hS hR).bind fun s hs => ?_
      rcases hs with ⟨_, hD⟩ | ⟨_, hP⟩ | hs
      · exact (cD_step (F := False) hp h hS hD).bind fun s hs => hs.elim (fun ⟨_, hP⟩ => rP _ _ hP) fun hs => (no hs).elim
      · exact rP _ _ hP
      · exact (no hs).elim
    · exact rP _ _ hP
    · exact (no hs).elim
  -- the start, `new` and `standard`
  have hA0 := (start_at (k := k) h hS (Out := OutK S σ0 pool wp T sc m0) (H := fun _ _ => False) (P := P0 m0)
    (fun _ hp => hp.2) rfl).toRel (rel := rtRel σ0.own)
  refine c0_step (F := False) hp h hA0 (fun s hs => (no hs).elim) fun st1 hm hpc hret => ?_
  refine (new_callIn .rfl h hSn (hnew _ _ _ _ (keep_args h)) hA0 hm hpc hret).bind fun s hs => hs.elim (fun hN => ?_) fun hs => .done _ (.inr hs)
  refine cN_step hp hN fun st2 hm2 hpc2 hret2 => ?_
  exact (std_callIn .rfl h hSd (fun σ => hstd σ _) hN hm2 hpc2 hret2).bind fun s hs => hs.elim (rS _ _) fun hs => .done _ (.inr hs)

/-- `keep_to_windows_tied` with the callees' placed code: `new` and `standard` stop only where one of their own allocations fails. What the stage says of
`transform` (`Tr`) is free, as no call of it is on this way. -/
theorem keep_to_windows_named {Tr : SubSite} {S0 : Nat} (hC : CommitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hmc : MemcpySpec rt S0) (hms : MemsetSpec rt S0) (hmal : MallocSpec rt S0) (hcal : CallocSpec rt S0) (hfree : FreeSpec rt S0) (hb : rt.budget ≤ S0)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hz : Sized m0) {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell 4 sc m0 J) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d) ∧
      ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
        (relK σ0 T sc m0)) ∨ Tied (commitWith Tr k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨-, -, -, he⟩ := commit_fits hb (Nat.le_refl (jobStack S0)) hS
  obtain ⟨_, hpK⟩ := hC.sink.keccakF
  obtain ⟨_, hpI⟩ := hC.f64Inv
  obtain ⟨_, hpG⟩ := hC.frobenius
  have hi : S0 ≤ max S0 ProverX64V3Clmul.Field.Inv.invStack := Nat.le_max_left _ _
  have hs1 := he.standard
  exact keep_to_windows_tied hp h hz he.new (fun nl rw dw lw ha => tied_call commitWith_new
    (new_named hkn (hkn.label (j := 0) rfl) le_rfl hmal hcal (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK) ha)) (by omega)
    (fun σ dim => tied_call commitWith_standard (standard_named hks le_rfl (Nat.le_max_right _ _) (hmal.up hi)
      (hmc.up hi) (hms.up hi) (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega)))) he.runtime hmal hJ

/-- The states that no run from `s0` reaches go from the calls' stops too. -/
private theorem visits_untied {G : Stage} {a : MachineState} {X : Ctx → JPins → Prop} {C : Ctx → JPins → Nat → MachineState → Prop} {B : MachineState → MachineState → Prop} {E : MachineState → Prop} {n : JPins → Nat}
    (h0 : Reaches s0 a) (h : Eventually (step1 Host.exe) (fun s => (∃ cx pin, X cx pin ∧ VisitsRet (C cx pin) B (Tied G s0) E (n pin) s) ∨ Tied G s0 s) a) :
    Eventually (step1 Host.exe) (fun s => (∃ cx pin, X cx pin ∧ VisitsRet (C cx pin) B (StageStop G s0) E (n pin) s) ∨ StageStop G s0 s) a := by
  have go : ∀ cx pin n s, Reaches s0 s → VisitsRet (C cx pin) B (Tied G s0) E n s → VisitsRet (C cx pin) B (StageStop G s0) E n s := by
    intro cx pin n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      exact fun s hs h => ⟨h.1, (eventually_reaches (untied hs h.2)).mono fun r ⟨ht, hr⟩ => ht.imp_left fun ⟨hb, hn⟩ =>
        ⟨hb, (eventually_reaches (untied (hs.trans hr) hn)).mono fun t ⟨ht, hr'⟩ => ht.imp_left (ih t ((hs.trans hr).trans hr'))⟩⟩
  exact (eventually_reaches (untied h0 h)).mono fun t ⟨ht, hr⟩ => ht.imp_left fun ⟨cx, pin, hX, hV⟩ => ⟨cx, pin, hX, go _ _ _ _ (h0.trans hr) hV⟩

/-- **The allocations of `transform`'s claims**: `finish_grow` at `kg` (a scratch), and the closure of the sink's `Once` at `kc` (a level's
counters). -/
@[expose] def transformCalls (kg kc : Nat) : List LibSite := ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kg ++ Once.boxCalls kc

theorem transformCalls_exits {kg kc : Nat} : AllocExits (transformCalls kg kc) := fun s hs =>
  (List.mem_append.mp hs).elim (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits s) (Once.boxCalls_exits s)

/-- **The commitment's run with its calls of `transform`, their returns and its stops named**: from 3267 the run comes to the call for the last window, visits the windows down to
`1` (`VisitsRet`), each call with the premises of `transform` for the one buffer and the builder as the windows before left it, and ends at 3673 with `CommitEnd`
and the direction flag clear; or it is at a stop of `commitStage`, for the run from `s0`: a refused allocation with its cause. The premises are those of
`commit_field_budget`, and that the sizes do not panic. -/
theorem commit_visits_ret {kg kc S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf) (hkg : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    (hkc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0) (hz : Sized m0)
    (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (∃ cx pin, (KeepCtx cx T 4 m0 msg ∧ ∃ σ d, PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d) ∧
      VisitsRet (fun w s => s.pc = Kraken.label! transformLabel ∧ retOf s.data = Host.addrOf (k + 3568) ∧
        ∃ σ lines a, TransformCallAtTo (ClaimNull (Once.boxCalls kc)) rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m0 pin.b w pin.buf σ lines cx pin a s.data) Returned
          (StageStop (commitStage (transformCalls kg kc) k kn ks kf) s0)
          (fun s => s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) (2 ^ pin.b) s) ∨
      StageStop (commitStage (transformCalls kg kc) k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  have htr := transform_named hkg (Once.boxCalls_exits (k := kc)) hC hR hbudget hbc hSw
  obtain ⟨⟨⟨hb, -⟩, -, hmc, -, hms, -, hmal, hcal, hrea, -, hfree, -⟩, -, -⟩ := hR
  obtain ⟨hs, -, -, he⟩ := commit_fits hb hSw hS
  obtain ⟨_, hpD⟩ := hC.progressDrop
  have hr1 := he.runtime
  refine visits_untied h0 ((keep_visits_from (R := fun _ => rt) (W := 2) (Stp0 := Tied (commitStage (transformCalls kg kc) k kn ks kf) s0) (Stp := Tied (commitStage (transformCalls kg kc) k kn ks kf) s0) hp
    (fun _ => .rfl) (fun _ => .rfl) .rfl
    (fun hJ => keep_to_windows_named hC hp hkn hks hmc hms hmal hcal hfree hb hS h hz hJ)
    (fun g hg => ?_) hr1 hfree hr1 hmc he.finish (fun σ st np up ups fp hn m hm => ?_) he.transform (by decide) (by decide)
    (fun _ _ b w buf σ lines cx pin a d hc _ => ?_) h ho
    (keepOpen_named hkc (hP.mono (List.subset_append_left _ _)) hcal hms hmc hb hs.absorb h (by omega) hI)))
  · rcases hg with hg | hg
    · rw [hg]; decide
    · rw [hg.1]; decide
  · exact tied_call (Q := fun m m' => FinishPostCap rt (S0 + 64) σ st np up ups fp m m' ∧ m'.df = false ∧ HoleKept m m') commitWith_finish (fun m (hm : _ ∧ _) => finish_named hkf hpD hrea hfree m hm.1 hm.2) m hm
  · obtain ⟨-, -, -, -, -, hsink, hst, hcomp, hfr, hpre⟩ := hc
    exact tied_place commitWith_transform (htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b w buf) _ _ _ htb hoff
      hsink hst hcomp hfr) d hpre

/-- `commit_visits_ret` without the returns. -/
theorem commit_visits {kg kc S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf) (hkg : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    (hkc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0) (hz : Sized m0)
    (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (∃ cx pin, (KeepCtx cx T 4 m0 msg ∧ ∃ σ d, PinStart rt σ0 T pool wp cell 4 sc m0 pin σ d) ∧
      Visits (fun w s => s.pc = Kraken.label! transformLabel ∧ retOf s.data = Host.addrOf (k + 3568) ∧
        ∃ σ lines a, TransformCallAtTo (ClaimNull (Once.boxCalls kc)) rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m0 pin.b w pin.buf σ lines cx pin a s.data)
          (StageStop (commitStage (transformCalls kg kc) k kn ks kf) s0)
          (fun s => s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) (2 ^ pin.b) s) ∨
      StageStop (commitStage (transformCalls kg kc) k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (commit_visits_ret hP hp hkn hks hkf hkg hkc hR hbudget hbc hSw hS htb hoff h ho hI hz h0).mono fun _ hs => hs.imp_left fun ⟨cx, pin, h1, h2⟩ => ⟨cx, pin, h1, h2.visits⟩

/-- **The commitment's run, each stop a refused allocation**: from 3267 to 3673 with `CommitEnd` and the direction flag clear, or to a stop
of `commitStage`, for the run from `s0`. The premises are those of `commit_field_budget`, and that the sizes do not panic. -/
theorem commit_claims {kg kc S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf) (hkg : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    (hkc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0) (hz : Sized m0)
    (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨
      StageStop (commitStage (transformCalls kg kc) k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (commit_visits hP hp hkn hks hkf hkg hkc hR hbudget hbc hSw hS htb hoff h ho hI hz h0).bind fun _ hs => hs.elim (fun ⟨_, _, _, h⟩ => h.run) fun hs => .done _ (.inr hs)

/-- **The commitment's run with its stops named**: `commit_claims` with any stop entry inside `transform` (`commitPlaces`). -/
theorem commit_named {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0) (hz : Sized m0)
    (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨
      StageStop (commitPlaces k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨_, hkg⟩ := (CommitCode.of_placed hP).finishGrow
  obtain ⟨_, hkc⟩ := (Absorb.AbsorbCode.of_placed (hP.mono (List.subset_append_left _ _))).onceClosure
  exact (commit_claims hP hp hkn hks hkf hkg hkc hR hbudget hbc hSw hS htb hoff h ho hI hz h0).mono fun _ hs =>
    hs.imp_right (·.places transformCalls_exits)

/-- **`commit_named` for the sizes that the build gives** (`CommitSizes`), at a rate of at most `4`. -/
theorem commit_named_sizes {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0)
    (hz : ProverAsm.Contract.Prove.CommitSizes msg m0) (h4 : frameWord m0 136 ≤ 4) (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨
      StageStop (commitPlaces k kn ks kf) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ :=
  commit_named hP hp hkn hks hkf hR hbudget hbc hSw hS htb hoff h ho hI (sized_of_sizes hz h4) h0

end

end

#guard_axioms keep_to_windows_tied
#guard_axioms keep_to_windows_named
#guard_axioms commit_visits_ret
#guard_axioms commit_visits
#guard_axioms commit_claims
#guard_axioms commit_named
#guard_axioms commit_named_sizes

end ProverAsm.Commit.X64.Keep
