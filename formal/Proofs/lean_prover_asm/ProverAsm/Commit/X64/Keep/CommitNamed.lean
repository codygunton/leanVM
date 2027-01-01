module

public import ProverAsm.Commit.X64.Keep.RunRoom
public import ProverAsm.Commit.X64.Keep.CommitField
public import ProverAsm.Runtime.X64.CommitStage
public import ProverAsm.Layout.X64.Build.Named
public import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Commit.X64.Keep.FinishPlaced
import ProverAsm.Keccak.X64.Scalar
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# The commitment's stops with their places

`commit_named`: from the commitment's start (3267) the run reaches 3673 with `CommitEnd`, or a named stop of `commitPlaces`:

- the window's `malloc` (3496) returned null, and the run is at `handle_error`. This stop has its cause;
- or a stop inside a call of `new`, `standard`, `transform` or `finish` that the run makes: the callee and the entry of the stop, not the
  call that failed.

The run may start earlier, at any state `s0` from which a possible run comes to the commitment's start. The sizes
are such that the code does not panic (`Sized`).

The proof takes the stops as "a named stop, or a state that no run from `s0` reaches" (`Tied`). At a callee's entry the second part ends the run, if
no run from `s0` comes there. Else the callee's contract gives the run to its stop. At the end the second part is gone.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room LeanVM.Parameters
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Layout.X64.Build (Runs.reaches)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)
open ProverX64V3Clmul.Prove.CpuProveExecution

public section

/-! ## Runs -/

section
variable [Host] {G : Stage} {s0 a b c : MachineState}

theorem _root_.ProverAsm.Runtime.Reaches.trans (h : Reaches a b) (h' : Reaches b c) : Reaches a c := by
  induction h with
  | refl a => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- A run that surely ends in `Q` ends there at a state that it reaches. -/
theorem eventually_reaches {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q a) :
    Eventually (step1 Host.exe) (fun s => Q s ∧ Reaches a s) a :=
  (eventually_runsBy (R := fun _ => False) (fun _ h => h.elim) h).mono fun _ h => ⟨h.1, Runs.reaches h.2⟩

/-- **A named stop of `G` from `s0`, or a state that no run from `s0` reaches.** -/
@[expose] def Tied (G : Stage) (s0 s : MachineState) : Prop := StageStop G s0 s ∨ ¬ Reaches s0 s

/-- **A callee of the stage with the place of its stops**: a run from its entry `a` to `Q` or to a stop `E` comes to `Q` or to a tied stop. -/
theorem tied_call {l : Label} {E E' : MachineState → Prop} (hm : SubSite.place l E ∈ G.subs) (hE : ∀ s, E' s → E s) (ha : a.pc = Kraken.label! l)
    {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) (fun s => Q s ∨ E' s) a) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ Tied G s0 s) a := by
  by_cases hr : Reaches s0 a
  · exact (eventually_reaches h).mono fun s ⟨hs, hrs⟩ => hs.imp_right fun hs => .inl (.sub hm hr ha ⟨hrs, hE s hs⟩)
  · exact .done _ (.inr (.inr hr))

/-- The states that no run from `s0` reaches go at the end, for a run from a state that `s0` reaches. -/
theorem untied {Q : MachineState → Prop} (h0 : Reaches s0 a) (h : Eventually (step1 Host.exe) (fun s => Q s ∨ Tied G s0 s) a) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ StageStop G s0 s) a :=
  (eventually_reaches h).mono fun _ ⟨hs, hr⟩ => hs.imp_right fun hs => hs.resolve_right fun hn => hn (h0.trans hr)

end

/-! ## The callees' places -/

section
variable [Host] {k : Nat}

theorem place_new : SubSite.place newLabel AllocStop ∈ (commitPlaces k).subs := by
  have h : ¬ newLabel = transformLabel := by decide
  simp only [commitPlaces, commitSubs, List.mem_cons, ite_eq_right h, true_or, or_true]

theorem place_standard : SubSite.place standardLabel AllocStop ∈ (commitPlaces k).subs := by
  have h : ¬ standardLabel = transformLabel := by decide
  simp only [commitPlaces, commitSubs, List.mem_cons, ite_eq_right h, true_or, or_true]

theorem place_transform : SubSite.place transformLabel AtStop ∈ (commitPlaces k).subs := by
  simp only [commitPlaces, commitSubs, List.mem_cons, ite_true, true_or, or_true]

theorem place_finish : SubSite.place finishLabel AllocStop ∈ (commitPlaces k).subs := by
  have h : ¬ finishLabel = transformLabel := by decide
  simp only [commitPlaces, commitSubs, List.mem_cons, ite_eq_right h, true_or, or_true]

end

/-! ## The run -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {s0 : MachineState}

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

/-- `KeepStop True` for sizes that do not panic is a failed allocation. -/
theorem KeepStop.alloc {m0 : MachineData} (hz : Sized m0) {s : MachineState} (h : KeepStop True m0 s) : AllocStop s :=
  h.2.elim And.right fun h => absurd hz h

/-- **The window's `malloc`**: from its call, a null answer is kept with the run, and a call that no run from `s0` reaches ends here. -/
theorem malloc_tied {Sa n : Nat} (hmal : MallocSpec rt Sa) (hn : 0 < n) {σ : RtState} {m : MachineData}
    (hm : RtPre rt Sa σ m ∧ (reg m .rdi).toNat = n ∧ CallRule m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      ((∃ σ', Allocated rt Sa σ σ' m s.data (reg s.data .rax) n (MallocAligned n)) ∧ s.data.df = false) ∧
        rspOf s.data = rspOf m + 8#64 ∧ Reaches s0 ⟨m, Kraken.label! "malloc"⟩ ∧ Reaches ⟨m, Kraken.label! "malloc"⟩ ⟨s.data, retOf m⟩) ∨
      Tied (commitPlaces k) s0 s) ⟨m, Kraken.label! "malloc"⟩ := by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! "malloc"⟩
  · refine (eventually_reaches (mallocTo_of hmal hn σ m hm)).mono fun s ⟨⟨h1, h2, ⟨h3, _⟩, h4⟩, hrs⟩ => .inl ⟨h1, h2, ⟨h3, h4⟩, h2, hr, ?_⟩
    rw [← h1]
    exact hrs
  · exact .done _ (.inr (.inr hr))

/-- **From the start to the windows**, the stops tied to `s0`. -/
theorem keep_to_windows_tied {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hz : Sized m0) {lanes Sn Sd Sa : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn lanes nl) (hSd : Sd + 8 ≤ S) (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
      ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
        (relK σ0 T sc m0)) ∨ Tied (commitPlaces k) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have no : ∀ {s}, KeepStop False m0 s → False := fun h => h.2.elim And.left fun h => h hz
  -- `cP` to `cL`, through `malloc` and the pins
  have rP : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ Tied (commitPlaces k) s0 s) st := fun g st hA => by
    refine (cP_stepIn (X := fun c r => rspOf r = rspOf c + 8#64 ∧ Reaches s0 ⟨c, Kraken.label! "malloc"⟩ ∧
      Reaches ⟨c, Kraken.label! "malloc"⟩ ⟨r, retOf c⟩) .rfl hp h hSa (fun _ _ h => absurd hz h)
      (fun b _ σ m hm => malloc_tied hmal (winWords_pos h b) hm.1) hA).bind fun s hs => hs.elim (fun ⟨g', hM⟩ => ?_) fun hs => .done _ (.inr hs)
    obtain ⟨c, hret, ⟨hrsp, hc, hr⟩, hg⟩ := hM.p.2
    have hpc : s.pc = Host.addrOf (k + cM.i) := hM.pc
    have hM' := At2.weaken hM fun h => h.1
    by_cases h42 : g' 42 = 0#64
    · refine (eventually_reaches (cM_stepIn (Stp := FailStop) hp h hS hJ hM' fun _ _ h => h)).mono fun st ⟨hs, hrs⟩ => hs.imp_right fun hs => .inl ?_
      refine .lib commitStage_malloc hs ⟨⟨c, Kraken.label! "malloc"⟩, s, ⟨hc, rfl, hret⟩, ?_, hpc, hrsp, hg.symm.trans h42, trivial, hrs⟩
      have e : (⟨s.data, retOf c⟩ : MachineState) = s := by rw [hret, ← hpc]
      rwa [e] at hr
    · exact cM_stepIn hp h hS hJ hM' fun h0 => absurd h0 h42
  -- `cS` to `cP`: the shape and the plan, with no stop
  have rS : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ Tied (commitPlaces k) s0 s) st := fun g st hA => by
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
  refine (tied_call place_new (fun _ => KeepStop.alloc hz) hpc (new_call (F := True) .rfl h hSn (hnew _) hA0 hm hpc hret)).bind fun s hs =>
    hs.elim (fun hN => ?_) fun hs => .done _ (.inr hs)
  refine cN_step hp hN fun st2 hm2 hpc2 hret2 => ?_
  exact (tied_call place_standard (fun _ => KeepStop.alloc hz) hpc2 (std_call (F := True) .rfl h hSd (hstd _) hN hm2 hpc2 hret2)).bind fun s hs =>
    hs.elim (rS _ _) fun hs => .done _ (.inr hs)

/-- **The commitment's run with its stops placed**: from 3267 to 3673 with `CommitEnd` and the direction flag clear, or to a stop of
`commitPlaces`, for the run from `s0`. The premises are those of `commit_field_budget`, and that the sizes do not panic. -/
theorem commit_named {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} (hP : CodePlaced commitCode) (hp : Placed code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0) (hI : ImageSource S σ0 T cell sc m0) (hz : Sized m0)
    (h0 : Reaches s0 ⟨m0, Host.addrOf (k + 3267)⟩) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨
      StageStop (commitPlaces k) s0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  have htr := transform_code hC hR hbudget hbc hSw
  obtain ⟨⟨⟨hb, -⟩, -, hmc, -, hms, -, hmal, hcal, hrea, -, hfree, -⟩, -, -⟩ := hR
  obtain ⟨hs, -, -, he⟩ := commit_fits hb hSw hS
  obtain ⟨_, hpN⟩ := hC.builderNew
  obtain ⟨_, hpK⟩ := hC.sink.keccakF
  obtain ⟨_, hpS⟩ := hC.standard
  obtain ⟨_, hpI⟩ := hC.f64Inv
  obtain ⟨_, hpG⟩ := hC.frobenius
  obtain ⟨_, hpF⟩ := hC.builderFinish
  obtain ⟨_, hpD⟩ := hC.progressDrop
  have hi : S0 ≤ max S0 ProverX64V3Clmul.Field.Inv.invStack := Nat.le_max_left _ _
  have hs1 := he.standard
  have hr1 := he.runtime
  have hfin := finishSpecHIn_placed (Full := True) (n := finBytes m0) .rfl hpF hpD
    (reallocTo_of hrea (finBytes_pos h)) hfree
  refine untied h0 ((keep_run_from (R := fun _ => rt) (W := 2) (Stp0 := Tied (commitPlaces k) s0) (Stp := Tied (commitPlaces k) s0) hp
    (fun _ => .rfl) (fun _ => .rfl) .rfl
    (fun hJ => keep_to_windows_tied hp h hz he.new (Merkle.new_specT hpN (hpN.label (j := 0) rfl) le_rfl hmal hcal
      (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK)) (by omega) (Standard.standard_specT hpS le_rfl (Nat.le_max_right _ _) (hmal.up hi)
        (hmc.up hi) (hms.up hi) (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega))) hr1 hmal hJ)
    (fun g hg => ?_) hr1 hfree hr1 hmc he.finish (fun σ st np up ups fp hn m hm => ?_) he.transform (by decide) (by decide)
    (fun _ _ b w buf σ lines cx pin a d hc _ => ?_) h ho
    (keepOpen_image (hP.mono (List.subset_append_left _ _)) hcal hms hmc hb hs.absorb h (by omega) hI)).mono fun _ hs => hs.imp_right or_self_iff.mp)
  · rcases hg with hg | hg
    · rw [hg]; decide
    · rw [hg.1]; decide
  · exact tied_call place_finish (fun _ h => h.2.2) rfl (hfin σ st np up ups fp hn m hm)
  · obtain ⟨-, -, -, -, -, hsink, hst, hcomp, hfr, hpre⟩ := hc
    exact tied_call place_transform (fun _ h => h) rfl (htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b w buf) _ _ _ htb hoff
      hsink hst hcomp hfr d hpre)

end

end

#guard_axioms keep_to_windows_tied
#guard_axioms commit_named

end ProverAsm.Commit.X64.Keep
