module

public import ProverAsm.Commit.X64.Keep.PostRun
public import ProverAsm.Commit.X64.Keep.MerkleModel
public import ProverAsm.Commit.X64.Keep.JMerkle
public import ProverAsm.Commit.X64.Keep.SinkSteps
public import ProverAsm.Contract.Commit.MerklePre
public import ProverAsm.Commit.X64.Keep.JReady

/-!
# `commit_keeping` from its start to its stop

`keep_to_windows` chains the cuts from the start to the first window. `keep_to_call` goes on to the first call of
`transform`. `windows_run` is the loop over the windows: strong induction on the windows left (ghost 48), which
`cL_step`
drops by one and `cT_step` keeps back at `cL`, until `cT` leaves for `cFr` (the plan keeps nothing) or `cC` (the
window copied). `post_run` goes on from there to the stop. `keep_runF` chains
all the cuts: `c0` (`start_at`) to `new`'s call (`c0_step`, `new_call`), `cN` to
`standard`'s (`cN_step`, `std_call`), `cS`, `cQ`, `cR`, `cD` to `cP`, `malloc` to `cM`, `cM` to `cL` with the
pins `J` is taken at, the windows, then `free` and `memcpy` (`cFr`, `cF`) or `cC`, `finish` (`cC`, `cC2`), the
root (`cX`, `cX2`) and the results (`cY`, `cY2`) to the stop 3673 with `CommitEnd`.

The runs carry a fact of the direction flag from `finish`'s return to the stop. They carry `HoleJ`: `J`, and the hole
left alone since the start. The premises on `J` give those on `HoleJ`.

`keepJob` and `keepJ` are the Merkle sink's job and its bytes without the read-only memory. The contract of the fragment
at the job with it, `keep_start` and `keep_spec_image`, is in `Keep/PubStart.lean`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Contract.Commit.Room

set_option Elab.async false

@[expose] public section

/-! ## The hole beside `J` -/

/-- `J`, and the hole left alone since `m0`. -/
def HoleJ (m0 : MachineData) (J : JRel) : JRel := fun os i σ lines d => J os i σ lines d ∧ HoleKept m0 d

section
variable [Host] {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {J : JRel} {j : SinkJob} {Jb : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)}

omit [Host] in
theorem JFrame.hole (h : JFrame σ0 T sc m0 J) : JFrame σ0 T sc m0 (HoleJ m0 J) :=
  fun _ _ _ _ _ _ ⟨hj, hh⟩ hk hs => ⟨h _ _ _ _ _ _ hj hk hs, fun p hp hn => by
    rw [hs p fun hw => none_of_some hn (hw.1.mapped fun _ _ h => h)]
    exact hh p hp hn⟩

theorem JFree.hole (h : JFree rt Sr σ0 T sc m0 J) : JFree rt Sr σ0 T sc m0 (HoleJ m0 J) :=
  fun _ _ _ _ _ _ _ _ _ ⟨hj, hh⟩ h1 h2 h3 h4 h5 hho h6 => ⟨h _ _ _ _ _ _ _ _ _ hj h1 h2 h3 h4 h5 hho h6, hh.trans hho⟩

omit [Host] in
theorem JFinish.hole {lanes : Nat} (h : JFinish σ0 T sc lanes m0 msg J) : JFinish σ0 T sc lanes m0 msg (HoleJ m0 J) :=
  fun bb ev tb b σ lines d h1 h2 hj => h bb ev tb b σ lines d h1 h2 hj.1

theorem JStart.hole {lanes : Nat} {J : JPins → JRel} (h : JStart rt σ0 T pool wp cell lanes sc m0 J) :
    JStart rt σ0 T pool wp cell lanes sc m0 fun pin => HoleJ m0 (J pin) :=
  fun pin σ d hps => ⟨h pin σ d hps, hps.2.2.2.2.2.2.2.2.2⟩

theorem TransformRun.hole (h : TransformRun rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J) :
    TransformRun rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (HoleJ m0 J) :=
  fun b w buf ev tb σ lines d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hj, h11⟩ =>
    h b w buf ev tb σ lines d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hj.1, h11⟩

theorem TransformRunIn.hole {Stp : MachineState → Prop} {rtC rt' : Runtime}
    (h : TransformRunIn Stp rtC rt rt' S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J) :
    TransformRunIn Stp rtC rt rt' S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (HoleJ m0 J) :=
  fun b w buf ev tb σ lines d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hj, h11⟩ =>
    h b w buf ev tb σ lines d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hj.1, h11⟩

theorem SinkReadyAt.hole (h : SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J) :
    SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (HoleJ m0 J) :=
  fun b w buf ev tb σ lines d h1 h2 h3 h4 h5 h6 h7 h8 hj =>
    h b w buf ev tb σ lines d h1 h2 h3 h4 h5 h6 h7 h8 hj.1

theorem SinkFoot.hole (h : SinkFoot σ0 T sc m0 msg j J) : SinkFoot σ0 T sc m0 msg j (HoleJ m0 J) :=
  fun b w buf ev tb σ lines d bs dd h1 h2 h3 hj => h b w buf ev tb σ lines d bs dd h1 h2 h3 hj.1

theorem SinkStep.hole (h : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) :
    SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H (HoleJ m0 J) :=
  fun b w buf ev tb σ σ' lines lines' d d' bs dd h1 h2 h3 h4 h5 h6 h7 hj h8 h9 h10 h11 h12 h13 hho =>
    ⟨h b w buf ev tb σ σ' lines lines' d d' bs dd h1 h2 h3 h4 h5 h6 h7 hj.1 h8 h9 h10 h11 h12 h13 hho, hj.2.trans hho⟩

end

/-! ## The run -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The windows' calls in their order**: `C w` at the call for the window `w`, from which the run comes to the call for the window `w - 1`, and after the
window `1` to `E`; or it stops (`Stp`). -/
def Visits (C : Nat → MachineState → Prop) (Stp E : MachineState → Prop) : Nat → MachineState → Prop
  | 0, s => E s
  | w + 1, s => C (w + 1) s ∧ Eventually (step1 Host.exe) (fun s' => Visits C Stp E w s' ∨ Stp s') s

/-- **The windows' calls and returns in their order**: `C w` at the call for the window `w`, from which the run comes to a state `r` with `B` from the call to
it, its return; from there it comes to the call for the window `w - 1`, and after the window `1` to `E`. It may stop (`Stp`) on each way. -/
def VisitsRet (C : Nat → MachineState → Prop) (B : MachineState → MachineState → Prop) (Stp E : MachineState → Prop) : Nat → MachineState → Prop
  | 0, s => E s
  | w + 1, s => C (w + 1) s ∧ Eventually (step1 Host.exe) (fun r =>
      (B s r ∧ Eventually (step1 Host.exe) (fun s' => VisitsRet C B Stp E w s' ∨ Stp s') r) ∨ Stp r) s

theorem VisitsRet.visits {C : Nat → MachineState → Prop} {B : MachineState → MachineState → Prop} {Stp E : MachineState → Prop} :
    ∀ {n : Nat} {s : MachineState}, VisitsRet C B Stp E n s → Visits C Stp E n s
  | 0, _, h => h
  | _ + 1, _, h => ⟨h.1, h.2.bind fun _ hr => hr.elim (fun hr => hr.2.mono fun _ hs => hs.imp_left VisitsRet.visits) fun hs => .done _ (.inr hs)⟩

theorem VisitsRet.map {C C' : Nat → MachineState → Prop} {B : MachineState → MachineState → Prop} {Stp E : MachineState → Prop} (hC : ∀ w s, C w s → C' w s) :
    ∀ {n : Nat} {s : MachineState}, VisitsRet C B Stp E n s → VisitsRet C' B Stp E n s
  | 0, _, h => h
  | _ + 1, _, h => ⟨hC _ _ h.1, h.2.mono fun _ hr => hr.imp_left fun ⟨hb, hr⟩ => ⟨hb, hr.mono fun _ hs => hs.imp_left (VisitsRet.map hC)⟩⟩

/-- **A return of the call at `c`**, to its return address. -/
def Returned (c r : MachineState) : Prop := r.pc = retOf c.data ∧ rspOf r.data = rspOf c.data + 8#64

theorem Visits.run {C : Nat → MachineState → Prop} {Stp E : MachineState → Prop} : ∀ {n : Nat} {s : MachineState}, Visits C Stp E n s →
    Eventually (step1 Host.exe) (fun s => E s ∨ Stp s) s
  | 0, _, h => .done _ (.inl h)
  | _ + 1, _, h => h.2.bind fun _ hs => hs.elim Visits.run fun hs => .done _ (.inr hs)

/-- Each call's facts may use that the run from the first state comes to it. -/
theorem Visits.map {C C' : Nat → MachineState → Prop} {Stp Stp' E : MachineState → Prop} (hC : ∀ w s, C w s → C' w s) (hS : ∀ s, Stp s → Stp' s) :
    ∀ {n : Nat} {s : MachineState}, Visits C Stp E n s → Visits C' Stp' E n s
  | 0, _, h => h
  | _ + 1, _, h => ⟨hC _ _ h.1, h.2.mono fun _ hs => hs.imp (Visits.map hC hS) (hS _)⟩

/-- **The windows with their calls**: from `cL` with `n` windows left, the run comes to the call for the window `n`, returns from it, and then to the call for
`n - 1`, to `1`, and then to `E`, or to a stop `Stp`. `hend` is the run from the loop's exits, `cFr` (the plan keeps nothing) and `cC` (the window copied). `R i` is the runtime with `i` windows left,
and `transform` takes it from `R (i + 1)` to `R i`, its premises at `rt`. Each invariant is weaker with fewer windows left. -/
theorem windows_visits {Stp : MachineState → Prop} {R : Nat → Runtime} (hw : ∀ i, Weaker (R i) rt)
    (hR : ∀ i, Weaker (R (i + 1)) (R i)) (hp : Placed code k) {Sr Sm Ss : Nat} (hSr : Sr + 8 ≤ S) (hSm : Sm + 8 ≤ S)
    (hmc : ∀ i, MemcpySpec (R i) Sm)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel} (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (hJT : SinkFoot σ0 T sc m0 msg j J) (hJS : ∀ i, SinkStep (R i) Sr σ0 T pool wp cell sc m0 msg j H J) (n : Nat)
    (htr : ∀ i < n, TransformRunIn Stp (R (i + 1)) rt (R i) S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (h : CommitPre (R n) S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {E : MachineState → Prop} (hend : ∀ s, ((∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr (R 0) σ0 T pool wp cell sc m0 J) g' s
          (relK σ0 T sc m0)) ∨
        ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC (R 0) σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0)) → Eventually (step1 Host.exe) (fun s => E s ∨ Stp s) s) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL (R n) σ0 T pool wp cell sc m0 J) g st
        (relK σ0 T sc m0) →
      Eventually (step1 Host.exe) (VisitsRet (fun w s => s.pc = Kraken.label! transformLabel ∧ retOf s.data = Host.addrOf (k + 3568) ∧
        ∃ b buf ev tb σ lines, CallAt rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J b w buf ev tb σ lines s.data) Returned Stp E n) st := by
  have h0 : ∀ n, Weaker (R n) (R 0) := fun n => by
    induction n with
    | zero => exact .rfl
    | succ n hn => exact (hR n).trans hn
  induction n with
  | zero =>
    intro g st hn hA
    obtain ⟨-, -, -, -, -, -, -, -, h0, -⟩ := hA.p
    omega
  | succ n ih =>
    intro g st hn hA
    refine (cL_visit (hw _) (hR n) hp h hSr (htr n (Nat.lt_succ_self n)) hJF hJR hJT (hJS n) hA).mono
      fun c ⟨hpc, hret, ⟨b, ev, tb, σ, lines, _, hc⟩, hrun⟩ => ⟨⟨hpc, hret, b, g 42, ev, tb, σ, lines, hn ▸ hc⟩, hrun.mono fun s hs => hs.imp_left fun ⟨g', hT, hg', hsp⟩ => ⟨⟨hT.pc.trans hret.symm, hsp⟩, ?_⟩⟩
    refine (cT_step hp (h.weak (hR n)) hSm (hmc n) hJF hT).bind fun s' hs' => ?_
    rcases hs' with ⟨g'', hL, he⟩ | ⟨h48, g'', hr⟩ | ⟨h48, g'', hr⟩
    · exact (ih (fun i hi => htr i (Nat.lt_succ_of_lt hi)) (h.weak (hR n)) (by rw [he]; omega) hL).mono fun _ => .inl
    · obtain rfl : n = 0 := by omega
      exact hend _ (.inl ⟨_, hr⟩)
    · obtain rfl : n = 0 := by omega
      exact hend _ (.inr ⟨_, hr⟩)

/-- **The windows**: from `cL` with `n` windows left to `cFr` (the plan keeps nothing) or `cC` (the window copied), or a
stop of `transform` (`Stp`). `R i` is the runtime with `i` windows left, and `transform` takes it from `R (i + 1)` to
`R i`, its premises at `rt`. Each invariant is weaker with fewer windows left. -/
theorem windows_runIn {Stp : MachineState → Prop} {R : Nat → Runtime} (hw : ∀ i, Weaker (R i) rt)
    (hR : ∀ i, Weaker (R (i + 1)) (R i)) (hp : Placed code k) {Sr Sm Ss : Nat} (hSr : Sr + 8 ≤ S) (hSm : Sm + 8 ≤ S)
    (hmc : ∀ i, MemcpySpec (R i) Sm)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel} (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (hJT : SinkFoot σ0 T sc m0 msg j J) (hJS : ∀ i, SinkStep (R i) Sr σ0 T pool wp cell sc m0 msg j H J) (n : Nat)
    (htr : ∀ i < n, TransformRunIn Stp (R (i + 1)) rt (R i) S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (h : CommitPre (R n) S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL (R n) σ0 T pool wp cell sc m0 J) g st
        (relK σ0 T sc m0) →
      Eventually (step1 Host.exe) (fun s =>
        ((∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr (R 0) σ0 T pool wp cell sc m0 J) g' s
          (relK σ0 T sc m0)) ∨
        ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC (R 0) σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0)) ∨ Stp s) st := by
  intro g st hn hA
  exact (windows_visits hw hR hp hSr hSm hmc hJF hJR hJT hJS n htr h (fun s hs => .done s (.inl hs)) hn hA).bind fun _ h => h.visits.run

/-- `windows_runIn` at one runtime, with each stop. -/
theorem windows_run (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {Sr Sm Ss : Nat} (hSr : Sr + 8 ≤ S) (hSm : Sm + 8 ≤ S)
    (hmc : MemcpySpec rt Sm)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (htr : TransformRun rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J) (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (hJT : SinkFoot σ0 T sc m0 msg j J) (hJS : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st
        (relK σ0 T sc m0) →
      Eventually (step1 Host.exe) (fun s =>
        ((∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g' s
          (relK σ0 T sc m0)) ∨
        ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC rt σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0)) ∨ AtStop s) st :=
  windows_runIn (R := fun _ => rt) (fun _ => .rfl) (fun _ => .rfl) hp hSr hSm (fun _ => hmc) hJF hJR hJT (fun _ => hJS) n
    (fun _ _ => htr.toIn) h

/-- **The callees from the start to the windows**, from the runtime `rt1` to `rt`: `new`, `standard` and the window's
`malloc`, each with the runtime before and after it, its exact stops, and a stack in the fragment's `S`. A failed
allocation stops a run only if `F` holds. -/
def KeepCallees (rt1 rt : Runtime) (F : Prop) (S lanes : Nat) (m0 : MachineData) : Prop :=
  ∃ (rt2 rt3 : Runtime) (Sn Sd Sa : Nat), Weaker rt1 rt2 ∧ Weaker rt2 rt3 ∧ Weaker rt3 rt ∧
    (Sn + 8 ≤ S ∧ NewSpecAt rt1 rt2 F Sn lanes (2 ^ codeLogOf m0)) ∧
    (Sd + 8 ≤ S ∧ StandardSpecAt rt2 rt3 F Sd (codeLogOf m0)) ∧
    Sa + 8 ≤ S ∧ ∀ b ≤ 1, MallocTo rt3 rt F Sa (8 * winWords m0 b)

theorem KeepCallees.weaker {rt1 : Runtime} {F : Prop} {lanes : Nat} (h : KeepCallees rt1 rt F S lanes m0) :
    Weaker rt1 rt :=
  let ⟨_, _, _, _, _, h1, h2, h3, _⟩ := h
  fun σ d hi => h3 σ d (h2 σ d (h1 σ d hi))

theorem winWords_pos (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (b : Nat) :
    0 < 8 * winWords m0 b :=
  Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (log_rw_pos h).2)

/-- The callees at one runtime, where each allocation can fail. -/
theorem KeepCallees.const (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {lanes Sn Sd Sa : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn lanes nl) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) :
    KeepCallees rt rt True S lanes m0 :=
  ⟨rt, rt, Sn, Sd, Sa, .rfl, .rfl, .rfl, ⟨hSn, hnew _⟩, ⟨hSd, hstd _⟩, hSa,
    fun b _ => mallocTo_of hmal (winWords_pos h b)⟩

/-- **From the start to the windows**: from `CommitPre` at 3267 to `cL`, with the pins `J` is taken at. The run stops
only
if an allocation fails, and only where `F` lets it, or if the start's sizes are not `Sized` (`KeepStop`). The callees
are `new`, `standard` and `malloc` (`KeepCallees`). No code on this path dispatches or calls `transform`. -/
theorem keep_to_windows (hp : Placed code k) {rt1 : Runtime} {F : Prop}
    (h : CommitPre rt1 S σ0 T pool wp cell sc proveCommitLoc msg m0) {lanes : Nat}
    (hc : KeepCallees rt1 rt F S lanes m0)
    {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
      ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
        (relK σ0 T sc m0)) ∨ KeepStop F m0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨rt2, rt3, Sn, Sd, Sa, hw1, hw2, hw3, ⟨hSn, hnew⟩, ⟨hSd, hstd⟩, hSa, hmal⟩ := hc
  have hS : 8 ≤ S := by omega
  have h2 := h.weak hw1
  have h3 := h2.weak hw2
  have h4 := h3.weak hw3
  have stop : ∀ s, KeepStop F m0 s → Eventually (step1 Host.exe) (fun s =>
      (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
        ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
          (relK σ0 T sc m0)) ∨ KeepStop F m0 s) s :=
    fun s hs => .done _ (.inr hs)
  -- `cP` to `cL`, through `malloc` and the pins
  have rP : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt3 σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ KeepStop F m0 s) st := fun g st hA =>
    (cP_step (F := F) hw3 hp h3 hSa hmal hA).bind fun s hs => hs.elim (fun ⟨_, hM⟩ => cM_step (F := F) hp h4 hS hJ hM)
      (stop s)
  -- `cS` to `cP`: the shape and the plan
  have rS : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt3 σ0 T pool wp cell sc lanes m0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) (fun s =>
        (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
          ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g s
            (relK σ0 T sc m0)) ∨ KeepStop F m0 s) st := fun g st hA => by
    refine (cS_step (F := F) hp h3 hS hA).bind fun s hs => hs.elim (fun ⟨_, hQ⟩ => ?_) (stop s)
    refine (cQ_step (F := F) hp h3 hS hQ).bind fun s hs => ?_
    rcases hs with ⟨_, hR⟩ | ⟨_, hP⟩ | hs
    · refine (cR_step (F := F) hp h3 hS hR).bind fun s hs => ?_
      rcases hs with ⟨_, hD⟩ | ⟨_, hP⟩ | hs
      · exact (cD_step (F := F) hp h3 hS hD).bind fun s hs => hs.elim (fun ⟨_, hP⟩ => rP _ _ hP) (stop s)
      · exact rP _ _ hP
      · exact stop s hs
    · exact rP _ _ hP
    · exact stop s hs
  -- the start, `new` and `standard`
  have hA0 := (start_at (k := k) h hS (Out := OutK S σ0 pool wp T sc m0) (H := fun _ _ => False) (P := P0 m0)
    (fun _ hp => hp.2) rfl).toRel (rel := rtRel σ0.own)
  refine c0_step (F := F) hp h hA0 (fun s hs => .inr hs) fun st1 hm hpc hret => ?_
  refine (new_call (F := F) hw1 h hSn hnew hA0 hm hpc hret).bind fun s hs => hs.elim (fun hN => ?_) (stop s)
  refine cN_step hp hN fun st2 hm2 hpc2 hret2 => ?_
  exact (std_call (F := F) hw2 h2 hSd hstd hN hm2 hpc2 hret2).bind fun s hs => hs.elim (rS _ _) (stop s)

/-- **`commit_keeping` from its start to its stop**: from `CommitPre` at directive 3267, under the callees'
contracts (each with `8` bytes of stack less than the fragment's), `CommitEnd` at 3673 with
`E` of the direction flag, `finish`'s (`FinishSpecH`), or a stop. `J` is the
builder's state through the windows, at the pins `cM` fixes (`JStart`; `JFrame`, `JFree`, `JFinish` at pins with
an entry), with a sink job for each pin that `transform` runs with (`TransformRun`) and whose clauses `J` gives
(`SinkReadyAt`, `SinkFoot`, `SinkStep`). -/
theorem keep_runF {E : Bool → Prop} (hp : Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn lanes nl) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec rt Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpecH rt Sx lanes E)
    (hSr : Sr + 8 ≤ S)
    {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J)
    (hJF : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → JFrame σ0 T sc m0 (J pin))
    (hJE : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → JFree rt Sf σ0 T sc m0 (J pin))
    (hJX : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      JFinish σ0 T sc lanes m0 msg (J pin))
    (hsk : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → ∃ j Jb H,
      TransformRun rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧
      SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧ SinkFoot σ0 T sc m0 msg j (J pin) ∧
      SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H (J pin)) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ E s.data.df) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have stop : ∀ s, AtStop s → Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ E s.data.df) ∨ AtStop s) s :=
    fun s hs => .done _ (.inr hs)
  -- the windows to the stop
  refine (keep_to_windows hp h (.const h hSn hnew hSd hstd hSa hmal) hJ.hole).bind fun s hs =>
    hs.elim (fun ⟨pin, hps, _, hL⟩ => ?_) fun hs => stop s hs.1
  obtain ⟨j, Jb, H, htr, hJR, hJT, hJS⟩ := hsk pin hps
  have hJF' := (hJF pin hps).hole
  refine (windows_run hp h hSr hSm hmc htr.hole hJF' hJR.hole hJT.hole hJS.hole _ rfl hL).bind
    fun s hs => ?_
  rcases hs with hs | hs
  · exact post_run Weaker.rfl hp h hSf hfree hSm hmc hSx (hfn.toIn _) hJF' (hJE pin hps).hole (hJX pin hps).hole
      (fun _ _ _ _ _ h => h.2) hs
  · exact stop s hs

/-- **From the start to the first call of `transform`**: the state at its entry is `CallAt` for the sink's job of the
pins, or the run stops (`KeepStop`). The call's facts are at `rt`. The callees leave the runtime `rt2`, whose invariant
holds there too and can say how much room the heap has. -/
theorem keep_to_call (hp : Placed code k) {rt1 rt2 : Runtime} {F : Prop} (hw : Weaker rt2 rt)
    (h : CommitPre rt1 S σ0 T pool wp cell sc proveCommitLoc msg m0) {lanes Sr Ss : Nat}
    (hc : KeepCallees rt1 rt2 F S lanes m0) (hSr : Sr + 8 ≤ S)
    {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J)
    (hJF : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → JFrame σ0 T sc m0 (J pin))
    {Q : MachineData → Prop}
    (hsk : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → ∃ j Jb H,
      SinkReadyAt S rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧
      ∀ b w buf ev tb σ lines d, CallAt rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (J pin) b w buf ev tb σ lines d →
        Q d) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧ Q s.data ∧ ∃ σ, rt2.Inv σ s.data.dmem) ∨ KeepStop F m0 s)
        ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (keep_to_windows hp h hc fun pin σ d hps => hJ pin σ d (hps.weak hw)).bind fun _ hs => hs.elim
    (fun ⟨pin, ⟨σ, d, hps⟩, _, hL⟩ =>
      have hps := ⟨σ, d, hps.weak hw⟩
      have ⟨_, _, _, hJR, hQ⟩ := hsk pin hps
      (cL_call_room hw hp (h.weak hc.weaker) hSr (hJF pin hps) hJR hL).mono
        fun _ ⟨h1, h2, _, _, _, _, _, _, _, hc, hi⟩ => .inl ⟨h1, h2, hQ _ _ _ _ _ _ _ _ hc, _, hi⟩)
    fun hs => .done _ (.inr hs)

#guard_axioms windows_visits
#guard_axioms windows_runIn
#guard_axioms windows_run
#guard_axioms keep_to_windows
#guard_axioms keep_to_call
#guard_axioms keep_runF

end

/-! ## The job -/

section
variable [Host]

/-- The finished rows of the block from row `f` of `2^k` rows, `k` the block log (`blockRows` of `keepArgs`). -/
def keepBlk (T : Nat) (m0 : MachineData) (msg : List K) : Nat → List K :=
  blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) (keepLog T m0)
    (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)))

/-- **The Merkle sink's job at the blocks `pin`**: the builder at `1344(%rsp)`, its nodes at `pin.np` and
counters at `pin.ups`, the flags' bytes `keepArena`, the claims' effect with the model's flags at `a`, `Pre`
`MerklePre` with the windows' tasks and the blocks' finished rows. -/
noncomputable abbrev keepJob (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) : SinkJob :=
  merkleJob (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (merkleEff cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) a)
    (MerklePre cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepBlk T m0 msg))

/-- **The Merkle sink's job's bytes at the blocks `pin`** (`merkleJ`): the builder's own memory at `1344(%rsp)`,
its nodes at `pin.np`, its units' slices at `pin.up` and its counters at `pin.ups`, and the header words the
claims write. -/
abbrev keepJ (m0 : MachineData) (lanes : Nat) (pin : JPins) : BitVec 64 → Prop :=
  merkleJ (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut []

end

end

end ProverAsm.Commit.X64.Keep
