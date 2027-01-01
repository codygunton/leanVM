module

public import ProverAsm.Commit.X64.Keep.PubStart
import ProverAsm.Heavy

/-!
# `commit_keeping` from its start to its stop, with the room of the heap

`keep_run_room` is the run from 3267 to 3673 where each call that allocates takes the runtime to another one with a
weaker invariant. The invariants can say how much room the heap has. So the run's stops are exact: `KeepStop F` up to
the first call of `transform`, and after it the stops `Stp` of `transform` and `finish`. A host where these exclude each
stop has the run with no stop.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room LeanVM.Parameters

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

omit [Host] in
/-- The flag of the plan is `0` or `1`. -/
private theorem flag_le {T : Nat} {m0 : MachineData} {g : Nat → BitVec 64} (h : FlagOk T m0 g) : (g 38).toNat ≤ 1 :=
  h.elim (fun e => by rw [e]; decide) fun e => by rw [e.1]; decide

/-- The facts at the loop's head for a weaker `J`. -/
private theorem PL.mono {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 : MachineData} {J J' : JRel}
    (hJ : ∀ os i σ lines d, J os i σ lines d → J' os i σ lines d) {g : Nat → BitVec 64} {d : MachineData} (h : PL rt σ0 T pool wp cell sc m0 J g d) :
    PL rt σ0 T pool wp cell sc m0 J' g d :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, σ, lines, ev, tb, b2, b3, b4, b5, b6, b7⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, σ, lines, ev, tb, b2, b3, b4, b5, b6, hJ _ _ _ _ _ b7⟩

/-- **The window's buffer and the flag are the pins'**, if the blocks that the loop holds are. -/
private theorem win_pin {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {pin : JPins} {b : Nat} {buf ev tb : BitVec 64} (hb : b ≤ 1) (hp : pin.b ≤ 1)
    (he : otherBlocks m0 (buf, 8 * winWords m0 b) ev tb = pin.os m0) : b = pin.b ∧ buf = pin.buf := by
  obtain ⟨hL, -, hρ, hrw, -⟩ := plan_vals h
  have h1 := Prod.mk.inj (List.cons.inj he).1
  have h2 : 2 ^ (codeLogOf m0 - b) * rwOf m0 = 2 ^ (codeLogOf m0 - pin.b) * rwOf m0 := Nat.eq_of_mul_eq_mul_left (by decide) h1.2
  have h3 := Nat.pow_right_injective (Nat.le_refl 2) (Nat.eq_of_mul_eq_mul_right (by omega) h2)
  exact ⟨by omega, h1.1⟩

/-- `J` with the hole's part is `J`. -/
private theorem CallAt.unhole {Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel} {b w : Nat} {buf ev tb : BitVec 64} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (h : CallAt rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (HoleJ m0 J) b w buf ev tb σ lines d) :
    CallAt rt S Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J b w buf ev tb σ lines d :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2.1, b3⟩

/-- **`commit_keeping` from one start with its calls of `transform`, the way to the first window a parameter** (3267 to 3673): `hto` is the run from the start to
the head of the loop over the windows (`cL`), with its own stops `Stp0`, for each `J` that holds there. Then the run visits the `2 ^ pin.b` windows from the
last one down (`VisitsRet`): at each call the premises of `transform` hold (`TransformCallAt`), for the same buffer, and after the window `1` the run ends in
`CommitEnd`. It stops in `Stp`. The runtimes are those of `keep_run_room`. -/
theorem keep_visits_from (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime}
    {rtF : Runtime} {Stp0 Stp StpS : MachineState → Prop} (hw : ∀ i, Weaker (R i) rt)
    (hR : ∀ i, Weaker (R (i + 1)) (R i)) (hwF : Weaker (R 0) rtF) {lanes W Sf Sm Sx Sr Ss : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hto : ∀ {J : JPins → JRel}, JStart (R W) σ0 T pool wp cell lanes sc m0 J → Eventually (step1 Host.exe) (fun s =>
      (∃ pin, (∃ σ d, PinStart (R W) σ0 T pool wp cell lanes sc m0 pin σ d) ∧
        ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL (R W) σ0 T pool wp cell sc m0 (J pin)) g s
          (relK σ0 T sc m0)) ∨ Stp0 s) ⟨m0, Host.addrOf (k + 3267)⟩)
    (hW : ∀ g, FlagOk T m0 g → 2 ^ (g 38).toNat ≤ W)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec (R 0) Sf) (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec (R 0) Sm) (hSx : Sx + 8 ≤ S)
    (hfin : FinishSpecHIn Stp (R 0) rtF Sx lanes (finBytes m0) (· = false)) (hSr : Sr + 8 ≤ S)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (htr : ∀ i < W, TransformOnceTo StpS Stp (R (i + 1)) rt (R i) Sr Ss lanes σ0 T pool wp cell sc msg m0)
    (h1 : CommitPre (R W) S σ0 T pool wp cell sc proveCommitLoc msg m0) (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpenTo StpS rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (∃ cx pin, (KeepCtx cx T lanes m0 msg ∧ ∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
      VisitsRet (fun w s => s.pc = Kraken.label! transformLabel ∧ retOf s.data = Host.addrOf (k + 3568) ∧
        ∃ σ lines a, TransformCallAtTo StpS rt Sr Ss lanes σ0 T pool wp cell sc msg m0 pin.b w pin.buf σ lines cx pin a s.data) Returned Stp
          (fun s => s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rtF S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) (2 ^ pin.b) s) ∨ Stp0 s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have hR' : ∀ {a b}, a ≤ b → Weaker (R b) (R a) := fun {a b} hab => by
    induction hab with
    | refl => exact .rfl
    | step _ ih => exact (hR _).trans ih
  have h2 := h1.weak (hw W)
  obtain ⟨cx, hcx⟩ := exists_keepCtx h2 hl0 hl
  -- `J` at the loop's head is asked with no window done, so the first window is the last one of the domain
  refine (hto
    (J := fun pin os i σ lines d => HoleJ m0 (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) os i σ lines d ∧ i = 0)
    (fun pin σ d hps => ⟨JStart.hole (jStart fun _ _ _ hps => keepModel_start h1 hS hcx hps) pin σ d hps, rfl⟩)).bind fun s hs =>
      hs.elim (fun ⟨pin, hps, g, hL0⟩ => ?_) fun hs => .done _ (.inr hs)
  obtain ⟨h48, hpin⟩ : (g 48).toNat = 2 ^ (g 38).toNat ∧ (g 38).toNat = pin.b := by
    obtain ⟨-, -, -, hfl, -, -, -, -, -, hwb, _, _, _, _, -, -, -, -, -, ⟨hJ, -⟩, h0⟩ := hL0.p
    obtain ⟨_, _, hps⟩ := id hps
    exact ⟨by omega, (win_pin h1 (flag_le hfl) (b_of_pin h1 hps).1 hJ.1).1⟩
  have hL := At2.weaken hL0 fun hp => PL.mono (fun _ _ _ _ _ hJ => hJ.1) hp
  have hps' : ∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d :=
    hps.imp fun _ h => h.imp fun _ h => h.weak (hw W)
  obtain ⟨a, hsink, hst, hcomp, hpre, hready, hfoot, hstep⟩ := keep_job (hw W) hSr h1 ho hopen hcx hps'
  obtain ⟨σp, dp, hps⟩ := hps
  have hJF : JFrame σ0 T sc m0 (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) :=
    jFrame (keepModel_frame hps)
  obtain ⟨-, -, -, hfl, -, -, -, -, -, hwb, -⟩ := hL.p
  have hn : (g 48).toNat ≤ W := hwb.trans (hW g hfl)
  have hall : ∀ i, SinkStep (R (min i W)) Sr σ0 T pool wp cell sc m0 msg (readJobP cx σ0 T sc lanes m0 msg pin a)
      (readHeap lanes m0 pin) (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) := fun i =>
    hstep _ (hR' (Nat.min_le_right _ _))
  have hmin : ∀ i, Weaker (R (min (i + 1) W)) (R (min i W)) := fun i => hR' (by omega)
  refine (windows_visits (R := fun i => R (min i W)) (Stp := Stp)
    (E := fun s => s.pc = Host.addrOf (k + 3673) ∧ CommitEnd rtF S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false)
    (fun _ => hw _) hmin hp hSr hSm (fun _ => hmc.weak (hR' (Nat.zero_le _))) hJF.hole
    hready.hole hfoot.hole (fun i => (hall i).hole) (g 48).toNat (fun i hi => ?_)
    (by rw [Nat.min_eq_left hn]; exact h1.weak (hR' hn)) (fun s hs => ?_) rfl
    (by rw [Nat.min_eq_left hn]; exact At2.weaken hL fun hp => hp.weak (hR' hn))).mono fun s hs => .inl ⟨cx, pin, ⟨hcx, hps'⟩, ?_⟩
  · rw [Nat.min_eq_left (show i + 1 ≤ W by omega), Nat.min_eq_left (show i ≤ W by omega)]
    refine TransformRunIn.hole fun b w buf ev tb σ lines d hc hi => ?_
    have ⟨hb1, hw0, hwb, _, _, _, hrt, _, _, _, _, hAw, hc'⟩ := id hc
    exact htr i (by omega) b w buf σ lines cx pin a d ⟨hb1, hw0, hwb, hrt, hps', hsink, hst ⟨_, hc'.2.2.2.2.1.1⟩, hcomp,
      hAw, hpre b w buf ev tb σ lines d hc⟩ hi
  · rw [Nat.zero_min] at hs
    exact (post_run hwF hp (h1.weak (hR' (Nat.zero_le W))) hSf hfree hSm hmc hSx hfin hJF.hole
      (JFree.hole (jFree (keepModel_frame hps) fun _ ha =>
        prot_frame h2 hS (h2.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha)))
      (JFinish.hole (jFinish fun b st _ done _ hb hw hM =>
        ⟨keepModel_set h1 hS hps (keepX_pin h1 (b_of_pin h1 hps).2 hw hM.2 ▸ hM), keepX_finish h1 hl0 hl
          (b_of_pin h1 hps).2 (keepLog_cut h1) b st done hb hw hM.2⟩))
      (fun _ _ _ _ _ h => h.2) hs)
  · rw [show 2 ^ pin.b = (g 48).toNat by rw [h48, hpin]]
    refine hs.map fun w _ ⟨hpc, hret, b, buf, ev, tb, σ, lines, hc⟩ => ?_
    have ⟨hb1, hw0, hwb, _, _, _, hrt, _, _, _, hJ, hAw, hc'⟩ := id hc
    obtain ⟨rfl, rfl⟩ := win_pin h1 hb1 (b_of_pin h1 hps).1 hJ.1.1
    refine ⟨hpc, hret, σ, lines, a, hb1, hw0, hwb, hrt, hps', hsink, hst ⟨_, hc'.2.2.2.2.1.1⟩, hcomp, hAw, hpre _ w _ ev tb σ lines _ ?_⟩
    exact hc.unhole

/-- **`commit_keeping` from one start, the way to the first window a parameter** (3267 to 3673): `hto` is the run from the start to the
head of the loop over the windows (`cL`), with its own stops `Stp0`, for each `J` that holds there. The rest of the run stops in `Stp`. The
runtimes are those of `keep_run_room`. -/
theorem keep_run_from (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime}
    {rtF : Runtime} {Stp0 Stp StpS : MachineState → Prop} (hw : ∀ i, Weaker (R i) rt)
    (hR : ∀ i, Weaker (R (i + 1)) (R i)) (hwF : Weaker (R 0) rtF) {lanes W Sf Sm Sx Sr Ss : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hto : ∀ {J : JPins → JRel}, JStart (R W) σ0 T pool wp cell lanes sc m0 J → Eventually (step1 Host.exe) (fun s =>
      (∃ pin, (∃ σ d, PinStart (R W) σ0 T pool wp cell lanes sc m0 pin σ d) ∧
        ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL (R W) σ0 T pool wp cell sc m0 (J pin)) g s
          (relK σ0 T sc m0)) ∨ Stp0 s) ⟨m0, Host.addrOf (k + 3267)⟩)
    (hW : ∀ g, FlagOk T m0 g → 2 ^ (g 38).toNat ≤ W)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec (R 0) Sf) (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec (R 0) Sm) (hSx : Sx + 8 ≤ S)
    (hfin : FinishSpecHIn Stp (R 0) rtF Sx lanes (finBytes m0) (· = false)) (hSr : Sr + 8 ≤ S)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (htr : ∀ i < W, TransformOnceTo StpS Stp (R (i + 1)) rt (R i) Sr Ss lanes σ0 T pool wp cell sc msg m0)
    (h1 : CommitPre (R W) S σ0 T pool wp cell sc proveCommitLoc msg m0) (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpenTo StpS rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rtF S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨ Stp0 s ∨ Stp s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (keep_visits_from hp hw hR hwF hto hW hSf hfree hSm hmc hSx hfin hSr hl0 hl htr h1 ho hopen).bind fun _ hs => hs.elim
    (fun ⟨_, _, _, h⟩ => h.visits.run.mono fun _ hs => hs.imp_right .inr) fun hs => .done _ (.inr (.inl hs))

/-- **`commit_keeping` from one start, with the room of the heap** (3267 to 3673). The runtimes:

- `rt1` at the start, and `R W` after `new`, `standard` and the window's `malloc` (`KeepCallees`);
- `R i` with `i` windows left: `transform` takes it from `R (i + 1)` to `R i` (`TransformTo`);
- `rtF` after `finish`.

`rt` has the weakest invariant. The premises of `transform` and of the sink's code hold there. `W` is at least the count
of the windows. The end has `CommitEnd` at `rtF` and the direction flag clear. -/
theorem keep_run_room (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime}
    {rt1 rtF : Runtime} {F : Prop} {Stp StpS : MachineState → Prop} (hw : ∀ i, Weaker (R i) rt)
    (hR : ∀ i, Weaker (R (i + 1)) (R i)) (hwF : Weaker (R 0) rtF) {lanes W Sf Sm Sx Sr Ss : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hc : KeepCallees rt1 (R W) F S lanes m0)
    (hW : ∀ g, FlagOk T m0 g → 2 ^ (g 38).toNat ≤ W)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec (R 0) Sf) (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec (R 0) Sm) (hSx : Sx + 8 ≤ S)
    (hfin : FinishSpecHIn Stp (R 0) rtF Sx lanes (finBytes m0) (· = false)) (hSr : Sr + 8 ≤ S)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (htr : ∀ i < W, TransformOnceTo StpS Stp (R (i + 1)) rt (R i) Sr Ss lanes σ0 T pool wp cell sc msg m0)
    (h : CommitPre rt1 S σ0 T pool wp cell sc proveCommitLoc msg m0) (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpenTo StpS rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rtF S σ0 T pool wp cell sc msg m0 s.data ∧ s.data.df = false) ∨ KeepStop F m0 s ∨ Stp s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  keep_run_from hp hw hR hwF (fun hJ => keep_to_windows hp h hc hJ) hW hSf hfree hSm hmc hSx hfin hSr hl0 hl htr (h.weak hc.weaker) ho hopen

end

end

#guard_axioms keep_run_from
#guard_axioms keep_run_room

end ProverAsm.Commit.X64.Keep
