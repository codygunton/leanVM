import ProverX64V3Clmul.Runtime.Threads.AltMove
import ProverAsm.Runtime.LibcWitness.Confine

/-!
# The dispatch as a library answer (BETWEEN-ALTLIB, round 8)

At a host whose `drain` label is moved to fake data bytes at `g` (`moveHostWith … true …`), `g` can be an entry of the
library (`drainLib`): a call of `drain` is then one step, to any answer in `DrainAns`. An answer `t` to the call at
`st₀` is a state from which, for every instance of `DrainSpecMachine` whose premises hold and whose opening reaches
`st₀` through the site's states (`HostSucc`, so the instance's sequential view is of `st₀`'s memory), the host's run
reaches the contract's end (`DrainAt`). Without that reach an instance could take any other view `m`, of other inputs,
and no state would answer it. So `DrainSpecMachine` holds at that host
(`drainSpec_drainHost`), and a landed theorem that takes it as a premise applies there as a whole.

`DrainAns` quantifies over every library that agrees with `K`'s off `g` (`AgreeOff`), not over the drain host's own:
that one is built from `DrainAns`. Whether an answer exists at a real call of `drain` is not decided here: the relocated
real end of the dispatch is one if the real run's wait gives the contract's end for every such instance (round 8, (3)).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 ProverAsm.Runtime

/-! ## `DrainSpecMachine`'s premises, curried -/

section
variable [Host]

/-- **The premises of `DrainSpecMachine`** for one instance, before the conclusion `C`: `DrainSpecMachine rt S cell off`
is `∀ instance, DrainPrem … (Eventually … o)`. -/
def DrainPrem (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat)
    (wp : BitVec 64) (o : MachineState) (m : MachineData) (C : Prop) : Prop :=
  DrainPre S T job cell c 0 m → cell = tbs 0 + addrOf workerIdDtpoffLabel → RtAt rt σ m.dmem →
    TlsScratch σ T tbs off lines m.dmem → CellsGot T tbs off →
    (∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) → PoolThere S T tbs off cell σ lines job wp m →
    CounterRoom T job.tasks c →
    WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 →
    WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 →
    QuietOpen Host.exe rt S T wp σ slot priv o m J μ → QuietWait Host.exe (reg m .rdi) slot m J out I → StopsOk stop →
    (∀ stk mem, Placed S T stk σ m mem →
      let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem,
        fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
      D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
        Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
          ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') Inv fp) → C

/-- `DrainSpecMachine`'s end: a stop, or the site's wait over at `out`, in `I`, with `Post`. -/
abbrev DrainEnd (m : MachineData) (Post : Ghost → DataMem → Prop) (out : Int64) (I stop : MachineState → Prop)
    (st : MachineState) : Prop :=
  stop st ∨ st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem

/-- `t` is a successor of `s` at the host: an answer of the library at one of its entries, else an end of the machine's
step, which has no failing branch (`All` of `True`) and not all of whose ends differ from `t`. -/
def HostSucc (s t : MachineState) : Prop :=
  (Host.library.entry s.pc ∧ Host.library.ans s t) ∨
    (¬ Host.library.entry s.pc ∧ (Executable.step Host.exe s .done).All (fun _ ↦ True) ∧
      ¬ (Executable.step Host.exe s .done).All (· ≠ t))

omit [Host] in
/-- Every end of an effect is one of its ends. -/
theorem all_ends {P R : MachineState → Prop} : ∀ {e : Effects}, e.All P →
    (∀ t, ¬ e.All (· ≠ t) → R t) → e.All fun t ↦ P t ∧ R t
  | .done a, h, hR => ⟨h, hR a fun h' ↦ h' rfl⟩
  | @Kraken.Effects.undefined _ _ _ _, h, hR => fun v ↦ all_ends (h v) fun t ht ↦ hR t fun h' ↦ ht (h' v)
  | .require_read_access _ ok, h, hR => all_ends (e := ok ()) h hR
  | .require_write_access _ ok, h, hR => all_ends (e := ok ()) h hR
  | .require_exec_access _ ok, h, hR => all_ends (e := ok ()) h hR
  | .unimplemented _, h, _ | .gp_unaligned .., h, _ | .divide_error, h, _ | .invalid_opcode, h, _
  | .unaligned_sp .., h, _ | .nonmem_load .., h, _ | .nonmem_store .., h, _ | .nonmem_rmw .., h, _ => h.elim

/-- **A host step reaches only successors.** -/
theorem step1_succ {s : MachineState} {Q : MachineState → Prop} (h : step1 Host.exe s Q) :
    step1 Host.exe s fun t ↦ Q t ∧ HostSucc s t := fun hb ↦ by
  rcases h hb with ⟨he, ha⟩ | ⟨he, hm⟩
  · exact .inl ⟨he, fun t ht ↦ ⟨ha t ht, .inl ⟨he, ht⟩⟩⟩
  · exact .inr ⟨he, all_ends hm fun t ht ↦ .inr ⟨he, Sym.all_mono (fun _ _ ↦ trivial) hm, ht⟩⟩

/-- **An answer to the call of `drain` at `st₀`**, at this host: for every instance whose premises hold, whose opening
`o` reaches `st₀` through states of `J` (so `st₀` is this site's call, on `o`'s memory), and whose site is at `st₀`
with `m`'s RSP and RDI, the host's run from `t` reaches the contract's end. -/
def DrainAt (st₀ t : MachineState) : Prop :=
  ∀ (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat)
    (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m
      (Relation.ReflTransGen (fun s s' ↦ J s' ∧ HostSucc s s') o st₀ → rspOf st₀.data = rspOf m →
        reg st₀.data .rdi = reg m .rdi →
        Eventually (step1 Host.exe) (DrainEnd m Post out I stop) t)

/-- **A state at the contract's end for the call of `drain` at `st₀`**: for every instance whose premises hold and
whose opening reaches `st₀`, `t` is at `DrainEnd` (the wait over at `out`, or a stop). The real end at `out`,
relocated, must be one: then it answers the call (`drainAt_of_endAt`) whether the answer sits at `drain`'s call or at
the opening. -/
def EndAt (st₀ t : MachineState) : Prop :=
  ∀ (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat)
    (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m
      (Relation.ReflTransGen (fun s s' ↦ J s' ∧ HostSucc s s') o st₀ → rspOf st₀.data = rspOf m →
        reg st₀.data .rdi = reg m .rdi → DrainEnd m Post out I stop t)

/-- A state at the contract's end answers the call. -/
theorem drainAt_of_endAt {st₀ t : MachineState} (h : EndAt st₀ t) : DrainAt st₀ t :=
  fun rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 hr hs hd ↦
  .done t (h rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 hr hs hd)

/-- **`DrainPrem`'s premises, bundled.** -/
structure DrainPremB (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat)
    (wp : BitVec 64) (o : MachineState) (m : MachineData) : Prop where
  pre : DrainPre S T job cell c 0 m
  cellAt : cell = tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt rt σ m.dmem
  scratch : TlsScratch σ T tbs off lines m.dmem
  got : CellsGot T tbs off
  offRt : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p
  there : PoolThere S T tbs off cell σ lines job wp m
  room : CounterRoom T job.tasks c
  entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  qopen : QuietOpen Host.exe rt S T wp σ slot priv o m J μ
  qwait : QuietWait Host.exe (reg m .rdi) slot m J out I
  stops : StopsOk stop
  safe : ∀ stk mem, Placed S T stk σ m mem →
    let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem,
      fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
    D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') Inv fp

theorem DrainPrem.of_bundled {rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m} {C : Prop}
    (h : DrainPremB rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → C) :
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m C :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ↦ h ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem DrainPrem.bundled {rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m} {C : Prop}
    (h : DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m C)
    (hb : DrainPremB rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m) : C :=
  h hb.pre hb.cellAt hb.rtAt hb.scratch hb.got hb.offRt hb.there hb.room hb.entry0 hb.exited0 hb.qopen hb.qwait
    hb.stops hb.safe

/-- **The answers at the opening `o`**: a state at the contract's end for every instance whose premises hold at `o`
(the answer sitting at the opening store itself, the seam form: then no reach is needed, the instance names `o`). -/
def EndAtO (o t : MachineState) : Prop :=
  ∀ (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat)
    (wp : BitVec 64) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m (DrainEnd m Post out I stop t)

/-- **A step of the machine at an entry of the library leaves the state as it is** (`Start.step_lib_stays`, from
`HostLib.off`): the directives there have no bytes, or are data, where the machine stops. -/
theorem step_entry_stays {s : MachineState} {P : MachineState → Prop} (hl : Host.library.entry s.pc)
    (h : (Executable.step Host.exe s .done).All P) : P s := by
  obtain ⟨m, pc⟩ := s
  simp only at hl
  unfold Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl] at h
  by_cases hz : ∃ c ∈ Host.prog.toExecutable.directivesAtAddress pc, 0 < c.size
  · obtain ⟨c, hc, hcz⟩ := hz
    obtain ⟨a, rfl, ha⟩ := Kraken.Program.mem_directivesAtAddress Host.prog hc
    have hpa : pc = Host.addrOf a := ha.symm
    subst hpa
    have hd : Host.prog[(a : Nat)]? = some Host.prog[a] := by
      rw [Fin.getElem_fin]
      exact List.getElem?_eq_getElem a.isLt
    have hcz' : 0 < Host.layout.size a := hcz
    have hdata := Host.library.off a _ hd hcz' hl
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hcz')] at h
    simp only [Directives.interp] at h
    generalize Host.prog[a] = d at hd hdata h
    unfold Kraken.Layout.size at hcz'
    rw [hd] at hcz'
    cases d with
    | byteArray bs =>
      simp only at hcz'
      simp [Directive.interp, ByteArray.isEmpty, Nat.pos_iff_ne_zero.mp hcz', Kraken.Effects.All] at h
    | word bytes _ =>
      simp only at hcz'
      simp [Directive.interp, Nat.pos_iff_ne_zero.mp hcz', Kraken.Effects.All] at h
    | _ => simp [IsData] at hdata
  · have hall0 : Kraken.ZeroSizePrefix (Host.prog.toExecutable.directivesAtAddress pc) [] :=
      ⟨Host.prog.toExecutable.directivesAtAddress pc, by simp,
        fun c hc ↦ Nat.eq_zero_of_not_pos fun h ↦ hz ⟨c, hc, h⟩⟩
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0] at h
    simpa only [Directives.interp, Kraken.Effects.All] using h

/-- **A confined step of the machine that moves is a step of the host**: at an entry the machine's step would leave
the state, which `hmove` refuses. -/
theorem step1_of_step1In {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (h : step1In Host.exe Rd Wr s P) (hmove : ¬ P s) : step1 Host.exe s P := fun _ ↦ by
  have ha := LibcWitness.allIn_all h
  by_cases he : Host.library.entry s.pc
  · exact absurd (step_entry_stays he ha) hmove
  · exact .inr ⟨he, ha⟩

end

/-! ## The host with `drain` at the library -/

section Host
variable (K : Host) (g : Int64) (n : Nat) (hs : g + Int64.ofNat n = K.layout.start)
  (hf : ∀ k, (@Host.exe K).addrOf k ≠ g)

/-- A library of the drain host that is `K`'s off `g`. -/
def AgreeOff (L : HostLib (moveProg K drainLabel true n) (moveLayout K drainLabel g true n)) : Prop :=
  (∀ a, a ≠ g → (L.entry a ↔ K.library.entry a)) ∧ ∀ s t, s.pc ≠ g → (L.ans s t ↔ K.library.ans s t)

/-- **The answers to a call of `drain`** at `st₀`: the thread's FS base kept, and `DrainAt` at every drain host whose
library is `K`'s off `g`. -/
def DrainAns (st₀ t : MachineState) : Prop :=
  t.data.fsBase = st₀.data.fsBase ∧
    ∀ L, AgreeOff K g n L → @DrainAt (moveHostWith K drainLabel g true n hs hf L) st₀ t

/-- **`K`'s library, with an entry at `g`** whose answers are `A`: the padding at `g` is data, so `HostLib.off` holds. -/
def drainLib (A : MachineState → MachineState → Prop) (hA : ∀ s t, A s t → t.data.fsBase = s.data.fsBase) :
    HostLib (moveProg K drainLabel true n) (moveLayout K drainLabel g true n) where
  entry a := K.library.entry a ∨ a = g
  ans s t := if s.pc = g then A s t else K.library.ans s t
  off := fun k d hd hz he ↦ by
    rw [moveExe] at he
    match k, hd with
    | 0, hd => simp [Kraken.Layout.size] at hz
    | 1, hd => simp only [moveProg, movePre, List.cons_append, List.nil_append] at hd; cases hd; trivial
    | k + 2, hd =>
      rw [shifted_addrOf hs] at he
      rw [moveLayout_size] at hz
      exact he.elim (K.library.off k d (by simpa using hd) hz) fun h ↦ absurd h (hf k)
  fs s t h := by
    split at h
    · exact hA s t h
    · exact K.library.fs s t h

theorem drainLib_agree {A : MachineState → MachineState → Prop} {hA : ∀ s t, A s t → t.data.fsBase = s.data.fsBase} :
    AgreeOff K g n (drainLib K g n hs hf A hA) :=
  ⟨fun a ha ↦ by simp [drainLib, ha], fun s t hs' ↦ by simp [drainLib, hs']⟩

/-- **The drain host**: `K` with `drain`'s label at `g`, an entry of its library whose answers are `DrainAns`. -/
@[reducible] def drainHost : Host :=
  moveHostWith K drainLabel g true n hs hf (drainLib K g n hs hf (DrainAns K g n hs hf) fun _ _ h ↦ h.1)

/-- At the drain host, `drain`'s label is `g`. -/
theorem drainHost_label : @Kraken.label! (@instLabelsOfHost (drainHost K g n hs hf)) drainLabel = g := by
  apply Kraken.Labels.label!_of_label?
  change (Kraken.Executable.labels (@Host.exe (drainHost K g n hs hf))).label? drainLabel = some g
  rw [moveHost_exe]
  exact shifted_label_self hs

end Host

/-! ## `DrainSpecMachine` at the drain host -/

section Spec
variable {K : Host} {g : Int64} {n : Nat} {hs : g + Int64.ofNat n = K.layout.start}
  {hf : ∀ k, (@Host.exe K).addrOf k ≠ g}

/-- **The pool's dispatch contract holds at the drain host**, given the C library's `syscall` at an entry and its
futex wake's contract there (`hsys`, `hfx`, facts on `K`'s library): from the opening, each step of the site is a
step of the host that moves it on (`QuietOpen`, `μ`), and its call of `drain` is answered by `DrainAns`, whose
`DrainAt` is taken at this host's own library (`drainLib_agree`). -/
theorem drainSpec_drainHost
    (hsys : ∀ st : MachineState, st.pc = @Kraken.label! (@instLabelsOfHost (drainHost K g n hs hf)) "syscall" →
      (drainHost K g n hs hf).library.entry st.pc)
    (hfx : ∀ (S' : Nat) (st t : MachineState),
      st.pc = @Kraken.label! (@instLabelsOfHost (drainHost K g n hs hf)) "syscall" → FutexWakePre S' st.data →
      CallRule st.data → (drainHost K g n hs hf).library.ans st t →
      RetOf (fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) st.data t)
    (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) :
    @DrainSpecMachine (drainHost K g n hs hf) rt S cell off := by
  let _ : Host := drainHost K g n hs hf
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hq hw h13 h14
  -- the answer to the call of `drain`, `DrainAt` at this host's own library
  have hans : ∀ st t, Relation.ReflTransGen (fun s s' ↦ J s' ∧ HostSucc s s') o st →
      st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m →
      reg st.data .rdi = reg m .rdi → Host.library.ans st t →
      Eventually (step1 Host.exe) (DrainEnd m Post out I stop) t := fun st t hR hpc hr hd ha ↦ by
    have hg : st.pc = g := hpc.trans (drainHost_label K g n hs hf)
    have ha' : DrainAns K g n hs hf st t := by
      change (if st.pc = g then _ else _) at ha
      simpa only [hg, ↓reduceIte] using ha
    exact ha'.2 _ (drainLib_agree K g n hs hf) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o
      m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hq hw h13 h14 hR hr hd
  -- from each state of the site's `J`, by the bound `μ`
  have hJ : ∀ k st, μ st = k → J st → Relation.ReflTransGen (fun s s' ↦ J s' ∧ HostSucc s s') o st →
      Eventually (step1 Host.exe) (DrainEnd m Post out I stop) st := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro st hk hJ hR
      have next : step1 Host.exe st (fun t ↦ J t ∧ μ t < μ st) →
          Eventually (step1 Host.exe) (DrainEnd m Post out I stop) st := fun hs1 ↦
        .step st _ (step1_succ hs1) fun t ht ↦ ih _ (hk ▸ ht.1.2) t rfl ht.1.1 (hR.tail ⟨ht.1.1, ht.2⟩)
      rcases hq.quiet st hJ with ⟨hpc, hr, hd⟩ | ⟨a, -, hs1⟩ | ⟨a, -, -, hs1⟩ | ⟨S', -, -, -, hpc, hfw, hcr, hret⟩
      · exact .step st _ (fun _ ↦ .inl ⟨.inr (hpc.trans (drainHost_label K g n hs hf)), fun t ha ↦ ha⟩)
          fun t ha ↦ hans st t hR hpc hr hd ha
      · exact next (step1_of_step1In hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))
      · exact next (step1_of_step1In hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))
      · exact next fun _ ↦ .inl ⟨hsys st hpc, fun t ha ↦ hret t (hfx S' st t hpc hfw hcr ha)⟩
  -- the opening: `Pool::entry` is closed at `o`, and the step stores `0`, so it moves
  refine .step o _ (step1_succ (step1_of_step1In hq.opens ?_)) fun t ht ↦
    hJ _ t rfl ht.1.2 (.single ⟨ht.1.2, ht.2⟩)
  rintro ⟨h0, -⟩
  obtain ⟨v, hv, hv'⟩ := hq.shut
  have hv0 : v = 0 := hv'.2.symm.trans h0.2
  subst hv0
  exact absurd hv (by unfold entryClosed; decide)

end Spec

/-! ## The real end at `out` in the answers at the opening (round 8, (3)) -/

section Reloc

/-- A state with its memory relocated by `fd`. -/
abbrev relocSt (fd : DataMem → DataMem) (st : MachineState) : MachineState :=
  ⟨{ st.data with dmem := fd st.data.dmem }, st.pc⟩

/-- **The real end at `out`, relocated, is an answer at the placement's opening** (`EndAtO`), the seam form: each
instance at the placement (host `M`, opening `oₚ`) is carried to one at the real host `K` and opening `oᵣ` whose
`Post`, `I` and `stop` read the relocated state (`htr`, the one obligation of the transfer: the real instance's
premises from the placement's); the real window gives that instance's end at `tᵣ` (`hwin`); its end is the
placement's at the relocated `tᵣ`, by construction, but for `Waited`, which reads `Pool::entry` and `exited` (`hW`:
the relocation keeps them, or `DrainEnd` stops naming the one it strips). -/
theorem endAtO_reloc {K M : Host} {fd : DataMem → DataMem} {oᵣ tᵣ oₚ : MachineState} (hwin : @EndAtO K oᵣ tᵣ)
    (htr : ∀ rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp m,
      @DrainPremB M rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp oₚ m →
      ∃ J' μ' m', reg m' .rdi = reg m .rdi ∧
        @DrainPremB K rt S cell off T job c σ tbs lines (fun γ d ↦ Post γ (fd d)) slot out priv J'
          (fun st ↦ I (relocSt fd st)) (fun st ↦ stop (relocSt fd st)) μ' wp oᵣ m')
    (hW : ∀ p j, Waited p j tᵣ.data.dmem → Waited p j (fd tᵣ.data.dmem)) :
    @EndAtO M oₚ (relocSt fd tᵣ) := by
  intro rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp m
  refine DrainPrem.of_bundled fun hb ↦ ?_
  obtain ⟨J', μ', m', hrdi, hb'⟩ := htr rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp m hb
  have he : DrainEnd m' (fun γ d ↦ Post γ (fd d)) out (fun st ↦ I (relocSt fd st)) (fun st ↦ stop (relocSt fd st))
      tᵣ := by
    let _ : Host := K
    exact (hwin rt S cell off T job c σ tbs lines _ slot out priv J' _ _ μ' wp m').bundled hb'
  rcases he with hs | ⟨hpc, hI, ⟨j, hj, hw⟩, γ, hP⟩
  · exact .inl hs
  · exact .inr ⟨hpc, hI, ⟨j, hj, hrdi ▸ hW _ j hw⟩, γ, hP⟩

end Reloc

end ProverAsm.Threads.AltLib
