module

public import Elf.X64.LibStep
public import ProverAsm.Runtime.LibcWitness.SiteOpen
public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.ClaimIn
public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Runtime.X64.MaskedStepIn
public import ProverAsm.Runtime.QuietKit

/-!
# An experiment: `drain` as one abstract step

`drain`'s code is not in the program; its entry is an entry of `Lib`. `DrainOutAt` is the contract of that step, **assumed until the thread model's `DrainEnds` is proved**: the answer is at the
end of the site's wait, one end `Out` for each return address. A site shows its window and its wait on the program, and its claims on `Host.haltAt ls out`: the program with data at `out` and at the
labels `ls`, where the run ends. `drain_of_outAt` gives the pool's contract from the site's opening, `dispatchL` the dispatch, and `wait_over` the one new fact of a site's wait, for each site that
`Quiet.check` accepts.
-/

namespace ProverAsm.Runtime.DrainStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LocalJob ProverAsm.Runtime.LibcWitness

@[expose] public section

/-- **The premises of a dispatch**: those of `DrainSpecMachine`, but each for the program where it is used: the site's window for `eo`, its wait for `ew`, the claims for the host `H`. -/
def DrainPrem [Kraken.Labels] (eo ew : Executable) (H : Host) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData) : Prop :=
  DrainPre S T job cell c 0 m ∧
  cell = tbs 0 + addrOf workerIdDtpoffLabel ∧
  RtAt rt σ m.dmem ∧
  TlsScratch σ T tbs off lines m.dmem ∧
  CellsGot T tbs off ∧
  (∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
  PoolThere S T tbs off cell σ lines job wp m ∧
  CounterRoom T job.tasks c ∧
  WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧
  WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 ∧
  QuietOpen eo rt S T wp σ slot priv o m J μ ∧
  QuietWait ew (reg m .rdi) slot m J out I ∧
  StopsOk stop ∧
  (∀ stk mem, Placed S T stk σ m mem →
      let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
        WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
      D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), @Safe H D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') X Inv fp)

/-- The end that `DrainSpecMachine` gives. -/
def DrainDone (Post : Ghost → DataMem → Prop) (out : Int64) (I stop : MachineState → Prop) (m : MachineData) : MachineState → Prop :=
  (fun st ↦ stop st ∨
      st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem)

/-- **Where the run ends**: a stop is at a label of `ls`, and a site that is at an end is at `out`, with its wait over. -/
def SiteEnds [Kraken.Labels] (ls : List Label) (out : Int64) (I stop : MachineState → Prop) (m : MachineData) : Prop :=
  (∀ u, stop u → ∃ l ∈ ls, u.pc = Kraken.label! l) ∧ ∀ st, I st → EndsAt ls out st.pc → st.pc = out ∧ ∃ j, Waited (reg m .rdi) j st.data.dmem

/-- The answers that meet the contract for each dispatch that the call at `st` can belong to. -/
def DrainAns [Host] (ls : List Label) (Out : Int64 → Int64) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (st t : MachineState) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem Host.exe Host.exe (Host.haltAt ‹Host› ls out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → SiteEnds ls out I stop m → out = Out (retOf st.data) → Opens S T wp priv o m J st → DrainDone Post out I stop m t

/-- **`drain`'s step for the sites whose wait ends at `Out` of the return address**, the claims run on the host whose run ends there. Assumed until the thread model's `DrainEnds`. -/
def DrainOutAt [Host] (L : Lib) (ls : List Label) (Out : Int64 → Int64) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem Host.exe Host.exe (Host.haltAt ‹Host› ls out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → SiteEnds ls out I stop m → ∀ st, out = Out (retOf st.data) → Opens S T wp priv o m J st →
      L.entry st.pc ∧ ∀ t, L.ans st t → DrainDone Post out I stop m t

section
variable [Host] (L : Lib)

/-- **The pool's contract beside the library**. -/
def DrainSpecAt (ls : List Label) (Out : Int64 → Int64) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem Host.exe Host.exe (Host.haltAt ‹Host› ls out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → SiteEnds ls out I stop m → out = Out (retOf m) → Eventually L.step (DrainDone Post out I stop m) o

/-- The futex wake's contract beside the library. -/
def WakeL (S : Nat) : Prop := L.Spec (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m) (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

end

end

public section

theorem one [Host] (L : Lib) {s : MachineState} {P : MachineState → Prop} (h : step1 Host.exe s P) : Eventually L.step P s := toLib L (.step _ _ h fun _ ↦ .done _)

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {job : Job} {wp : BitVec 64} {m : MachineData}
variable {slot priv : BitVec 64 → Prop} {o : MachineState} {J : MachineState → Prop} {μ : MachineState → Nat}
variable {L : Lib}

/-- `open_from` beside the library. -/
theorem open_fromL (hfx : ∀ S', rt.budget ≤ S' → WakeL L S') (hstk : StackOk m (S + drainFrame))
    (hrt : RtAt rt σ m.dmem)
    (P : PoolThere S T tbs off cell σ lines job wp m)
    (hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q)
    (hq : QuietOpen Host.exe rt S T wp σ slot priv o m J μ) :
    Eventually L.step (Opens S T wp priv o m J) o := by
  obtain ⟨harr, hent⟩ := site_off hrt P hpv hq.woken
  have hT : workerBytes * T ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_lt_of_le (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide))
  suffices key : ∀ n st, μ st = n → J st → Kept o.data.dmem st.data.dmem → WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 →
      SameOutside o.data.dmem st.data.dmem (fun q ↦ SiteW S T wp priv o.data.dmem m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q) →
      Eventually L.step (Opens S T wp priv o m J) st from
    (one L (step1In_fr hq.opens)).bindR fun st ⟨⟨h1, h2⟩, hf⟩ =>
      key _ st rfl h2 hf.2 h1 fun q hq => hf.1 q fun h => hq (.inr h)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st hn hJ hk hw hs
    have go : ∀ (W : BitVec 64 → Prop) (st' : MachineState), (∀ q, W q → SiteW S T wp priv o.data.dmem m q) → J st' ∧ μ st' < μ st →
        Fr W st.data.dmem st'.data.dmem → Eventually L.step (Opens S T wp priv o m J) st' := fun W st' hW ⟨hJ', hl⟩ hf =>
      ih _ (hn ▸ hl) st' rfl hJ' (fun q h => hf.2 q (hk q h)) (hw.of_agree fun i hi => hf.1 _ fun h => hent _ (inRange_ofNat hi (by decide)) (hW _ h))
        fun q h => (hf.1 q fun h' => h (.inl (hW q h'))).trans (hs q h)
    rcases hq.quiet st hJ with ⟨h1, h2, h3⟩ | ⟨a, -, h⟩ | ⟨a, ha, -, h⟩ | ⟨S', hbu, hS, hr, hpc, hpre, hdf, hpost⟩
    · exact .done _ ⟨hJ, h1, h2, h3, hk, hw, hs⟩
    · refine (one L (step1In_fr h)).bindR fun st' ⟨h1, h2⟩ => go _ st' ?_ h1 h2
      rintro q (h | h)
      · exact .inl h
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact .inr (.inl (slot_scratchRet hstk hi))
    · refine (one L (step1In_fr h)).bindR fun st' ⟨h1, h2⟩ => go _ st' (fun q h => ?_) h1 h2
      rcases ha with rfl | ⟨i, h0, hi, hon, rfl⟩
      · exact .inr (.inr (.inl h))
      · obtain ⟨e1, e2⟩ := started_congr (d := st.data.dmem) (d' := o.data.dmem) hT
          (fun q hq => (hs q fun h' => h'.elim (harr q hq).1 (harr q hq).2).symm) hi
        exact .inr (.inr (.inr ⟨i, h0, hi, e1 hon, by rw [e2]; exact h⟩))
    · refine (L.spec_apply (hfx S' hbu) hpc ⟨hpre, hdf⟩).bindR fun st' h =>
        go (scratch st.data S') st' (fun q h' => ?_) (hpost st' h) ⟨h.2.2.1.1, h.2.2.1.2.2⟩
      have h'' : scratch m S' q := by unfold scratch at *; rwa [hr] at h'
      exact .inr (.inl (scratch_scratchRet (scratch_mono' hstk hS h'')))


end

section
variable [Host] {L : Lib} {rt : Runtime} {S off : Nat} {cell : BitVec 64}

omit [Host] in
/-- The site's own slots are off the pool. -/
theorem priv_off {eo ew : Executable} {H : Host} [Kraken.Labels] {T : Nat} {job : Job} {c : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {Post : Ghost → DataMem → Prop} {slot : BitVec 64 → Prop} {out : Int64}
    {priv : BitVec 64 → Prop} {J I stop : MachineState → Prop} {μ : MachineState → Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
    (h : DrainPrem eo ew H rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m) : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := by
  obtain ⟨hpre, -, -, -, -, -, P, -, -, -, -, -, -, hsafe⟩ := h
  obtain rfl : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [P.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpl := (placed_own (T := T) (σ := σ) hpre.1 hpre.2.1).1
  obtain ⟨hsl, -⟩ := hsafe _ _ hpl
  exact fun q h => by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' => hb (.inl h'), fun h' => hb (.inr (.inl ⟨P.two, .inr (.inl h')⟩))⟩

/-- At the call of `drain` the return address is the view's. -/
theorem ret_at {T : Nat} {σ : RtState} {slot priv : BitVec 64 → Prop} {J : MachineState → Prop} {μ : MachineState → Nat} {wp : BitVec 64} {o st : MachineState} {m : MachineData}
    {e : Executable} (hq : QuietOpen e rt S T wp σ slot priv o m J μ) (h : Opens S T wp priv o m J st) : retOf st.data = retOf m := by
  have hm := (hq.last st h.j h.pc h.rsp h.rdi).2
  unfold retOf
  rw [h.rsp, NativeRustcX64.Sym.loadInt_congr fun i hi ↦ hm _ (.inr (.inl (inRange_ofNat hi (by decide))))]

/-- **The pool's contract from `drain`'s one step.** -/
theorem drain_of_outAt {ls : List Label} {Out : Int64 → Int64} (hfx : ∀ S', rt.budget ≤ S' → WakeL L S') (h : DrainOutAt L ls Out rt S cell off) :
    DrainSpecAt L ls Out rt S cell off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he hout
  have hpv := priv_off hp
  obtain ⟨hpre, -, hrt, -, -, -, P, -, -, -, hqo, -⟩ := id hp
  exact (open_fromL hfx hpre.1 hrt P hpv hqo).bindR fun st ho ↦
    .step _ _ (.inl (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp he st (hout.trans (congrArg Out (ret_at hqo ho).symm)) ho)) fun _ ↦ .done _

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {L : Lib}

/-- What a local job leaves. -/
abbrev LocalPost [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (slot priv : BitVec 64 → Prop) (stop : MachineState → Prop) (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (γ : Ghost) (d : DataMem) : Prop :=
  LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c m.dmem).get? q) γ d

/-- The claims of a local job are safe on the host where they run. -/
theorem dispatch_safe {stk : Nat → BitVec 64} {mem : DataMem} (E : EntryAt (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem))
    (B : BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem)) (P : Placed S T stk σ m mem)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : ProverAsm.Runtime.ClaimRunIn rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
      ∀ σ' d', Late rt T (Disp.wp (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem)) tbs γ.rt d σ' d' → LocalPost rt S T tbs off job cell σ lines m slot priv stop eff W { γ with rt := σ' } d') Inv fp :=
  LocalJob.dispatch E P (ProverAsm.Runtime.ClaimRunIn.localJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) E B P hrun hc hap hJ hInv)

end

section
variable [K : Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {L : Lib}

/-- **A dispatch of a local job meets the pool's premises**, its claims run on the host whose run ends at `out` and at `ls`. -/
theorem dispatch_prem {ls : List Label} (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : @ProverAsm.Runtime.ClaimRunIn (K.haltAt ls out) rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    ∃ μ, DrainPrem Host.exe Host.exe (K.haltAt ls out) rt S cell off T job 0 σ tbs lines (LocalPost rt S T tbs off job cell σ lines m slot priv stop eff W) slot out priv J₀ I stop μ wp o m := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine ⟨μ, hA.pre, hA.cellEq, hA.rtAt, hA.tls, hA.cells, hA.loc, hA.there, hA.room, hA.entry0, hA.exited0, hopen, hA.quiet, hA.stops, fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩⟩
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have E := hA.entry stk mem
  have B := hA.pool stk mem
  have hJ := hJ stk mem
  rw [← hl] at E B hJ
  have h := @dispatch_safe (K.haltAt ls out) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E B P _ _ _ _ _ hrun hc hap hJ hInv
  rw [hl] at h
  exact h

/-- **What the pool's end says of a local job.** -/
theorem dispatch_done (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) {st : MachineState}
    (h : DrainDone (LocalPost rt S T tbs off job cell σ lines m slot priv stop eff W) out I stop m st) :
    stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem := by
  have e := there_wp hA.there
  subst e
  refine h.imp_right ?_
  rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
  exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_late (m' := { m with dmem := st.data.dmem }) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) hc hap hγ
    (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2 hA.there.array.1⟩, hγ.2.1⟩

/-- **`ClaimRunIn.dispatch` beside the library.** The site is the program's (`hA`), and its wait is over at `out` (`he`); the claims run on the host whose run ends there (`hrun`). -/
theorem dispatchL {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m)
    (hout : out = Out (retOf m)) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : @ProverAsm.Runtime.ClaimRunIn (K.haltAt ls out) rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  obtain ⟨μ, hp⟩ := dispatch_prem hA hrun hc hap hJ hInv
  exact (hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp he hout).monoR fun st h ↦ dispatch_done hA hc hap h

/-- **The one new fact of a site's wait**, for each site that `Quiet.check` accepts: of the addresses where the run ends, the site is only at `out`, and there its wait is over. `G` is the site's function, without a label of `ls`;
its wait is the directives from `c` on, and `o` of them lead to the label at `out`. -/
theorem wait_over {ls : List Label} (hs : LabelsAlone ls) {G : List Directive} {b c n o : Nat} (hG : NativeRustcX64.Placed G b) {l0 : Label} (h0 : G[0]? = some (.label l0)) (hn : ∀ l, .label l ∈ G → l ∉ ls)
    (hj : ((G.drop (c + o)).any fun d ↦ match d with | .instr _ => true | _ => false) = true) {a : Quiet.AS} {l : Label} (hl : ((G.drop c).take n)[o]? = some (.label l)) {C : Quiet.Ctx}
    (hc : Quiet.check C.pR C.offs ((G.drop c).take n) o a = true) (hi : Quiet.isInstr ((G.drop c).take n)[o - 1]? = true) {st : MachineState}
    (hI : Quiet.Inv C (b + c) (Quiet.table C.pR C.offs ((G.drop c).take n) o a) st) (hE : EndsAt ls (Host.addrOf (b + (c + o))) st.pc) :
    st.pc = Host.addrOf (b + (c + o)) ∧ ∃ j, Waited C.p j st.data.dmem := by
  have e : b + (c + o) = b + c + o := (Nat.add_assoc _ _ _).symm
  rcases hE with hE | ⟨l', hl', hE⟩
  · exact ⟨hE, hI.waited (Quiet.Frag.of_placed hG c n) hl hc hi (hE.trans (congrArg Host.addrOf e))⟩
  obtain ⟨x, hx, hpc, -⟩ := hI
  unfold Quiet.check at hc
  have hle := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2 x hx)).1).1
  have hj' : ((G.drop (c + x.1)).any fun d ↦ match d with | .instr _ => true | _ => false) = true := by
    obtain ⟨d, hd, hdi⟩ := List.any_eq_true.1 hj
    refine List.any_eq_true.2 ⟨d, ?_, hdi⟩
    rw [show c + o = (c + x.1) + (o - x.1) by omega, ← List.drop_drop] at hd
    exact List.mem_of_mem_drop hd
  obtain ⟨i, hi, hz, e'⟩ := next_code hG hj'
  exact absurd ((e'.symm.trans (congrArg Host.addrOf (Nat.add_assoc _ _ _).symm)).trans (hpc.symm.trans hE)) (off_labels hs hG h0 hn hi hz l' hl')

/-- The text begins with a label and has no label of `ls`. -/
@[expose] def noLabels (ls : List Label) (G : List Directive) : Bool :=
  (match G with | .label _ :: _ => true | _ => false) && G.all fun d ↦ match d with | .label l => decide (l ∉ ls) | _ => true

omit K in
theorem noLabels_spec {ls : List Label} {G : List Directive} (h : noLabels ls G = true) : (∃ l, G[0]? = some (.label l)) ∧ ∀ l, .label l ∈ G → l ∉ ls := by
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨?_, fun l hl ↦ of_decide_eq_true (List.all_eq_true.1 h1 _ hl)⟩
  split at h0
  · exact ⟨_, rfl⟩
  · cases h0

/-- **The one check of a site**: its text has no label of `ls`, and its wait's end, `o` directives after the call's return at `c`, is a label with code after it. -/
@[expose] def endChecks (ls : List Label) (G : List Directive) (c n o : Nat) : Bool :=
  noLabels ls G && ((G.drop (c + o)).any fun d ↦ match d with | .instr _ => true | _ => false) && (match ((G.drop c).take n)[o]? with | some (.label _) => true | _ => false)

/-- **A site's ends from its own checks**, for a dispatch whose claims may stop at each stop entry. -/
theorem site_ends {ls : List Label} (hs : LabelsAlone ls) {G : List Directive} {b c n o : Nat} (hG : NativeRustcX64.Placed G b) (h : endChecks ls G c n o = true)
    {a : Quiet.AS} {C : Quiet.Ctx} {m : MachineData}
    (hp : reg m .rdi = C.p) (hc : Quiet.check C.pR C.offs ((G.drop c).take n) o a = true) (hi : Quiet.isInstr ((G.drop c).take n)[o - 1]? = true) {stop : MachineState → Prop}
    (hst : ∀ u, stop u → ∃ l ∈ ls, u.pc = Kraken.label! l) :
    SiteEnds ls (Host.addrOf (b + (c + o))) (Quiet.Inv C (b + c) (Quiet.table C.pR C.offs ((G.drop c).take n) o a)) stop m := by
  obtain ⟨h, hl⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨hno, hj⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨_, h0⟩, h1⟩ := noLabels_spec hno
  obtain ⟨_, hl⟩ : ∃ l, ((G.drop c).take n)[o]? = some (.label l) := by
    split at hl
    · next h => exact ⟨_, h⟩
    · cases hl
  exact ⟨hst, fun st hI hE ↦ by rw [hp]; exact wait_over hs hG h0 h1 hj hl hc hi hI hE⟩

/-- **A claim's function on the host whose run ends at the site's `out`**, by one check of the two texts. -/
theorem claim_halt {ls : List Label} (hs : LabelsAlone ls) {F G : List Directive} {k b : Nat} (hF : NativeRustcX64.Placed F k) (hG : NativeRustcX64.Placed G b) (h : (apart F G && noLabels ls F) = true)
    {c n o : Nat} (hc : endChecks ls G c n o = true) : @NativeRustcX64.Placed (Host.haltAt ‹Host› ls (Host.addrOf (b + (c + o)))) F k := by
  have hj := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hc).1).2
  obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨_, h0⟩, h1⟩ := noLabels_spec hn
  exact hF.halt hG ha hj fun i hi hz ↦ off_labels hs hF h0 h1 hi hz

end

end

#guard_axioms drain_of_outAt
#guard_axioms dispatchL
#guard_axioms NativeRustcX64.LibStep.toLib
#guard_axioms NativeRustcX64.LibStep.spec_ofHost

end ProverAsm.Runtime.DrainStep
