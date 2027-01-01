module

public import Elf.X64.LibStep
public import ProverAsm.Runtime.LibcWitness.SiteOpen
public import ProverAsm.Runtime.LibcWitness.SiteWait
public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.ClaimIn
public import Elf.X64.Sym.Cfg.Acc

/-!
# An experiment: `drain` as one abstract step

`drain`'s code is not in the program; its entry is an entry of `Lib`. `DrainOut` and `DrainBack` are two contracts of that step, **assumed until the thread model's `DrainEnds` is proved**: the
answer at the end of the site's wait, or the answer at `drain`'s return. Each gives the pool's contract from the site's opening (`DrainSpecR L.step`).
-/

namespace ProverAsm.Runtime.DrainStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LocalJob ProverAsm.Runtime.LibcWitness

@[expose] public section

/-- The premises of `DrainSpecMachine`. -/
def DrainPrem [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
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
  QuietOpen Host.exe rt S T wp σ slot priv o m J μ ∧
  QuietWait Host.exe (reg m .rdi) slot m J out I ∧
  StopsOk stop ∧
  (∀ stk mem, Placed S T stk σ m mem →
      let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
        WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
      D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') Inv fp)

/-- The end that `DrainSpecMachine` gives. -/
def DrainDone (Post : Ghost → DataMem → Prop) (out : Int64) (I stop : MachineState → Prop) (m : MachineData) : MachineState → Prop :=
  (fun st ↦ stop st ∨
      st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem)

/-- `DrainSpecMachine` under the step relation `R`. -/
def DrainSpecR [Host] (R : MachineState → (MachineState → Prop) → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → Eventually R (DrainDone Post out I stop m) o

/-- The contract in the Bridge is the case of the machine's own step. -/
theorem drainSpecR_iff [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64} : DrainSpecR (step1 Host.exe) rt S cell off ↔ DrainSpecMachine rt S cell off :=
  ⟨fun h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 ↦ h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩,
    fun h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ ↦ h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13⟩

section
variable [Host] (L : Lib)

/-- **`drain`'s step, its answer at the end of the site's wait.** At the call that the site reaches from its opening. **It asks too much of one call**: two dispatches with two
ends `out` leave no answer (`DrainAnswer.lean`, `two_outs`). `DrainOutAt` there is the form that an answer meets. -/
def DrainOut (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m →
      ∀ st, Opens S T wp priv o m J st → L.entry st.pc ∧ ∀ t, L.ans st t → DrainDone Post out I stop m t

/-- **`drain`'s step, its answer at `drain`'s return**: no worker has joined in the sequential view, and `Post` holds of the returned memory whatever the site's wait leaves in the two counts. -/
def DrainBack (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m →
      ∀ st, Opens S T wp priv o m J st → L.entry st.pc ∧ ∀ t, L.ans st t → stop t ∨
        (t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ (∀ g, calleeSaved g = true → t.data.regs.get64 g = st.data.regs.get64 g) ∧ t.data.df = false ∧
          (∀ q, slot q ∨ Counts (reg m .rdi) q → t.data.dmem.get? q = m.dmem.get? q) ∧
          ∃ γ, ∀ d, (∀ q, ¬ Counts (reg m .rdi) q → d.get? q = t.data.dmem.get? q) → Waited (reg m .rdi) 0 d → Post γ d)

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

/-- The site's own slots are off the pool. -/
theorem priv_off {T : Nat} {job : Job} {c : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {Post : Ghost → DataMem → Prop} {slot : BitVec 64 → Prop} {out : Int64}
    {priv : BitVec 64 → Prop} {J I stop : MachineState → Prop} {μ : MachineState → Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
    (h : DrainPrem rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m) : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := by
  obtain ⟨hpre, -, -, -, -, -, P, -, -, -, -, -, -, hsafe⟩ := h
  obtain rfl : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [P.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpl := (placed_own (T := T) (σ := σ) hpre.1 hpre.2.1).1
  obtain ⟨hsl, -⟩ := hsafe _ _ hpl
  exact fun q h => by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' => hb (.inl h'), fun h' => hb (.inr (.inl ⟨P.two, .inr (.inl h')⟩))⟩

/-- **The pool's contract from `drain`'s step that ends after the wait.** -/
theorem drain_of_out (hfx : ∀ S', rt.budget ≤ S' → WakeL L S') (h : DrainOut L rt S cell off) : DrainSpecR L.step rt S cell off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hp
  obtain ⟨hpre, hce, hrt, htls, hcg, hoff, P, hrm, hen, hex, hqo, hq, hst, hsafe⟩ := id hp
  exact (open_fromL hfx hpre.1 hrt P (priv_off hp) hqo).bindR fun st ho ↦ .step _ _ (.inl (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp st ho)) fun _ ↦ .done _

/-- **The pool's contract from `drain`'s step that ends at its return**, the site's wait run as instructions. -/
theorem drain_of_back (hfx : ∀ S', rt.budget ≤ S' → WakeL L S') (h : DrainBack L rt S cell off) : DrainSpecR L.step rt S cell off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hp
  obtain ⟨hpre, hce, hrt, htls, hcg, hoff, P, hrm, hen, hex, hqo, hq, hst, hsafe⟩ := id hp
  refine (open_fromL hfx hpre.1 hrt P (priv_off hp) hqo).bindR fun st ho ↦ .step _ _ (.inl (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp st ho)) fun t ht ↦ ?_
  rcases ht with ht | ⟨h1, h2, h3, h4, hk, γ, hP⟩
  · exact .done _ (.inl ht)
  have h0c : 0 < entryClosed := by unfold entryClosed; decide
  have he0 : WordAt t.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 := hen.of_agree fun i hi =>
    hk _ (.inr (.inl (inRange_ofNat hi (by decide))))
  have hx0 : WordAt t.data.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 := hex.of_agree fun i hi =>
    hk _ (.inr (.inr (inRange_ofNat hi (by decide))))
  have hI := hq.enter _ t ho.j ho.pc ho.rsp ho.rdi h1 h2 h3 h4 (fun q h => hk q (.inl h))
    (fun q h => h.elim he0.1.isSome_of_inRange hx0.1.isSome_of_inRange) ⟨0, h0c, he0⟩
  exact (toLib L (site_run hq hI he0 hx0)).monoR fun st' ⟨g1, g2, g3, g4⟩ => .inr ⟨g1, g2, ⟨0, h0c, g3⟩, γ, hP _ (fun q h => g4 q fun h' => h (.inl h')) g3⟩

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {L : Lib}

/-- `ClaimRunIn.dispatch` beside the library. -/
theorem dispatchL (hd : DrainSpecR L.step rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : ProverAsm.Runtime.ClaimRunIn rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False W
    (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c m.dmem).get? q) γ d) slot out priv J₀ I stop μ _ o m ⟨hA.pre, hA.cellEq, hA.rtAt, hA.tls, hA.cells,
    hA.loc, hA.there, hA.room, hA.entry0, hA.exited0, hopen, hA.quiet, hA.stops, fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩⟩).monoR fun st h ↦ h.imp_right ?_
  · have E := hA.entry stk mem
    exact LocalJob.dispatch E P (ProverAsm.Runtime.ClaimRunIn.localJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) E
      (hA.pool stk mem) P hrun hc hap (hJ stk mem) hInv)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_late (m' := { m with dmem := st.data.dmem }) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) hc hap hγ
      (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2 hA.there.array.1⟩, hγ.2.1⟩


end

end

#guard_axioms drain_of_out
#guard_axioms drain_of_back
#guard_axioms dispatchL
#guard_axioms NativeRustcX64.LibStep.toLib
#guard_axioms NativeRustcX64.LibStep.spec_ofHost

end ProverAsm.Runtime.DrainStep
