module

public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.ClaimTls
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.PoolCarry
public import ProverX64V3Clmul.Runtime.LiveRun
import ProverAsm.Heavy

/-!
# A dispatch on a host of the witness's library, from the run of its one claim

The library's stand-in for `drain` makes one claim of all tasks on the caller's thread (`Dispatch.lean`). So a dispatch
on such a host is the run of that claim. `drain_spec` takes a job that is safe on the pool's machine, for the runtime
`wrt`. Here the claim's run is a premise, at any runtime. So the runtime can say how much room the heap has, before the
claim and after it.

- `dispatch_called`: from the site's opening to the entry of `drain`, and from there to the end of the site's wait, for
  any end `E` of the claim. `dispatch_alone` is the same run without the entry of `drain`.
- `dispatch_live`: for a job whose claims allocate nothing and return (`RunsLiveJob`), with the end of a dispatch from
  the pool's contract (`DrainEnd`, `Woken`).

This `drain` is a stand-in. Nothing here is a theorem on the pinned `drain`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (RunsLiveJob)

@[expose] public section

/-- **The entry `m0` of the one claim** of the dispatch whose sequential view of `drain`'s call is `m`: the claim of all
tasks on worker `0`, on the stack below `drain`'s frame. Memory is `m`'s off `drain`'s stack and off what a worker's
start writes, and the runtime is at the same `σ`. -/
structure AloneAt [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (job : Job) (cell : BitVec 64)
    (σ : RtState) (m m0 : MachineData) : Prop where
  pre : ClaimPre S job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨0, job.tasks, 0⟩ m0
  rsp : rspOf m0 = rspOf m - 16#64
  same : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → m0.dmem.get? q = m.dmem.get? q
  kept : Kept m.dmem m0.dmem
  rtAt : RtAt rt σ m0.dmem

end

public section

section
variable [Host] {k : Nat} {lt lo lp : Option String} {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {cell wp : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}

/-- **A dispatch from the run of its one claim, with its call of `drain`**: from the site's opening the run reaches the
entry of `drain`, and from there the end of the site's wait. The claim's run is from each entry `AloneAt` to its return
with `E` of its memory, the site's slots, the pool's counts and `drain`'s return address kept and `drain`'s stack
mapped, or to a stop. At the end memory is the claim's but for `Pool::entry`. -/
theorem dispatch_called (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) (hn : 0 < job.tasks)
    {E : DataMem → Prop}
    (hc : ∀ m0, AloneAt rt S T tbs job cell σ m m0 → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧
      st.data.df = false ∧ E st.data.dmem ∧
      (∀ q, slot q ∨ Counts (reg m .rdi) q ∨ InRange (rspOf m) 8 q → st.data.dmem.get? q = m0.dmem.get? q) ∧
      ∀ q, scratch m (S + drainFrame) q → (st.data.dmem.get? q).isSome) ∨ stop st) ⟨m0, job.entry⟩) :
    Eventually (step1 Host.exe) (fun st0 ↦ st0.pc = Kraken.label! drainLabel ∧
      Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ Waited (reg m .rdi) 0 st.data.dmem ∧
        ∃ d, E d ∧ (∀ q, Counts (reg m .rdi) q → d.get? q = m.dmem.get? q) ∧
          SameOutside d st.data.dmem (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8)) st0) o := by
  obtain ⟨hpre, hce, hrt, -, -, hoff, P, -, hen, hex, ⟨μ, hqo⟩, hq, -, hslots, -⟩ := hA
  obtain ⟨hstk, halign, -, -, hc0, -, hcell, -, -⟩ := id hpre
  have hT : 0 < T := by have := P.two; omega
  have hstk1 := hstk.1
  obtain ⟨-, hown⟩ := placed_own (T := T) (σ := σ) hstk halign
  have hsl := hslots (fun _ ↦ rspOf m - 16#64) m.dmem
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h =>
    h.elim hen.1.isSome_of_inRange hex.1.isSome_of_inRange
  have hDwp : Disp.wp (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ rspOf m - 16#64) m.dmem) =
    wp := there_wp P
  obtain ⟨-, hkps⟩ := entry_local
    (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ rspOf m - 16#64) m.dmem) hT hstk
    (by rw [hDwp]; exact P) (fun _ => hown) hc0 hcell hoff (fun _ => rfl) hsl hcm
  have hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := fun q h => by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' => hb (.inl h'), fun h' => hb (.inr (.inl (by rw [hDwp]; exact ⟨P.two, .inr (.inl h')⟩)))⟩
  refine (open_run hfx hstk hrt P hpv hqo).mono fun st0 hop => ⟨hop.pc, ?_⟩
  have hdf0 := (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).1
  have hret0 : ∀ q, InRange (rspOf m) 8 q → st0.data.dmem.get? q = m.dmem.get? q := fun q h =>
    (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).2 q (.inr (.inl h))
  have hE : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → st0.data.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 => hop.eq hqo hen hstk h1 fun h => h2 (prk_start P hqo.woken h)
  have hK0 : Kept m.dmem st0.data.dmem := fun q h => hop.kept q (hqo.mapped q h)
  have hJ0 := hop.j
  have hpc0 := hop.pc
  have hr0 : rspOf st0.data = rspOf m := hop.rsp
  have hdi0 : reg st0.data .rdi = reg m .rdi := hop.rdi
  obtain ⟨x, pc⟩ := st0
  dsimp only at hdf0 hret0 hE hK0 hpc0 hr0 hdi0
  subst hpc0
  have hfarS : ∀ q, StartMem σ T tbs q → OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h =>
    P.far q (.inr (.inr (.inr (.inl (.inl h)))))
  have hprex : DrainPre S T job cell 0 0 x := DrainPre.congr hpre hr0 hdi0 hdf0 hK0 fun q hq => by
    rcases hq with hq | hq | hq
    · exact hE q (fun h => (P.far q (.inl ⟨P.two, .inl hq⟩)).2 (scratch_scratchRet h))
        fun h => (P.late P.two q (.inl h)).1 hq
    · exact hE q (fun h => (P.far q (.inr (.inl hq))).2 (scratch_scratchRet h))
        fun h => (P.late P.two q (.inl h)).2.2.1 hq
    · obtain ⟨-, -, v1, -, v2⟩ := P.vtable q hq
      exact hE q (fun h => v1 (scratch_scratchRet h)) fun h => v2 (.inl h)
  have hretx : retOf x = retOf m := retOf_congr hr0 hret0
  refine (drain_call hp hno hprex hn (E := fun d ↦ E d ∧
      (∀ q, slot q ∨ Counts (reg m .rdi) q → d.get? q = m.dmem.get? q) ∧
      ∀ q, scratch m (S + drainFrame) q → (d.get? q).isSome) (Stp := stop) fun m0 h0 => ?_).bind fun st h => ?_
  · have hrsp0 : rspOf m0 = rspOf m - 16#64 := by rw [h0.rsp, hr0]
    have hsame : SameOutside x.dmem m0.dmem (scratch m (S + drainFrame)) :=
      SameOutside.mono h0.same fun q hq => slot_scratch (by rwa [hr0] at hq)
    have hm0 : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → m0.dmem.get? q = m.dmem.get? q :=
      fun q h1 h2 => (hsame q h1).trans (hE q h1 h2)
    have hk0 : Kept m.dmem m0.dmem := fun q h => h0.kept q (hK0 q h)
    have hkp : ∀ q, slot q ∨ Counts (reg m .rdi) q ∨ InRange (rspOf m) 8 q → m0.dmem.get? q = m.dmem.get? q :=
      fun q hq => by
        have := hkps q (hq.elim (fun h => .inr (.inr (.inl h))) fun h => h.elim (fun h => .inr (.inr (.inr h)))
          fun h => .inr (.inl h))
        exact hm0 q this.1 this.2
    have hsub0 : ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q := fun q => callee_scratch hrsp0
    have hstk0 : StackOk m0 S ∧ (rspOf m0).toNat % 16 = 8 := by
      have h1 := hstk1
      unfold drainFrame at h1
      have h2 := hstk.2.1
      have e : (rspOf m0).toNat = (rspOf m).toNat - 16 := by rw [hrsp0]; bv_omega
      exact ⟨⟨by omega, by omega, fun i hi => hk0 _ (mapped_of_scratchRet hstk (scratch_scratchRet
        (hsub0 _ (inRange_ofNat hi (by omega)))))⟩, by omega⟩
    have hcell0 : WordAt m0.dmem cell 8 0 := hcell.of_agree fun i hi => by
      have := hkps (cell + BitVec.ofNat 64 i) (.inl (.inl (inRange_ofNat hi (by decide))))
      exact hm0 _ this.1 this.2
    have hrt0 : RtAt rt σ m0.dmem := rtAt_congr hrt
      (fun q ho => hm0 q (fun h => (hoff q (scratch_scratchRet h)).1 ho) fun h => (hfarS q h).1.1 ho)
      (fun b hb q hq' => hk0 q (live_mapped hrt hb hq')) fun l hl i hi => hm0 _
        (fun h => (hoff _ (scratch_scratchRet h)).2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide))
        fun h => (hfarS _ h).1.2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
    refine (hc m0 ⟨⟨h0.rdi, h0.rsi, h0.rdx, hstk0.1, hstk0.2, fun _ _ h => h, hcell0, trivial, trivial, h0.df⟩, hrsp0,
      hm0, hk0, hrt0⟩).mono fun st h => h.imp_left fun ⟨g1, g2, g3, g4, g5, g6, g7⟩ => ⟨g1, g2, g3, g4,
        ⟨g5, fun q hq => (g6 q (hq.imp_right .inl)).trans (hkp q (hq.imp_right .inl)), g7⟩, fun q hq => ?_⟩
    rw [hr0] at hq
    exact (g6 q (.inr (.inr hq))).trans ((hkp q (.inr (.inr hq))).trans (hret0 q hq).symm)
  rcases h with ⟨h1, h2, ⟨h3, hk, -⟩, h4, h5⟩ | h
  rotate_left
  · exact .done _ (.inl h)
  have he0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 := hen.of_agree fun i hi =>
    hk _ (.inr (.inl (inRange_ofNat hi (by decide))))
  have hx0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 := hex.of_agree fun i hi =>
    hk _ (.inr (.inr (inRange_ofNat hi (by decide))))
  have hI := hq.enter _ st hJ0 rfl hr0 hdi0 (h1.trans hretx) (by rw [h2, hr0]) h4 h5 (fun q h => hk q (.inl h))
    (fun q h => by rw [hk q (.inr h)]; exact hcm q h) ⟨0, by unfold entryClosed; decide, he0⟩
  exact (Eventually.beside (site_run hq hI he0 hx0)).mono fun st' ⟨g1, g2, g3, g4⟩ =>
    .inr ⟨g1, g2, g3, _, h3, fun q h => hk q (.inr h), g4⟩

/-- `dispatch_called`, from the site's opening to the end of its wait. -/
theorem dispatch_alone (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) (hn : 0 < job.tasks)
    {E : DataMem → Prop}
    (hc : ∀ m0, AloneAt rt S T tbs job cell σ m m0 → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧
      st.data.df = false ∧ E st.data.dmem ∧
      (∀ q, slot q ∨ Counts (reg m .rdi) q ∨ InRange (rspOf m) 8 q → st.data.dmem.get? q = m0.dmem.get? q) ∧
      ∀ q, scratch m (S + drainFrame) q → (st.data.dmem.get? q).isSome) ∨ stop st) ⟨m0, job.entry⟩) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ Waited (reg m .rdi) 0 st.data.dmem ∧
      ∃ d, E d ∧ (∀ q, Counts (reg m .rdi) q → d.get? q = m.dmem.get? q) ∧
        SameOutside d st.data.dmem (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8)) o :=
  (dispatch_called hp hno hfx hA hn hc).bind fun _ h => h.2

omit [Host] in
/-- The workers' scratches stay across a change of memory that keeps their cells and maps no byte out. -/
theorem tlsScratch_congr [Kraken.Labels] {d d' : DataMem} (h : TlsScratch σ T tbs off lines d) (hk : Kept d d')
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → d'.get? q = d.get? q) :
    TlsScratch σ T tbs off lines d' := fun i hi => by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h i hi
  exact ⟨h1.of_sameOutside (R := fun q => d'.get? q ≠ d.get? q) hk (fun q hq => Classical.not_not.mp hq)
    fun j hj _ hn => hn (hc i hi _ (inRange_ofNat hj (by decide))), h2, h3, h4, h5,
    fun p hp => ⟨hk _ (h6 p hp).1, (h6 p hp).2⟩, h7⟩

omit [Host] in
/-- What the runtime could change at a later memory that keeps the mapped bytes, it could change before. -/
theorem rtMem_back {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : RtMem σ T lines d' q) :
    RtMem σ T lines d q := h.imp_right fun h => h.imp_left fun h => by
  cases hd : d.get? q with
  | none => rfl
  | some v =>
    have := hk q (by rw [hd]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A dispatch of claims that allocate nothing**, from the site's opening to the end of its wait, at any runtime `rt`:
each claim returns and keeps the live blocks (`RunsLiveJob`), and writes its worker's slot alone (`Folds`). The end is
that of `ClaimRunTls.dispatch`, whose premise is the pool's contract. -/
theorem dispatch_live (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) (hn : 0 < job.tasks)
    {Inv : DataMem → Prop} {Jb Jc : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {V : Nat → BitVec 64 → Prop}
    {R : Claim → BitVec 64 → Prop}
    (hjob : RunsLiveJob rt S T tbs off job cell Inv Jc (fun _ _ ↦ True) eff Eq (fun _ ↦ []))
    (hJc : ∀ q, Jc q → Jb q ∨ InRange cell 8 q) (F : Folds T job.tasks cell Inv Jb eff V R)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) Jb R (slotW V))
    (h0 : Inv m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem }
        σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  obtain ⟨hpre, -, hrt, htls, hcg, hoff, P, -, hen, hex, -, -, -, hslots, -⟩ := id hA
  have hT : 0 < T := by have := P.two; omega
  have hc0 : ClaimOf T job.tasks ⟨0, job.tasks, 0⟩ := ⟨hn, Nat.le_refl _, hT⟩
  have hD : Disp.wp (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ rspOf m - 16#64) m.dmem) =
    wp := there_wp P
  have O := hJ (fun _ ↦ rspOf m - 16#64) m.dmem
  have hsl := hslots (fun _ ↦ rspOf m - 16#64) m.dmem
  have hlate := P.late P.two
  have hstkO : ∀ q, scratch m (S + drainFrame) q → OffRt σ T tbs off lines q := fun q h =>
    hoff q (scratch_scratchRet h)
  have hstM : ∀ q, scratch m (S + drainFrame) q → (m.dmem.get? q).isSome := fun q h =>
    mapped_of_scratchRet hpre.1 (scratch_scratchRet h)
  have hstart : ∀ q, StartMem σ T tbs q → OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h =>
    P.far q (.inr (.inr (.inr (.inl (.inl h)))))
  have hcellO : ∀ q, InRange cell 8 q → OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h =>
    P.far q (.inr (.inl (.inr (.inr h))))
  have hcellS : ∀ q, InRange cell 8 q → ¬ StartMem σ T tbs q := fun q h h' => (hlate q (.inl h')).2.2.1 (.inr (.inr h))
  -- What the runtime could change is no byte that is mapped, off its memory and off the lines.
  have hRt : ∀ {q}, OffRt σ T tbs off lines q → (m.dmem.get? q).isSome → ¬ RtMem σ T lines m.dmem q :=
    fun {q} h1 h2 h => by
      rcases h with h | h | ⟨i, hi, h⟩
      · exact h1.1 h
      · rw [Option.isNone_iff_eq_none.mp h] at h2
        cases h2
      · exact h1.2.2 i hi (.inr h)
  have hpool : ∀ q, PoolMem (reg m .rdi) wp T m.dmem q →
      OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h => P.far q (.inl h)
  have hcnt : ∀ q, Counts (reg m .rdi) q → PoolMem (reg m .rdi) wp T m.dmem q := fun q h =>
    ⟨P.two, .inl (counts_pool h)⟩
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h =>
    h.elim hen.1.isSome_of_inRange hex.1.isSome_of_inRange
  -- The job's bytes are off `drain`'s stack, off a worker's start and off the pool.
  have hJS : ∀ q, Jb q → ¬ scratch m (S + drainFrame) q ∧ ¬ StartMem σ T tbs q ∧
      ¬ PoolMem (reg m .rdi) wp T m.dmem q ∧ OffRt σ T tbs off lines q := fun q h => by
    obtain ⟨h1, -, h3, h4⟩ := O.off q h
    exact ⟨h1, fun h' => h3 (.inl (.inr (.inr (.inr (.inr ⟨P.two, h'⟩))))),
      fun h' => h3 (.inl (.inr (.inl (by rw [hD]; exact h')))), h4⟩
  have hV : ∀ q, V 0 q → Jb q := F.slots 0 hT
  have hVF : ∀ q, V 0 q → ¬ slot q ∧ ¬ InRange (rspOf m) 8 q := fun q h =>
    have h' := (O.writes ⟨0, job.tasks, 0⟩ q hc0 h).2
    ⟨fun h1 => h' (.inr (.inr (.inr (.inr (.inr (.inr (.inr h1))))))),
      fun h1 => h' (.inr (.inr (.inr (.inr (.inl h1)))))⟩
  -- The bytes that the claim reads are at its entry those of `m`.
  have hag : ∀ m0 : MachineData, (∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q →
      m0.dmem.get? q = m.dmem.get? q) → ∀ q, R ⟨0, job.tasks, 0⟩ q ∨ V 0 q → m0.dmem.get? q = m.dmem.get? q :=
    fun m0 hsame q hq => by
      have hj : Jb q ∨ CallGot q := hq.elim (O.reads _ q hc0) fun h => .inl (hV q h)
      rcases hj with hj | hj
      · exact hsame q (hJS q hj).1 (hJS q hj).2.1
      · exact hsame q (fun h => hj.not_apart (hstkO q h).2.1) fun h => hj.not_apart (hstart q h).1.2.1
  -- What a claim leaves, against its own entry.
  refine (dispatch_alone hp hno hfx hA hn (E := fun d ↦ ∃ m0 σ' lines', AloneAt rt S T tbs job cell σ m m0 ∧
    (∀ q, ¬ RtFrame S σ σ' T lines lines' m0 q → d.get? q = (eff ⟨0, job.tasks, 0⟩ m0.dmem).get? q) ∧
    KeptOff (RtMem σ T lines m0.dmem) m0.dmem d ∧ (∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone) ∧
    RtStep rt T tbs off σ lines σ' lines' m0 { m0 with dmem := d } ∧ NewLiveIn σ σ' T lines lines' [])
    fun m0 hm0 => ?_).mono fun st h => h.imp_right ?_
  · obtain ⟨hcp, hrsp, hsame, hkept, hrt0⟩ := id hm0
    have hsub : ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q := fun q => callee_scratch hrsp
    have htls0 : TlsScratch σ T tbs off lines m0.dmem := tlsScratch_congr htls hkept fun i hi q hq =>
      hsame q (fun h => (hstkO q h).2.2 i hi (.inl hq)) fun h => (hstart q h).1.2.2 i hi (.inl hq)
    have hinv : Inv m0.dmem := F.inv _ h0 ⟨0, job.tasks, 0⟩ _ hc0 (hag m0 hsame) fun q h => hkept q (O.mapped q h)
    obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
    refine (hjob hcg _ hc0 σ lines m0 ⟨⟨p1, p2, p3, p4, p5, fun q hs hq => ?_, p7, hinv, trivial, p10⟩, heapPre_nil,
      hrt0, htls0, fun q hq => ?_⟩).mono fun st ⟨g1, g2, σ', lines', ⟨⟨d, hd, hso⟩, ⟨hsv, hkd⟩, hdf, hhole⟩, hst, _,
        hnew⟩ => .inl ⟨g1, g2, hsv, hdf, ⟨m0, σ', lines', hm0, hd ▸ hso, hkd, hhole, hst, hnew⟩, fun q hq => ?_,
        fun q hq => ?_⟩
    · rcases hJc q hq with h | h
      · exact (hJS q h).1 (hsub q hs)
      · exact (hcellO q h).2 (scratch_scratchRet (hsub q hs))
    · rcases hq with hq | hq
      · exact (hJc q hq).elim (fun h => (hJS q h).2.2.2) fun h => (hcellO q h).1
      · exact hstkO q (hsub q hq)
    · -- the site's slots, the counts and the return address
      have hfix : OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome ∧ ¬ scratch m (S + drainFrame) q ∧ ¬ V 0 q := by
        rcases hq with h | h | h
        · obtain ⟨s1, s2, -, -, s5, -⟩ := hsl q (.inl h)
          exact ⟨s5, s1, fun h' => s2 (scratch_scratchRet h'), fun h' => (hVF q h').1 h⟩
        · exact ⟨(hpool q (hcnt q h)).1, hcm q h, fun h' => (hpool q (hcnt q h)).2 (scratch_scratchRet h'),
            fun h' => (hJS q (hV q h')).2.2.1 (hcnt q h)⟩
        · obtain ⟨i, hi, rfl⟩ := InRange.offset h
          exact ⟨hoff _ (slot_scratchRet hpre.1 hi), mapped_of_scratchRet hpre.1 (slot_scratchRet hpre.1 hi),
            ret_off_scratch hpre.1.1 hpre.1.2.1 h, fun h' => (hVF _ h').2 h⟩
      obtain ⟨o1, o2, o3, o4⟩ := hfix
      refine (hso q fun h => ?_).trans ((congrArg (·.get? q) hd).trans (F.conf.1 _ _ q o4))
      rcases h with h | ⟨h, -⟩
      · exact o3 (hsub q (scratch_scratchRet h))
      · exact hRt o1 o2 (rtMem_back hkept h)
    · exact hkd q (fun h => hRt (hstkO q hq) (hstM q hq) (rtMem_back hkept h)) (hkept q (hstM q hq))
  -- The end, against `drain`'s entry.
  rintro ⟨hpc, hi, hw, d, ⟨m0, σ', lines', ⟨-, hrsp, hsame, hkept, -⟩, hso, hkd, hhole, hst, hnew⟩, hcd, hsd⟩
  have hentO : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → OffRt σ T tbs off lines q := fun q h =>
    (hpool q (hcnt q (.inl h))).1
  have hentM : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → (m.dmem.get? q).isSome := fun q h =>
    hcm q (.inl h)
  have hkd' : Kept d st.data.dmem := fun q h => by
    by_cases he : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
    · exact hw.1.1.isSome_of_inRange he
    · rw [hsd q he]
      exact h
  have hnone : ∀ {q}, (m.dmem.get? q).isNone → ¬ (m.dmem.get? q).isSome := fun {q} h h' => by
    rw [Option.isNone_iff_eq_none.mp h] at h'
    cases h'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hst
  have hown : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → ¬ σ'.own q := fun q h ho =>
    hRt (hentO q h) (hentM q h) (rtMem_back hkept (r5 q ho))
  -- What the claim could leave unstated is on `drain`'s stack or the runtime's.
  have hfr : ∀ q, ¬ scratch m (S + drainFrame) q → (RtMem σ T lines m.dmem q → NewLive σ σ' T lines lines' q) →
      ¬ RtFrame S σ σ' T lines lines' m0 q := fun q h1 h2 h => h.elim
    (fun h => h1 (callee_scratch hrsp (scratch_scratchRet h))) fun h => h.2 (h2 (rtMem_back hkept h.1))
  -- the workers' array and their `WORKER_ID` words are as at `drain`'s entry
  have harr : ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = m.dmem.get? q := fun q hq => by
    have ha : PoolMem (reg m .rdi) wp T m.dmem q := ⟨P.two, .inr (.inl hq)⟩
    rw [hsd q fun h => arr_pool hrt P hq (entry_pool h), hso q (hfr q (fun h => (hpool q ha).2 (scratch_scratchRet h))
      fun h => absurd h (hRt (hpool q ha).1 (live_mapped hrt P.live.2.1 hq))),
      F.conf.1 _ _ q fun h => (hJS q (hV q h)).2.2.1 ha]
    exact hsame q (fun h => (hpool q ha).2 (scratch_scratchRet h)) fun h => (hlate q (.inl h)).2.1 hq
  have idk : ∀ q, IdMem T tbs q → st.data.dmem.get? q = m.dmem.get? q := fun q ⟨i, h0, hi, hin⟩ => by
    have hlm : LateMem σ T tbs q := .inr ⟨i, h0, hi, hin⟩
    have hf := P.far q (.inr (.inr (.inr (.inl hlm))))
    have hm : (m.dmem.get? q).isSome := ((htls i hi).2.2.2.2.2.1 q (.inl hin)).1
    have hI := (hA.entry (fun _ ↦ rspOf m - 16#64) m.dmem).id_of ⟨i, h0, hi, hin⟩
    rw [hsd q fun h => (hlate q hlm).1 (entry_pool h), hso q (hfr q (fun h => hf.2 (scratch_scratchRet h))
      fun h => absurd h (hRt hf.1 hm)), F.conf.1 _ _ q fun h => (O.off q (hV q h)).2.1 hI]
    exact hsame q (fun h => hf.2 (scratch_scratchRet h)) fun h => (P.start P.two).2.1.1 q h i hi hin
  refine ⟨hpc, hi, ⟨0, hw⟩, ⟨σ', lines', ⟨⟨[⟨0, job.tasks, 0⟩], ⟨rfl, hn, Nat.le_refl _, hT, Nat.le_refl _⟩,
    fun q hq => ?_⟩, ⟨?_, ?_, fun i hi p hp => rtMem_back hkept (r3 i hi p hp), r4,
      fun p ho => rtMem_back hkept (r5 p ho), fun b hb hn p hp => rtMem_back hkept (r6 b hb hn p hp), r7⟩,
    fun _ h => (nomatch h), hnew, fun p hp hn => ?_, ⟨fun _ _ => rfl, fun q hq hm =>
      hkd' q (hkd q (fun h => hq (rtMem_back hkept h)) (hkept q hm))⟩, hpre.2.2.2.2.2.2.2.2, fun wp' hw' hids => by
        obtain rfl : wp' = wp := BitVec.eq_of_toNat_eq (hw'.2.symm.trans P.array.1.2)
        exact hids.of_same (fun _ q hq => harr q hq) idk⟩⟩, .of_kept harr⟩
  · simp only [not_or, not_and, Classical.not_not] at hq
    obtain ⟨n1, ⟨-, n2⟩, n3, n4⟩ := hq
    show st.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ m.dmem).get? q
    rw [hsd q fun h => n2 (.inl h), hso q (hfr q n1 n4)]
    by_cases hv : V 0 q
    · exact F.conf.2.1 _ _ _ (hag m0 hsame) q hv
    · exact (F.conf.1 _ _ q hv).trans ((hsame q n1 fun h => n3 (.inl (.inl h))).trans (F.conf.1 _ _ q hv).symm)
  · exact rtAt_congr r1 (fun q ho => hsd q fun h => hown q h ho) (fun b hb q hq => hkd' q (live_mapped r1 hb hq))
      fun l hl i hi => hsd _ fun h => (hentO _ h).2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  · exact tlsScratch_congr r2 hkd' fun i hi q hq => hsd q fun h => (hentO q h).2.2 i hi (.inl hq)
  · show (st.data.dmem.get? p).isNone
    rw [hsd p fun h => hnone hn (hentM p h)]
    refine hhole p hp ?_
    rw [hsame p (fun h => hnone hn (hstM p h)) fun h => hnone hn ((P.start P.two).1 p (.inl h))]
    exact hn

end

end

#guard_axioms dispatch_called
#guard_axioms dispatch_alone
#guard_axioms dispatch_live

end ProverAsm.Runtime.LibcWitness
