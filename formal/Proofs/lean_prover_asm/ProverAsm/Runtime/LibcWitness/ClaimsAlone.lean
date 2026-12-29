module

public import ProverAsm.Runtime.LibcWitness.DispatchRoom
public import ProverAsm.Runtime.ClaimDrains
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# Dispatches of claims that call nothing of the runtime, on a host of the witness's library

The library's stand-in for `drain` makes one claim of all tasks on the caller's thread (`dispatch_alone`). So on such a
host a claim that is a confined walk (`ClaimRunIn`) meets `TaskDrains` at any runtime, also at one that says how much
room the heap has.

- `AloneAt.back`: the runtime's step from the claim's entry to its return, as a step of the whole dispatch.
- `DispatchAt.noStop`: a dispatch's facts name no stop.
- `claims_alone`: `TaskDrains` on such a host.

This `drain` is a stand-in. Nothing here is a theorem on the pinned `drain`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **A dispatch's facts name no stop**: they hold for a site whose claims never stop. -/
theorem DispatchAt.noStop [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState}
    {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}
    (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) :
    DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I (fun _ ↦ False) :=
  { h with
    stops := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
    slots := h.slots
    pool := fun stk mem ↦ ⟨(h.pool stk mem).bar, (h.pool stk mem).fix, (h.pool stk mem).got⟩ }

end

namespace LibcWitness

public section

variable [Host] {k : Nat} {lt lo lp : Option String} {rt rt' : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {cell wp tb : BitVec 64} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {o : MachineState}
  {m m0 : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop} {d d' : DataMem}

/-- The bytes of the pool's counts are data memory, off the runtime's state. -/
theorem entry_off (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) {q : BitVec 64}
    (h : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q) :
    OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome ∧ ¬ RtMem σ T lines m.dmem q := by
  have h1 := (hA.there.far q (.inl ⟨hA.there.two, .inl (counts_pool (.inl h))⟩)).1
  have h2 := hA.entry0.1.isSome_of_inRange h
  refine ⟨h1, h2, fun h => ?_⟩
  rcases h with h | h | ⟨i, hi, h⟩
  · exact h1.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at h2
    cases h2
  · exact h1.2.2 i hi (.inr h)

/-- **The step of the one claim as the step of its dispatch.** The claim runs from `m0` to the memory `d`, and the wait
of the site writes `Pool::entry` alone (`d'`). -/
theorem AloneAt.back (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
    (h0 : AloneAt rt S T tbs job cell σ m m0)
    (hst : RtStep rt' T tbs off σ lines σ' lines' m0 { m0 with dmem := d })
    (hhole : ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone)
    (hkd : KeptOff (RtMem σ T lines m0.dmem) m0.dmem d) (hw : Waited (reg m .rdi) 0 d')
    (hsd : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8)) :
    Kept d d' ∧ RtStep rt' T tbs off σ lines σ' lines' m { m with dmem := d' } ∧
      HoleKept m { m with dmem := d' } ∧ KeptOff (RtMem σ T lines m.dmem) m.dmem d' := by
  obtain ⟨-, -, hsame, hkept, -⟩ := h0
  have hentO := fun q h => (entry_off hA (q := q) h).1
  have hentM := fun q h => (entry_off hA (q := q) h).2.1
  have hkd' : Kept d d' := fun q h => by
    by_cases he : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
    · exact hw.1.1.isSome_of_inRange he
    · rw [hsd q he]
      exact h
  have hnone : ∀ {q}, (m.dmem.get? q).isNone → ¬ (m.dmem.get? q).isSome := fun {q} h h' => by
    rw [Option.isNone_iff_eq_none.mp h] at h'
    cases h'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hst
  have hown : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → ¬ σ'.own q := fun q h ho =>
    (entry_off hA h).2.2 (rtMem_back hkept (r5 q ho))
  refine ⟨hkd', ⟨?_, ?_, fun i hi p hp => rtMem_back hkept (r3 i hi p hp), r4,
      fun p ho => rtMem_back hkept (r5 p ho), fun b hb hn p hp => rtMem_back hkept (r6 b hb hn p hp), r7⟩,
    fun p hp hn => ?_, fun q hq hm => hkd' q (hkd q (fun h => hq (rtMem_back hkept h)) (hkept q hm))⟩
  · exact rtAt_congr r1 (fun q ho => hsd q fun h => hown q h ho) (fun b hb q hq => hkd' q (live_mapped r1 hb hq))
      fun l hl i hi => hsd _ fun h => (hentO _ h).2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  · exact tlsScratch_congr r2 hkd' fun i hi q hq => hsd q fun h => (hentO q h).2.2 i hi (.inl hq)
  · show (d'.get? p).isNone
    rw [hsd p fun h => hnone hn (hentM p h)]
    refine hhole p hp ?_
    rw [hsame p (fun h => hnone hn (mapped_of_scratchRet hA.pre.1 (scratch_scratchRet h)))
      fun h => hnone hn ((hA.there.start hA.there.two).1 p (.inl h))]
    exact hn

/-- **`TaskDrains` on a host of the library**, at each runtime that the library meets. -/
theorem claims_alone (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (L : LoneLib rt tb) : TaskDrains rt S cell off := by
  intro T tbs job wp σ lines o m slot priv out J₀ I stop hn hA Inv Jb eff W R hrun hcf hap hJ hInv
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
  have hW := fun q (h : W ⟨0, job.tasks, 0⟩ q) => (O.writes _ q hc0 h).1
  have hWF : ∀ q, W ⟨0, job.tasks, 0⟩ q → ¬ slot q ∧ ¬ InRange (rspOf m) 8 q := fun q h =>
    have h' := (O.writes ⟨0, job.tasks, 0⟩ q hc0 h).2
    ⟨fun h1 => h' (.inr (.inr (.inr (.inr (.inr (.inr (.inr h1))))))),
      fun h1 => h' (.inr (.inr (.inr (.inr (.inl h1)))))⟩
  -- The bytes that the claim uses are at its entry those of `m`.
  have hag : ∀ m0 : MachineData, (∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q →
      m0.dmem.get? q = m.dmem.get? q) → ∀ q, R ⟨0, job.tasks, 0⟩ q ∨ W ⟨0, job.tasks, 0⟩ q →
        m0.dmem.get? q = m.dmem.get? q := fun m0 hsame q hq => by
      have hj : Jb q ∨ CallGot q := hq.elim (O.reads _ q hc0) fun h => .inl (hW q h)
      rcases hj with hj | hj
      · exact hsame q (hJS q hj).1 (hJS q hj).2.1
      · exact hsame q (fun h => hj.not_apart (hstkO q h).2.1) fun h => hj.not_apart (hstart q h).1.2.1
  refine (dispatch_alone hp hno hfx hA hn (E := fun d ↦ ∃ m0, AloneAt rt S T tbs job cell σ m m0 ∧
    SameOutside (eff ⟨0, job.tasks, 0⟩ m0.dmem) d (scratch m0 S) ∧ Kept m0.dmem d ∧
    (∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone) ∧
    RtStep rt T tbs off σ lines σ lines m0 { m0 with dmem := d }) fun m0 hm0 => ?_).mono fun st h => h.imp_right ?_
  · obtain ⟨hcp, hrsp, hsame, hkept, hrt0⟩ := id hm0
    have hsub : ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q := fun q => callee_scratch hrsp
    have htls0 : TlsScratch σ T tbs off lines m0.dmem := tlsScratch_congr htls hkept fun i hi q hq =>
      hsame q (fun h => (hstkO q h).2.2 i hi (.inl hq)) fun h => (hstart q h).1.2.2 i hi (.inl hq)
    have hJm : ∀ q, Jb q → (m0.dmem.get? q).isSome := fun q h => hkept q (O.mapped q h)
    have hinv : Inv m0.dmem := hInv _ _ hc0 (hag m0 hsame) hJm
    obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
    have run := L.quiet (run_kept (hrun _ hc0 m0 ⟨p1, p2, p3, p4, p5, fun q hs hq => (hJS q hq).1 (hsub q hs), p7, hinv,
      trivial, p10⟩ ⟨fun l hl => ⟨(hrt0.2.2.1 l hl).1, (hrt0.2.2.1 l hl).2.1⟩, fun q hq => (hstkO q (hsub q hq)).2.1⟩))
    refine run.mono fun st ⟨h, hso, hk⟩ => h.imp_left fun ⟨g1, g2, g3, hsv, hdf⟩ => ⟨g1, g2, hsv.1, hdf,
      ⟨m0, hm0, g3, hk, fun q hq hn => ?_, ?_⟩, fun q hq => ?_, fun q hq => hk q (hkept q (hstM q hq))⟩
    · rw [hso q fun h => ?_]
      · exact hn
      · have : (m0.dmem.get? q).isSome :=
          h.elim (fun h => hJm q (hW q h)) fun h => mapped_of_scratchRet p4 h
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
    · exact ProverX64V3Clmul.Runtime.rtStep_of_offRt (m' := { m0 with dmem := st.data.dmem }) hrt0 htls0 hk hso
        fun q h => h.elim (fun h => (hJS q (hW q h)).2.2.2) fun h => hstkO q (hsub q h)
    · -- the site's slots, the counts and the return address
      refine hso q fun h' => ?_
      rcases h' with h' | h'
      · rcases hq with h | h | h
        · exact (hWF q h').1 h
        · exact (hJS q (hW q h')).2.2.1 (hcnt q h)
        · exact (hWF q h').2 h
      · have h' := hsub q h'
        rcases hq with h | h | h
        · exact (hsl q (.inl h)).2.1 (scratch_scratchRet h')
        · exact (hpool q (hcnt q h)).2 (scratch_scratchRet h')
        · exact ret_off_scratch hpre.1.1 hpre.1.2.1 h h'
  rintro ⟨hpc, hi, hw, d, ⟨m0, h0, hso, hkd, hhole, hst⟩, hcd, hsd⟩
  obtain ⟨-, b2, b3, b4⟩ := h0.back hA hst hhole (fun q _ h => hkd q h) hw hsd
  have hrsp := h0.rsp
  have hsame := h0.same
  refine ⟨hpc, hi, ⟨0, hw⟩, ⟨σ, lines, ⟨⟨[⟨0, job.tasks, 0⟩], ⟨rfl, hn, Nat.le_refl _, hT, Nat.le_refl _⟩,
    fun q hq => ?_⟩, b2, fun _ h => (nomatch h), fun b hb h => ?_, b3, ⟨fun _ _ => rfl, b4⟩,
      hpre.2.2.2.2.2.2.2.2⟩⟩, .of_kept fun q hq => ?_⟩
  · simp only [not_or, not_and, Classical.not_not] at hq
    obtain ⟨n1, ⟨-, n2⟩, n3, -⟩ := hq
    show st.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ m.dmem).get? q
    rw [hsd q fun h => n2 (.inl h), hso q fun h => n1 (callee_scratch hrsp (scratch_scratchRet h))]
    by_cases hv : W ⟨0, job.tasks, 0⟩ q
    · exact hcf.2.1 _ _ _ (hag m0 hsame) q hv
    · exact (hcf.1 _ _ q hv).trans ((hsame q n1 fun h => n3 (.inl (.inl h))).trans (hcf.1 _ _ q hv).symm)
  · exact .inr (h.resolve_left fun h => h hb)
  · have ha : PoolMem (reg m .rdi) wp T m.dmem q := ⟨P.two, .inr (.inl hq)⟩
    rw [hsd q fun h => arr_pool hrt P hq (entry_pool h),
      hso q fun h => (hpool q ha).2 (scratch_scratchRet (callee_scratch hrsp (scratch_scratchRet h))),
      hcf.1 _ _ q fun h => (hJS q (hW q h)).2.2.1 ha]
    exact hsame q (fun h => (hpool q ha).2 (scratch_scratchRet h)) fun h => (hlate q (.inl h)).2.1 hq

end

end LibcWitness

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.DispatchAt.noStop
#guard_axioms ProverAsm.Runtime.LibcWitness.AloneAt.back
#guard_axioms ProverAsm.Runtime.LibcWitness.claims_alone
