module

public import ProverAsm.Runtime.LibcWitness.DrainStep
public import ProverAsm.Runtime.X64.MaskedHost
public import ProverAsm.Runtime.LibcWitness.TwoSite
public import ProverAsm.Runtime.LibcWitness.MallocStep

/-!
# An experiment: the abstract `drain` has an answer

`DrainOut` (`DrainStep.lean`) is an assumption on the answers of an abstract step. Here:

- `two_outs`: as it stands there, for EVERY end `out` of the wait, it can have no answer: two sites' ends at one call contradict each other. So `out` must be a function `Out` of the call's
  return address.
- `exists_answer`: with that, and with the site's premises shown on a host `Hm out` whose run cannot go on from `out` or from a stop entry, there is a library beside the program that
  meets the contract for ALL numbers of workers, jobs and ghost states at once, and each of its calls has an answer. The answer is the end of the run of the model's `drain` on one thread.
-/

namespace ProverAsm.Runtime.DrainStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LocalJob ProverAsm.Runtime.LibcWitness

@[expose] public section

/-- The run of the host ends where it reaches `out` or a stop. -/
def Ends (H : Host) (out : Int64) (stop : MachineState → Prop) : Prop := ∀ u, stop u ∨ u.pc = out → Dead H u

/-- The answers that meet the contract for each dispatch that the call at `st` can belong to. -/
def DrainAns (Hm : Int64 → Host) (Out : Int64 → Int64) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (st t : MachineState) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    @DrainPrem (Hm out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → Ends (Hm out) out stop → out = Out (retOf st.data) → @Opens (Hm out) S T wp priv o m J st → DrainDone Post out I stop m t

/-- **`drain`'s step for the sites whose wait ends at `Out` of the return address**, the site's premises shown on the host `Hm out`. Assumed until the thread model's `DrainEnds`. -/
def DrainOutAt [Host] (L : Lib) (Hm : Int64 → Host) (Out : Int64 → Int64) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
    @DrainPrem (Hm out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → Ends (Hm out) out stop → ∀ st, out = Out (retOf st.data) → @Opens (Hm out) S T wp priv o m J st →
      L.entry st.pc ∧ ∀ t, L.ans st t → DrainDone Post out I stop m t

end

public section

/-- **Two dispatches of one call with two ends leave no answer.** -/
theorem two_outs {out out' : Int64} {Post Post' : Ghost → DataMem → Prop} {I I' : MachineState → Prop} {m m' : MachineData} {t : MachineState} (hne : out ≠ out')
    (h : DrainDone Post out I (fun _ ↦ False) m t) (h' : DrainDone Post' out' I' (fun _ ↦ False) m' t) : False :=
  hne ((h.resolve_left id).1.symm.trans (h'.resolve_left id).1)

end

public section

section
variable [Host] {k : Nat} {lt lo lp : Option String}

/-- `drain_spec` from the call that the site has reached. -/
theorem drain_from_opens (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) {B S : Nat} {cell : BitVec 64}
    {dtpoff : Nat} {Op : OnceRun → Prop} (L : LibOk (wrt B) (BitVec.ofNat 64 tlsBase) Op) :
    ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
      DrainPrem (wrt B) S cell dtpoff T job c σ tbs lines Post slot out priv J I stop μ wp o m → ∀ st0, Opens S T wp priv o m J st0 → Eventually (step1 Host.exe) (DrainDone Post out I stop m) st0 := by
  rintro T job c σ tbs lines Post slot out priv J I stop μ wp o m ⟨hpre, hce, hrt, htls, -, hoff, P, -, hen, hex, hqo, hq, -, hsafe⟩ st0 hop
  obtain rfl : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [P.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp at *
  obtain ⟨hstk, halign, -, -, hc, -, hcell, -, -⟩ := id hpre
  have hT : 0 < T := by have := P.two; omega
  have hstk1 := hstk.1
  -- The runtime's memory names the dispatcher's block.
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    obtain ⟨h, hi⟩ := hrt.1
    rw [← (htls 0 hT).2.2.2.2.1, hi.tls0]
  obtain ⟨hpl, hown⟩ := placed_own (T := T) (σ := σ) hstk halign
  obtain ⟨hsl, X, Inv, fp, hs⟩ := hsafe _ _ hpl
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h =>
    h.elim hen.1.isSome_of_inRange hex.1.isSome_of_inRange
  have hDwp : Disp.wp ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ = wp := hwp
  obtain ⟨hloc, hkps⟩ := entry_local (D := ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, _, _, _, _, slot, priv, stop⟩) hT hstk
    (by rw [hDwp]; exact P) (fun _ => hown) hc hcell hoff (fun _ => rfl) hsl hcm
  have hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := fun q h => by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' => hb (.inl h'), fun h' => hb (.inr (.inl (by rw [hDwp]; exact ⟨P.two, .inr (.inl h')⟩)))⟩
  have hdf0 := (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).1
  have hret0 : ∀ q, InRange (rspOf m) 8 q → st0.data.dmem.get? q = m.dmem.get? q := fun q h =>
    (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).2 q (.inr (.inl h))
  have hE : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → st0.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 =>
    hop.eq hqo hen hstk h1 fun h => h2 (prk_start P hqo.woken h)
  have hK0 : Kept m.dmem st0.data.dmem := fun q h => hop.kept q (hqo.mapped q h)
  have hJ0 := hop.j
  have hpc0 := hop.pc
  have hr0 : rspOf st0.data = rspOf m := hop.rsp
  have hdi0 : reg st0.data .rdi = reg m .rdi := hop.rdi
  -- A parker word of a worker that had started is one that each worker has for itself.
  have hLoc : ∀ q, ¬ Disp.Local ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ q → st0.data.dmem.get? q = m.dmem.get? q := fun q hn =>
    hop.eq hqo hen hstk (fun h => hn (.inl (.inr h))) fun ⟨i, h0, hi, hw, h⟩ => hn (.inr (.inr (.inr ⟨i, h0, hi, by
      obtain ⟨harr, -⟩ := site_off hrt P hpv hqo.woken
      obtain ⟨e1, e2⟩ := started_congr (d := o.data.dmem) (d' := m.dmem)
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide)))
        (fun q hq => hqo.same q (fun h => (harr q hq).1 (.inl h)) (fun h => (harr q hq).1 (.inr (.inl h))) (fun h => (harr q hq).1 (.inr (.inr (.inl h))))
          (harr q hq).2 fun i h0 hi hw h => (harr q hq).1 (.inr (.inr (.inr ⟨i, h0, hi, hw, h⟩)))) hi
      rw [hDwp, e2]
      exact ⟨e1 hw, h⟩⟩)))
  obtain ⟨x, pc⟩ := st0
  dsimp only at hdf0 hret0 hE hK0 hpc0 hr0 hdi0 hLoc
  subst hpc0
  have hfarS : ∀ q, StartMem σ T tbs q → OffRt σ T tbs dtpoff lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h =>
    P.far q (.inr (.inr (.inr (.inl (.inl h)))))
  have hprex : DrainPre S T job cell c 0 x := DrainPre.congr hpre hr0 hdi0 hdf0 hK0 fun q hq => by
    rcases hq with hq | hq | hq
    · exact hE q (fun h => (P.far q (.inl ⟨P.two, .inl hq⟩)).2 (scratch_scratchRet h)) fun h => (P.late P.two q (.inl h)).1 hq
    · exact hE q (fun h => (P.far q (.inr (.inl hq))).2 (scratch_scratchRet h)) fun h => (P.late P.two q (.inl h)).2.2.1 hq
    · obtain ⟨-, -, v1, -, v2⟩ := P.vtable q hq
      exact hE q (fun h => v1 (scratch_scratchRet h)) fun h => v2 (.inl h)
  have hstkx := hprex.1
  have hretx : retOf x = retOf m := retOf_congr hr0 hret0
  have hKpx : ∀ q, Kp ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ q → x.dmem.get? q = m.dmem.get? q := fun q hq => hE q (hkps q hq).1 (hkps q hq).2
  -- From `drain`'s return, with the end's memory, the site's wait.
  have site : ∀ st : MachineState, st.pc = retOf m → rspOf st.data = rspOf m + 8#64 →
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = x.regs.get64 g) → st.data.df = false →
      (∃ γ : Ghost, (∀ j < entryClosed, ∀ d, EndMem S T (fun _ ↦ rspOf m - 16#64) m j st.data.dmem d →
        ∀ σ' d', Late (wrt B) T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') ∧ RtAt (wrt B) γ.rt st.data.dmem ∧
          ∀ q, Counts (reg m .rdi) q → ¬ γ.rt.own q) →
      (∀ q, slot q ∨ Counts (reg m .rdi) q → st.data.dmem.get? q = m.dmem.get? q) →
      (∀ q, scratch m (S + drainFrame) q → (st.data.dmem.get? q).isSome) →
      Eventually (step1 Host.exe) (fun st ↦ stop st ∨
        st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem) st := by
    rintro st h1 h2 h3 h4 ⟨γ, hP, hR, hO⟩ hk hmp
    have h0c : 0 < entryClosed := by unfold entryClosed; decide
    have he0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 := hen.of_agree fun i hi =>
      hk _ (.inr (.inl (inRange_ofNat hi (by decide))))
    have hx0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 := hex.of_agree fun i hi =>
      hk _ (.inr (.inr (inRange_ofNat hi (by decide))))
    have hI := hq.enter _ st hJ0 rfl hr0 hdi0 h1 h2 h3 h4 (fun q h => hk q (.inl h)) (fun q h => by rw [hk q (.inr h)]; exact hcm q h)
      ⟨0, h0c, he0⟩
    refine (site_run hq hI he0 hx0).mono fun st' ⟨g1, g2, g3, g4⟩ => .inr ⟨g1, g2, ⟨0, h0c, g3⟩, γ, ?_⟩
    have hnE : ∀ q, ¬ Counts (reg m .rdi) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h => g4 q fun h' => h (.inl h')
    have hR' : RtAt (wrt B) γ.rt st'.data.dmem := rtAt_congr hR (fun q ho => hnE q fun h => hO q h ho) (fun b hb q hq' => by
        by_cases hc : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
        · exact g3.1.1.isSome_of_inRange hc
        · rw [g4 q hc]; exact live_mapped hR hb hq') fun l hl i hi => hnE _ fun h =>
      (P.far _ (.inl ⟨P.two, .inl (counts_pool h)⟩)).1.2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
    refine hP 0 h0c _ ⟨?_, g3, ?_⟩ γ.rt _ (Late.refl hR')
    · rintro q ⟨w, -, hw⟩
      have hsc := hown q hw
      rw [g4 q fun h => (P.far q (.inl ⟨P.two, .inl (entry_pool h)⟩)).2 (scratch_scratchRet hsc), hmp q hsc,
        mapped_of_scratchRet hstk (scratch_scratchRet hsc)]
    · exact fun q _ hnc => hnE q hnc
  by_cases hge : job.tasks ≤ c
  · -- No task left.
    refine (drain_head hp hno hprex).bind fun st ⟨hdf1, hd1, hsv1, hst⟩ => ?_
    obtain ⟨hpc, hsp, -⟩ := hst.resolve_right fun h => by have := h.2.2.1; omega
    refine (drain_ret0 hp hno hpc (stackOk_zero hstkx) hsp hd1).bind fun st' ⟨⟨g1, g2, g3, g5⟩, g6⟩ =>
      site st' (g1.trans hretx) (by rw [g2, hr0]) (fun g hg => (hsv1.trans g5).1 g hg) (g6.trans hdf1) ?_
        (fun q h => by rw [g3]; exact hKpx q (.inr (.inr h))) fun q h => by rw [g3]; exact hK0 q (mapped_of_scratchRet hstk (scratch_scratchRet h))
    rw [g3]
    obtain ⟨γ, hγ, hP⟩ := machine_none hs hge (M := x.dmem) (fun q => ⟨hLoc q, fun h => hK0 q (hloc q (.inl h)).1⟩) fun q h => hKpx q (.inl h)
    refine ⟨γ, hP, ?_, fun q h => by rw [hγ]; exact (hloc q (.inr (.inr (.inr (.inr h))))).2.1⟩
    rw [hγ]
    exact rtAt_congr hrt (fun q ho => hE q (fun h => (hoff q (scratch_scratchRet h)).1 ho) fun h => (hfarS q h).1.1 ho)
      (fun b hb q hq' => hK0 q (live_mapped hrt hb hq')) fun l hl i hi => hE _
        (fun h => (hoff _ (scratch_scratchRet h)).2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide))
        fun h => (hfarS _ h).1.2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  · -- One claim, on the stack below `drain`'s frame.
    refine (drain_call hp hno hprex (by omega) (E := fun d ↦ (∃ γ : Ghost,
        (∀ j < entryClosed, ∀ d', EndMem S T (fun _ ↦ rspOf m - 16#64) m j d d' →
        ∀ σ' d'', Late (wrt B) T wp tbs γ.rt d' σ' d'' → Post { γ with rt := σ' } d'') ∧ RtAt (wrt B) γ.rt d ∧ ∀ q, Counts (reg m .rdi) q → ¬ γ.rt.own q) ∧
      (∀ q, slot q ∨ Counts (reg m .rdi) q → d.get? q = m.dmem.get? q) ∧ ∀ q, scratch m (S + drainFrame) q → (d.get? q).isSome)
      (Stp := stop) fun m0 h0 => ?_).bind fun st h => ?_
    rotate_left
    · rcases h with ⟨g1, g2, ⟨g3, g4, g5⟩, g6, g7⟩ | h
      · exact site st (g1.trans hretx) (by rw [g2, hr0]) g6 g7 g3 g4 g5
      · exact .done _ (.inl h)
    have hrsp0 : rspOf m0 = rspOf m - 16#64 := by rw [h0.rsp, hr0]
    have hsame : SameOutside x.dmem m0.dmem (scratch m (S + drainFrame)) := SameOutside.mono h0.same fun q hq => slot_scratch (by rwa [hr0] at hq)
    have hkp := fun q hq => (hsame q (hkps q hq).1).trans (hKpx q hq)
    have hcell0 : WordAt m0.dmem cell 8 0 := hcell.of_agree fun i hi => hkp _ (.inl (.inl (inRange_ofNat hi (by decide))))
    have hid0 : WordAt m0.dmem (tbs 0 + addrOf workerIdDtpoffLabel) 8 0 := by rw [← hce]; exact hcell0
    have hsub0 : ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q := fun q => callee_scratch hrsp0
    have hstk0 : StackOk m0 S ∧ (rspOf m0).toNat % 16 = 8 := by
      have h1 := hstk1
      unfold drainFrame at h1
      have h2 := hstk.2.1
      have e : (rspOf m0).toNat = (rspOf m).toNat - 16 := by rw [hrsp0]; bv_omega
      exact ⟨⟨by omega, by omega, fun i hi => h0.kept _ (hK0 _ (mapped_of_scratchRet hstk (scratch_scratchRet
        (hsub0 _ (inRange_ofNat hi (by omega))))))⟩, by omega⟩
    have hcp : ClaimPre S job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨c, job.tasks, 0⟩ m0 :=
      ⟨h0.rdi, h0.rsi, h0.rdx, hstk0.1, hstk0.2, fun _ _ h => h, hcell0, trivial, trivial, h0.df⟩
    exact (machine_run (tb := BitVec.ofNat 64 tlsBase) L hT htb hs (by dsimp only; omega) hcp hrsp0 (fun _ => hid0) hloc
      (fun q hn => (hsame q fun h => hn (.inl (.inr h))).trans (hLoc q hn)) (fun q h => h0.kept q (hK0 q h)) hkp).mono fun st h => h.imp_left fun he =>
        ⟨he.pc, he.rsp, he.saved, he.df,
          ⟨he.post.imp fun γ ⟨a, b, d⟩ => ⟨a, b, fun q hq => d q (.inr (.inr (.inr hq)))⟩, fun q hq => he.keep q (.inr (.inr hq)),
            fun q hq => he.loc q (.inl (.inr hq))⟩,
          fun q hq => (he.keep q (.inr (.inl (by rwa [hr0] at hq)))).trans (hret0 q (by rwa [hr0] at hq)).symm⟩

end

/-- **Each call has an answer that meets the contract for all dispatches it can belong to**, if the host `Hm out` runs each dispatch from its call to its end. -/
theorem answer_exists {Hm : Int64 → Host} {Out : Int64 → Int64} {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hrun : ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
      @DrainPrem (Hm out) rt S cell off T job c σ tbs lines Post slot out priv J I stop μ wp o m → ∀ st, @Opens (Hm out) S T wp priv o m J st →
        Eventually (step1 (@Host.exe (Hm out))) (DrainDone Post out I stop m) st) (st : MachineState) : ∃ t, DrainAns Hm Out rt S cell off st t := by
  have hd : ∀ {H : Host} {out : Int64} {Post : Ghost → DataMem → Prop} {I stop : MachineState → Prop} {m : MachineData}, Ends H out stop →
      ∀ u, DrainDone Post out I stop m u → Dead H u := fun h u hu ↦ h u (hu.imp id And.left)
  by_cases hex : ∃ Z : MachineState → Prop, (∀ u, Z u → Dead (Hm (Out (retOf st.data))) u) ∧ Eventually (step1 (@Host.exe (Hm (Out (retOf st.data))))) Z st
  · obtain ⟨Z, hZ, h⟩ := hex
    obtain ⟨t, ht⟩ := one_end hZ h
    refine ⟨t, fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop ↦ ?_⟩
    have hr := hrun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp st hop
    subst ho
    exact ht _ (hd he) hr
  · refine ⟨st, fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop ↦ ?_⟩
    have hr := hrun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp st hop
    subst ho
    exact absurd ⟨_, hd he, hr⟩ hex

/-- **The contract of the abstract `drain` can be met** beside each program `K` with no code at `drain`'s entry. -/
theorem lib_exists [K : Host] {Hm : Int64 → Host} {Out : Int64 → Int64} {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hoff : ∀ k d, Host.prog[k]? = some d → 0 < Host.layout.size k → Host.addrOf k = Kraken.label! drainLabel → IsData d)
    (hl : ∀ out, @Kraken.label! (@instLabelsOfHost (Hm out)) drainLabel = Kraken.label! drainLabel)
    (h : ∀ st, ∃ t, DrainAns Hm Out rt S cell off st t) : ∃ L : Lib, DrainOutAt L Hm Out rt S cell off :=
  ⟨{ entry := fun a ↦ a = Kraken.label! drainLabel, ans := DrainAns Hm Out rt S cell off, live := fun s _ _ ↦ h s, off := hoff },
    fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he _ ho hop ↦ ⟨(@Opens.pc (Hm out) _ _ _ _ _ _ _ _ hop).trans (hl out), fun _ ht ↦ ht T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop⟩⟩

/-! ## Two workers -/

section
attribute [local instance] ProverAsm.Runtime.LibcWitness.host

open ProverAsm.Runtime.LibcWitness.Two

/-- Nothing runs after the site's wait. -/
theorem two_dead (u : MachineState) (h : u.pc = sa 15) : Dead host u := by
  intro Q hQ
  have hd : Host.prog[siteAt + 15]? = some (.instr (.regular .W64 .W64 .ud2)) := site_at (by decide) rfl
  have hz : 0 < Host.layout.size (siteAt + 15) := host_size _ _ hd
  obtain ⟨d, pc⟩ := u
  dsimp only at h
  subst h
  rw [step_at hd hz] at hQ
  exact hQ.elim

/-- **The contract has an answer that is not empty, `T = 2`**: from the setup of the pool the witness's site reaches its call of `drain`, worker `1` not yet started. There the step has an
answer that meets the contract for each dispatch which that call can be, and this one is among them: the job's words are in place in it. -/
theorem two_answer : ∃ (_ : End) (st : MachineState) (t : MachineState), Opens 512 2 wE (fun _ ↦ False) ⟨o, sa 7⟩ m (SiteJ pE m) st ∧
    DrainAns (fun _ ↦ host) (fun _ ↦ sa 15) (wrt 64) 512 widCell 0 st t ∧ DrainDone (fun γ d ↦ Done γ.rt d) (sa 15) (SiteI pE m) (fun _ ↦ False) m t := by
  obtain ⟨_, E, -⟩ := run_live setup_site
  obtain ⟨k, hp⟩ := host_libc
  obtain ⟨_, hL⟩ := host_lib 64
  have hpr : DrainPrem (wrt 64) 512 widCell 0 2 job 0 σ2 tbE lines (fun γ d ↦ Done γ.rt d) (fun _ ↦ False) (sa 15) (fun _ ↦ False) (SiteJ pE m) (SiteI pE m)
      (fun _ ↦ False) siteμ wE ⟨o, sa 7⟩ m := by
    refine ⟨drainPre2, rfl, rtM, tls2, cellsGot2, fun p hp ↦ ?_, there2, ⟨by decide, by decide⟩, w_entry, w_exited, open2, wait2,
      ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩, fun stk mem hP ↦ ?_⟩
    · have := scrRet hp
      exact offRt (fun h ↦ by have := own2 h; omega) (by omega) (by omega)
    · let _ : Plc := ⟨stk, mem, hP⟩
      refine ⟨fun q hq ↦ (hq.elim id id).elim, _, GInv, gfp, Safe.post_mono (D := D) pair_safe fun γ M h j _ d hd σ' d' hl ↦ ⟨hl.rt, fun σ'' d'' hl' ↦ ?_⟩⟩
      exact post_after h hd (hl.trans hl')
  obtain ⟨st, hst⟩ := run_live (open_run hL.futexWake drainPre2.1 rtM there2 (fun _ h ↦ h.elim) open2)
  obtain ⟨t, ht⟩ := answer_exists (Hm := fun _ ↦ host) (Out := fun _ ↦ sa 15) (rt := wrt 64) (S := 512) (off := 0) (cell := widCell) (drain_from_opens hp libc_flags hL) st
  exact ⟨E, st, t, hst, ht, ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr (fun u hu ↦ two_dead u (hu.resolve_left id)) rfl hst⟩

/-- **The library itself**: beside the witness's program with data in the place of the model library there is an abstract library that meets `drain`'s contract for that site, for each number
of workers, each job and each state of the runtime. -/
theorem two_library : ∃ k, ∃ L : @Lib (host.mask (MallocStep.Body k libc.length)),
    @DrainOutAt (host.mask (MallocStep.Body k libc.length)) L (fun _ ↦ host) (fun _ ↦ sa 15) (wrt 64) 512 widCell 0 := by
  obtain ⟨k, hp⟩ := host_libc
  obtain ⟨_, hL⟩ := host_lib 64
  have e : @Kraken.label! (@instLabelsOfHost (host.mask (MallocStep.Body k libc.length))) drainLabel = Kraken.label! drainLabel := by
    rw [show @instLabelsOfHost (host.mask (MallocStep.Body k libc.length)) = @instLabelsOfHost host from mask_labels]
  refine ⟨k, @lib_exists (host.mask (MallocStep.Body k libc.length)) (fun _ ↦ host) (fun _ ↦ sa 15) (wrt 64) 512 0 widCell (fun i d hd hz ha ↦ ?_) (fun _ ↦ e.symm)
    (answer_exists (drain_from_opens hp libc_flags hL))⟩
  refine MallocStep.off_body (M := host) i d hd hz ?_
  rw [ha, e]
  exact MallocStep.label_entry hp (in_libc (N := pinned) (i := 51) (b := .label drainLabel :: _) rfl).cons.1 (in_libc (N := pinned) (i := 51) (b := .label drainLabel :: _) rfl).cons.2.cons.1

end

end

end ProverAsm.Runtime.DrainStep

#guard_axioms ProverAsm.Runtime.DrainStep.two_answer
#guard_axioms ProverAsm.Runtime.DrainStep.lib_exists
#guard_axioms ProverAsm.Runtime.DrainStep.two_library
