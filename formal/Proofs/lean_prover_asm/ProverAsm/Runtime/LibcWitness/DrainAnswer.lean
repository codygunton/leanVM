module

public import ProverAsm.Runtime.LibcWitness.DrainStep
public import ProverAsm.Runtime.X64.MaskedHost
public import ProverAsm.Runtime.LibcWitness.TwoSite
public import ProverAsm.Runtime.LibcWitness.MallocStep
public import ProverAsm.Runtime.LibcWitness.Pinned.Lib

/-!
# An experiment: the abstract `drain` has an answer

`DrainOutAt` (`DrainStep.lean`) is an assumption on the answers of an abstract step. Here:

- `two_outs`: an answer cannot be at two ends `out` of the wait. So `out` must be a function `Out` of the call's return address.
- `answer_exists`: with that, and if the run of the program with the library's `drain` ends at `out` and at the labels `ls`, there is a library beside the program that meets the contract for ALL numbers of
  workers, jobs and ghost states at once, and each of its calls has an answer. The answer is the end of the run of the model's `drain` on one thread.
-/

namespace ProverAsm.Runtime.DrainStep

open ProverX64V3Clmul.Isa
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LocalJob ProverAsm.Runtime.LibcWitness

public section

/-- **Two dispatches of one call with two ends leave no answer.** -/
theorem two_outs {out out' : Int64} {Post Post' : Ghost → DataMem → Prop} {I I' : MachineState → Prop} {m m' : MachineData} {t : MachineState} (hne : out ≠ out')
    (h : DrainDone Post out I (fun _ ↦ False) m t) (h' : DrainDone Post' out' I' (fun _ ↦ False) m' t) : False :=
  hne ((h.resolve_left id).1.symm.trans (h'.resolve_left id).1)

end

public section

section
variable [Host] {eo : Executable} {k : Nat} {lt lo lp : Option String}

/-- `drain_spec` from the call that the site has reached. -/
theorem drain_from_opens (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) {B S : Nat} {cell : BitVec 64}
    {dtpoff : Nat} {Op : OnceRun → Prop} (L : LibOk (wrt B) (BitVec.ofNat 64 tlsBase) Op) :
    ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
      DrainPrem eo Host.exe ‹Host› (wrt B) S cell dtpoff T job c σ tbs lines Post slot out priv J I stop μ wp o m → ∀ st0, Opens S T wp priv o m J st0 → Eventually (step1 Host.exe) (DrainDone Post out I stop m) st0 := by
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

/-- **Each call has an answer that meets the contract for all dispatches it can belong to**: `Hm out` is the program with the library's `drain`, its run ends at `out` and at `ls`, and it runs each dispatch from its call
to its end. -/
theorem answer_exists [K : Host] {Hm : Int64 → Host} {ls : List Label} {Out : Int64 → Int64} {rt : Runtime} {S off : Nat} {cell : BitVec 64} (hu : ∀ out, Under (Hm out) (K.haltAt ls out))
    (hv : ∀ out, Serves K (Hm out) (EndsAt ls out)) (hz : ∀ a u, EndsAt ls (Out a) u.pc → Dead (Hm (Out a)) u)
    (hrun : ∀ (a : Int64) (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
      @DrainPrem (@instLabelsOfHost (Hm (Out a))) (@Host.exe K) (@Host.exe (Hm (Out a))) (Hm (Out a)) rt S cell off T job c σ tbs lines Post slot (Out a) priv J I stop μ wp o m →
      ∀ st, @Opens (Hm (Out a)) S T wp priv o m J st → Eventually (step1 (@Host.exe (Hm (Out a)))) (DrainDone Post (Out a) I stop m) st) (st : MachineState) : ∃ t, DrainAns ls Out rt S cell off st t := by
  have hd : ∀ {Post : Ghost → DataMem → Prop} {I stop : MachineState → Prop} {m : MachineData}, SiteEnds ls (Out (retOf st.data)) I stop m →
      ∀ u, DrainDone Post (Out (retOf st.data)) I stop m u → Dead (Hm (Out (retOf st.data))) u := fun h u hu ↦ hz _ u (hu.elim (fun hs ↦ .inr (h.1 u hs)) fun h ↦ .inl h.1)
  have key : ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
      (Post : Ghost → DataMem → Prop) (slot priv : BitVec 64 → Prop) (J I stop : MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData),
      DrainPrem Host.exe Host.exe (K.haltAt ls (Out (retOf st.data))) rt S cell off T job c σ tbs lines Post slot (Out (retOf st.data)) priv J I stop μ wp o m → SiteEnds ls (Out (retOf st.data)) I stop m →
      Opens S T wp priv o m J st → Eventually (step1 (@Host.exe (Hm (Out (retOf st.data))))) (DrainDone Post (Out (retOf st.data)) I stop m) st := by
    intro T job c σ tbs lines Post slot priv J I stop μ wp o m hp he hop
    have V := hv (Out (retOf st.data))
    have hp' : DrainPrem (@Host.exe K) (@Host.exe (Hm (Out (retOf st.data)))) (Hm (Out (retOf st.data))) rt S cell off T job c σ tbs lines Post slot (Out (retOf st.data)) priv J I stop μ wp o m := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hq, hs, hsafe⟩ := hp
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hq.of_steps he.2 V.step V.one V.atomic, hs, fun stk mem P ↦ ⟨(hsafe stk mem P).1, by
        obtain ⟨-, X, Inv, fp, h⟩ := hsafe stk mem P
        exact ⟨X, Inv, fp, @Safe.under _ (Hm (Out (retOf st.data))) (hu _) _ _ _ _ _ h⟩⟩⟩
    have h := hrun (retOf st.data) T job c σ tbs lines Post slot priv J I stop μ wp o m
    rw [V.labels] at h
    exact h hp' st (@Opens.mk (Hm (Out (retOf st.data))) S T wp priv o m J st hop.j (by rw [V.labels]; exact hop.pc) hop.rsp hop.rdi hop.kept hop.entry hop.same)
  by_cases hex : ∃ Z : MachineState → Prop, (∀ u, Z u → Dead (Hm (Out (retOf st.data))) u) ∧ Eventually (step1 (@Host.exe (Hm (Out (retOf st.data))))) Z st
  · obtain ⟨Z, hZ, h⟩ := hex
    obtain ⟨t, ht⟩ := one_end hZ h
    refine ⟨t, fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop ↦ ?_⟩
    subst ho
    exact ht _ (hd he) (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp he hop)
  · refine ⟨st, fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop ↦ ?_⟩
    subst ho
    exact absurd ⟨_, hd he, key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp he hop⟩ hex

/-- **The contract of the abstract `drain` can be met** beside each program `K` with no code at `drain`'s entry. -/
theorem lib_exists [K : Host] {ls : List Label} {Out : Int64 → Int64} {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hoff : ∀ k d, Host.prog[k]? = some d → 0 < Host.layout.size k → Host.addrOf k = Kraken.label! drainLabel → IsData d)
    (h : ∀ st, ∃ t, DrainAns ls Out rt S cell off st t) : ∃ L : Lib, DrainOutAt L ls Out rt S cell off :=
  ⟨{ entry := fun a ↦ a = Kraken.label! drainLabel, ans := DrainAns ls Out rt S cell off, live := fun s _ _ ↦ h s, off := hoff },
    fun T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he _ ho hop ↦ ⟨hop.pc, fun _ ht ↦ ht T job c σ tbs lines Post slot out priv J I stop μ wp o m hp he ho hop⟩⟩

end

public section

section
variable [M : Host] {kl kc ks ko B : Nat} {lt lo lp : Option String}

/-- A function's label in the library is at the address of the code after it. -/
theorem lib_label {N : Names} {j : Nat} {l : Label} {i : Instr} (hp : NativeRustcX64.Placed (libcOf N) kl) (h : (libcOf N)[j]? = some (.label l)) (h' : (libcOf N)[j + 1]? = some (.instr i)) :
    kl + (j + 1) < kl + (libcOf N).length ∧ 0 < Host.layout.size (kl + (j + 1)) ∧ Host.addrOf (kl + (j + 1)) = Kraken.label! l := by
  have hl := (List.getElem?_eq_some_iff.1 h').1
  have g : ∀ {j d}, (libcOf N)[j]? = some d → Host.prog[kl + j]? = some d := fun {j d} h ↦
    (List.isInfixAt_iff_getElem?.1 hp.1 j (List.getElem?_eq_some_iff.1 h).1).trans ((List.getElem?_eq_getElem _).symm.trans h)
  refine ⟨by omega, instr_size_pos (g h'), ?_⟩
  rw [hp.label h, ← Nat.add_assoc, Host.addrOf_succ (g h)]
  have : Host.layout.size (kl + j) = 0 := by
    unfold Kraken.Layout.size
    rw [g h]
  rw [this]
  exact Int64.add_zero _

/-- **One library beside the program, with `drain`'s contract for the site that ends at `out` and the futex wake's.** `M` is the program with the model library's code, also where `out` holds data. The library stands beside
`M` with data in that code's place. Each call of `drain` has an answer, and each other call that does not return into the library. -/
theorem site_library (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) kl) (hdf : DfKept) (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) {out : Int64}
    (hpo : @NativeRustcX64.Placed (M.haltAt [] out) (libcOf { topology := lt, once := lo, pool := lp }) kl)
    (hc : @NativeRustcX64.Placed (M.haltAt [] out) Common.Memcpy.code kc) (hs : @NativeRustcX64.Placed (M.haltAt [] out) Common.Memset.code ks) (ho : @NativeRustcX64.Placed (M.haltAt [] out) OnceCall.code ko)
    {S off : Nat} {cell : BitVec 64} : ∃ L : @Lib (M.mask (MallocStep.Body kl (libcOf { topology := lt, once := lo, pool := lp }).length)),
      @DrainOutAt (M.mask (MallocStep.Body kl (libcOf { topology := lt, once := lo, pool := lp }).length)) L [] (fun _ ↦ out) (wrt B) S cell off ∧
      (∀ S', @WakeL (M.mask (MallocStep.Body kl (libcOf { topology := lt, once := lo, pool := lp }).length)) L S') ∧
      ∀ s, L.entry s.pc → s.pc = Kraken.label! drainLabel ∨ ¬ L.entry (retOf s.data) → ∃ t, L.ans s t := by
  set N : Names := { topology := lt, once := lo, pool := lp } with hN
  set n := (libcOf N).length with hn
  have e : @instLabelsOfHost (M.mask (MallocStep.Body kl n)) = @instLabelsOfHost M := mask_inst
  have hd := lib_label hp (in_libc (N := N) (i := 51) rfl).cons.1 (in_libc (N := N) (i := 51) rfl).cons.2.cons.1
  have hw := lib_label hp (in_libc (N := N) (i := 16) rfl).cons.1 (in_libc (N := N) (i := 16) rfl).cons.2.cons.1
  have hdE : MallocStep.Entry M kl n (Kraken.label! drainLabel) := ⟨_, ⟨Nat.le_add_right _ _, hd.1⟩, hd.2⟩
  have hwE : MallocStep.Entry M kl n (Kraken.label! "syscall") := ⟨_, ⟨Nat.le_add_right _ _, hw.1⟩, hw.2⟩
  have hne : Kraken.label! "syscall" ≠ Kraken.label! drainLabel := fun h ↦ by
    have := addr_unique hw.2.1 hd.2.1 (hw.2.2.trans (h.trans hd.2.2.symm))
    exact absurd (Nat.add_left_cancel this) (by decide +kernel)
  have hA := @answer_exists (M.mask (MallocStep.Body kl n)) (fun out ↦ M.haltAt [] out) [] (fun _ ↦ out) (wrt B) S off cell (fun _ ↦ halt_under) (fun _ ↦ serves_halt mask_under)
    (fun _ u h ↦ halt_dead (.inl (h.resolve_right fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil)))
    fun _ T job c σ tbs lines Post slot priv ↦ @drain_from_opens (M.haltAt [] out) _ kl lt lo lp hpo hno B S cell off _ (@lib_pinned (M.haltAt [] out) kl kc ks ko B N hpo hno hc hs ho) T job c σ tbs lines Post slot _ priv
  let ans (s t : MachineState) : Prop := if s.pc = Kraken.label! drainLabel then @DrainAns (M.mask (MallocStep.Body kl n)) [] (fun _ ↦ out) (wrt B) S cell off s t
    else ∀ Q : MachineState → Prop, Eventually (step1 (@Host.exe (MallocStep.back M kl n s))) (fun u ↦ Back s u ∧ Q u) s → Q t
  have hans : ∀ s, MallocStep.Entry M kl n s.pc → s.pc = Kraken.label! drainLabel ∨ ¬ MallocStep.Entry M kl n (retOf s.data) → ∃ t, ans s t := fun s _ h ↦ by
    by_cases hs : s.pc = Kraken.label! drainLabel
    · exact (hA s).imp fun t ht ↦ by unfold ans; rw [ite_eq_left hs]; exact ht
    · exact (one_answer (MallocStep.back_dead s (h.resolve_left hs))).imp fun t ht ↦ by unfold ans; rw [ite_eq_right hs]; exact ht
  refine ⟨@HostLib.mk _ _ (MallocStep.Entry M kl n) ans (fun s h h' ↦ hans s h (.inr h')) MallocStep.off_body, ?_, fun S' ↦ ?_, hans⟩
  · intro T job c σ tbs lines Post slot out' priv J I stop μ wp o m hpr he st ho hop
    have hpc : st.pc = Kraken.label! drainLabel := by
      have := @Opens.pc (M.mask (MallocStep.Body kl n)) _ _ _ _ _ _ _ _ hop
      rw [e] at this
      exact this
    refine ⟨by show MallocStep.Entry M kl n st.pc; rw [hpc]; exact hdE, fun t ht ↦ ?_⟩
    have ht : ans st t := ht
    unfold ans at ht
    rw [ite_eq_left hpc] at ht
    exact ht T job c σ tbs lines Post slot out' priv J I stop μ wp o m hpr he ho hop
  · unfold WakeL
    rw [e]
    intro m hm
    refine .step _ _ (.inl ⟨hwE, fun t ht ↦ ?_⟩) fun _ h ↦ .done _ h
    have ht : ans ⟨m, Kraken.label! "syscall"⟩ t := ht
    unfold ans at ht
    rw [ite_eq_right hne] at ht
    have h : @FutexWakeSpec (MallocStep.back M kl n ⟨m, Kraken.label! "syscall"⟩) S' := @futexWake_spec (MallocStep.back M kl n ⟨m, Kraken.label! "syscall"⟩) _ _ _ (MallocStep.back_placed hp _) hdf.mask
    unfold FutexWakeSpec at h
    rw [show @instLabelsOfHost (MallocStep.back M kl n ⟨m, Kraken.label! "syscall"⟩) = @instLabelsOfHost M from mask_labels] at h
    exact ht _ (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h⟩) (h m hm))

end

end

end ProverAsm.Runtime.DrainStep

#guard_axioms ProverAsm.Runtime.DrainStep.site_library
#guard_axioms ProverAsm.Runtime.DrainStep.drain_from_opens
#guard_axioms ProverAsm.Runtime.DrainStep.lib_exists
