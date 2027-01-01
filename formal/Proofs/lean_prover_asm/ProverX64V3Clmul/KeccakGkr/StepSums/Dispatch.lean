module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Claim
public import ProverAsm.Runtime.ClaimDrains
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
public import ProverX64V3Clmul.KeccakGkr.StepSums.Code1
public import ProverX64V3Clmul.KeccakGkr.StepSums.Code2

/-!
# `step_sums`' sums job under the pool's contract

`Inv.congr`: a claim finds the job's invariant whatever the other claims wrote, for it speaks of bytes that no claim writes. `SiteBytes`: what a
dispatch site shows of the job's bytes. `dispatch`: from a site's `DispatchAt`, the pool's dispatches (`ClaimDrains`) and the trampoline's
confined walk (`claimRun`), the dispatch ends at the site's `out`, or stops, with the buffer as all the tasks leave it; on a buffer of zeros, the
model's sums (`dispatch_sums`).
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement (F192At)

/-! ## The invariant reads the job's bytes only -/

public section

variable [Kraken.Labels] {y : Layout} {d d' : DataMem}

/-- **The job's memory, from the bytes that it reads.** -/
theorem JobEnv.congr (h : JobEnv y d) (hd : ∀ q, Reads y q → d'.get? q = d.get? q) : JobEnv y d' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.nw
  -- a word in one of the objects
  have w : ∀ {a : BitVec 64} {n v : Nat}, NoWrap a n → (∀ q, InRange a n q → Reads y q) → ∀ o, o + 8 ≤ n →
      WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun {a n v} hn hr o ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hd _ (hr _ (inRange_ofNat (by omega) (by unfold NoWrap at hn; omega)))
  have w0 : ∀ {a : BitVec 64} {n v : Nat}, NoWrap a n → (∀ q, InRange a n q → Reads y q) → 8 ≤ n → WordAt d a 8 v → WordAt d' a 8 v :=
    fun {a n v} hn hr h8 hw ↦ hw.of_agree fun i hi ↦ hd _ (hr _ (inRange_ofNat (by omega) (by unfold NoWrap at hn; omega)))
  have r1 : ∀ q, InRange y.e 8 q → Reads y q := fun q hq ↦ .inl hq
  have r2 : ∀ q, InRange y.pr 16 q → Reads y q := fun q hq ↦ .inr (.inl hq)
  have r3 : ∀ q, InRange y.fr 8 q → Reads y q := fun q hq ↦ .inr (.inr (.inl hq))
  have r4 : ∀ q, InRange y.f 40 q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inl hq)))
  have r5 : ∀ q, InRange y.view 24 q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))
  have r6 : ∀ q, InRange y.np 8 q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))
  have r7 : ∀ q, InRange y.gv 24 q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  have r8 : ∀ q, InRange y.gp (24 * y.gs.length) q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  have r9 : ∀ i < y.gs.length, ∀ q, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q → Reads y q := fun i hi q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hq⟩))))))))
  have r10 : ∀ q, InRange y.fv 24 q → Reads y q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  have r11 : ∀ q, InRange y.fp (56 * y.gs.length) q → Reads y q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
  have r12 : ∀ b ∈ y.foldBls, ∀ q, InRange b.1 b.2 q → Reads y q := fun b hb q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, hb, hq⟩)))))))))))
  have r13 : ∀ q, InRange y.cp (8 * y.committed.size) q → Reads y q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))))
  have r14 : ∀ q, InRange (addrOf permLabel) 512 q → Reads y q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))))))
  have r15 : ∀ N ∈ FoldGroup.chunkCounts, Reads y (addrOf (FoldGroup.maskLabel N)) := fun N hN ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨N, hN, rfl⟩)))))))))))))
  have ag : ∀ {a : BitVec 64} {n o m : Nat}, a.toNat + n ≤ 2 ^ 64 → (∀ q, InRange a n q → Reads y q) → o + m ≤ n →
      AgreeOn d d' (a + BitVec.ofNat 64 o) m := fun {a n o m} hn hr ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hd _ (hr _ (inRange_ofNat (by omega) (by omega)))
  have ag0 : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → (∀ q, InRange a n q → Reads y q) → AgreeOn d d' a n := fun {a n} hn hr i hi ↦
    hd _ (hr _ (inRange_ofNat hi (by omega)))
  refine { h with
    e := w0 n1 r1 (by decide) h.e
    pr := ⟨w0 n2 r2 (by decide) h.pr.1, w n2 r2 8 (by decide) h.pr.2⟩
    fr := w0 n4 r3 (by decide) h.fr
    f := ⟨w0 n5 r4 (by decide) h.f.1, w n5 r4 8 (by decide) h.f.2.1, w n5 r4 16 (by decide) h.f.2.2.1, w n5 r4 24 (by decide) h.f.2.2.2.1,
      w n5 r4 32 (by decide) h.f.2.2.2.2⟩
    view := ⟨w0 n3 r5 (by decide) h.view.1, w n3 r5 8 (by decide) h.view.2.1, w n3 r5 16 (by decide) h.view.2.2⟩
    np := w0 n8 r6 (by decide) h.np
    gv := ⟨w n6 r7 8 (by decide) h.gv.1, w n6 r7 16 (by decide) h.gv.2⟩
    fv := ⟨w n7 r10 8 (by decide) h.fv.1, w n7 r10 16 (by decide) h.fv.2⟩
    groups := ⟨h.groups.1, fun i hi ↦ ?_⟩
    folds := ⟨h.folds.1, fun i hi ↦ ?_⟩
    committed := ⟨h.committed.1, h.committed.2.1, h.committed.2.2.1, fun i hi ↦ ?_⟩
    perm := ⟨h.perm.1.of_agree fun i hi ↦ hd _ (r14 _ (inRange_ofNat hi (by decide))), h.perm.2⟩
    masks := fun N hN ↦ ⟨(h.masks N hN).1.of_agree fun i hi ↦ ?_, (h.masks N hN).2⟩ }
  · obtain ⟨g1, g2, g3, g4⟩ := h.groups.2 i hi
    have hg := h.groups.1
    exact ⟨usizeAt_keep g1 (ag (n := 24 * y.gs.length) hg r8 (by omega)), usizeAt_keep g2 (ag (n := 24 * y.gs.length) hg r8 (by omega)),
      usizeAt_keep g3 (ag (n := 24 * y.gs.length) hg r8 (by omega)), usizesAt_keep g4 (ag0 g4.1 (r9 i hi))⟩
  · have hb := h.foldB hi
    have b1 := hb ((y.tns.getD i (0, 0)).1, 6216 * ((y.row (y.grp i)).size / 8)) (List.mem_cons_self ..)
    have b2 := hb ((y.tns.getD i (0, 0)).2, 64 * (24 * ((y.row (y.grp i)).size / 8))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have a1 : AgreeOn d d' (y.tns.getD i (0, 0)).1 (6216 * ((y.row (y.grp i)).size / 8)) := ag0 (h.foldNw _ b1) (r12 _ b1)
    have a2 : AgreeOn d d' (y.tns.getD i (0, 0)).2 (64 * (24 * ((y.row (y.grp i)).size / 8))) := ag0 (h.foldNw _ b2) (r12 _ b2)
    have a3 : AgreeOn d d' (y.fp + BitVec.ofNat 64 (56 * i)) 56 := ag (n := 56 * y.gs.length) h.folds.1 r11 (by omega)
    exact foldAt_keep (h.folds.2 i hi) a3 a1 a2
  · obtain ⟨k1, k2, k3⟩ := h.committed.2.2.2 i hi
    refine ⟨k1, fun j hj ↦ ?_, k3⟩
    rw [← k2 j hj]
    refine hd _ (r13 _ ?_)
    have hj8 : j < 8 := by simpa [ProverAsm.Statement.leBytes] using hj
    have hi' : i < y.committed.size := by simpa using hi
    have hn : y.cp.toNat + 8 * y.committed.size ≤ 2 ^ 64 := by simpa using h.committed.2.2.1
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofNat (by omega) (by omega)
  · have : i = 0 := by omega
    subst this
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hd _ (r15 N hN)

/-- **A claim finds the invariant**: from the bytes that it reads, and the job's bytes mapped. -/
theorem Inv.congr (h : Inv y d) (hd : ∀ q, RdG y q → d'.get? q = d.get? q) (hm : ∀ q, Bytes y q → (d'.get? q).isSome) : Inv y d' :=
  ⟨h.env.congr fun q hq ↦ hd q (.inl hq), hm, h.bufN, h.sep⟩

end

/-! ## The dispatch -/

@[expose] public section

/-- **What a dispatch site shows of the job's bytes**: they are off `drain`'s stack, the workers' numbers, the bytes that no claim may touch and
the runtime's memory; the pool's code reads none of the buffer's. -/
structure SiteBytes [Kraken.Labels] (y : Layout) (D : ProverAsm.Runtime.Disp) : Prop where
  off : ∀ q, Bytes y q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  fixed : ∀ q, InRange y.buf (24 * y.N) q → ¬ D.Fixed q

end

public section

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {wp : BitVec 64} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
  {L : Lay} {k : Nat} {code : List Directive} (C : TrampCode L code)

omit [Host] in
/-- A site's bytes are the job's, for the pool's contract. -/
theorem SiteBytes.jobOk [Kraken.Labels] {y : Layout} {D : ProverAsm.Runtime.Disp} (h : SiteBytes y D) (hm : ∀ q, Bytes y q → (D.m.dmem.get? q).isSome) :
    JobOk D (Bytes y) (fun _ ↦ RdG y) (regionsW y.reg y.tasks) where
  mapped := hm
  off := h.off
  reads _ q _ hq := hq.elim (fun hq ↦ .inl (.inl hq)) fun hq ↦ .inr ⟨"memset", by simp, hq⟩
  writes _ q _ hq := ⟨.inr (y.regionsW_buf hq), h.fixed q (y.regionsW_buf hq)⟩

include C

/-- **The sums' dispatch from its opening**, for any set of stops `Stp` of the site: it stops there, or the site is at `out` in a state of its own
invariant, the wait over, memory as `DrainEnd` says, and the buffer as all the tasks leave it. -/
theorem dispatch {Stp : MachineState → Prop} (hd : ClaimDrains rt S cell off) (hp : Placed code k) (hL : L = L1 ∨ L = L2) (hF : FoldsPlaced)
    (hS : stackRoom L rt.budget S) (y : Layout) (hK : y.K = L.K) (htr : code[0]? = some (.label y.tramp))
    (hA : DispatchAt rt S T tbs off (job y) cell σ lines wp o m slot priv out J₀ I Stp) (hinv : Inv y m.dmem)
    (hs : ∀ stk mem, SiteBytes y (dispOf rt S T tbs off (job y) cell σ lines 0 m slot priv Stp stk mem)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (job y) 0 y.eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
      Woken T wp σ.thr m.dmem st.data.dmem ∧
      ∀ q, InRange y.buf (24 * y.N) q → st.data.dmem.get? q = (tasksRun y.task y.tasks m.dmem).get? q) o := by
  have ewp := there_wp hA.there
  subst ewp
  have E := hA.entry (fun _ ↦ 0) m.dmem
  have hs0 := hs (fun _ ↦ 0) m.dmem
  have hT2 := hA.there.two
  -- the job's bytes and the GOT slot are off the dispatcher's number
  have hcell : ∀ i < 8, ¬ Bytes y (cell + BitVec.ofNat 64 i) := fun i hi hb ↦
    (hs0.off _ hb).2.1 (.inl (inRange_ofNat hi (by decide)))
  have hcellR : ∀ i < 8, ¬ RdG y (cell + BitVec.ofNat 64 i) := fun i hi hr ↦ hr.elim (fun hr ↦ hcell i hi (.inl hr)) fun hr ↦ by
    refine CallGot.not_apart ⟨"memset", by simp, hr⟩ ((hA.cells 0 (by omega)).2 _ (.inl ?_))
    rw [← hA.cellEq]
    exact inRange_ofNat hi (by decide)
  have hTR := y.taskRegions hinv.bufN (fun i hi hb ↦ hcell i hi (.inr hb)) y.tasks
  have hap : ∀ c c', ClaimOf T (job y).tasks c → ClaimOf T (job y).tasks c' → RangesApart c c' → ∀ q, regionsW y.reg y.tasks c q →
      ¬ regionsW y.reg y.tasks c' q ∧ ¬ RdG y q := fun c c' _ _ hra q hq ↦
    regions_apartR (R := fun _ ↦ RdG y) hTR (fun _ t ht p hr hR ↦ by
      obtain ⟨e, -, -, he, hre⟩ := hr
      exact hinv.sep p (y.elReg_buf he hre) hR) hra q hq
  refine (ClaimRunIn.drained hd hA (claimRun C hp hL hF rt hS y hK htr cell) (regions_confinedR hTR fun _ i hi ↦ hcellR i hi) hap
    (fun stk mem ↦ (hs stk mem).jobOk hinv.mapped) fun c d hc hag hm ↦ hinv.congr (fun q hq ↦ hag q (.inl hq)) hm).mono fun st hst ↦ ?_
  refine hst.imp_right fun ⟨hpc, hI, hw, hE, hwk⟩ ↦ ⟨hpc, hI, hw, hE, hwk, fun q hq ↦ ?_⟩
  obtain ⟨σ', lines', hE⟩ := hE
  obtain ⟨cs, hti, hso⟩ := hE.run
  obtain ⟨o1, o2, o3, o4⟩ := hs0.off q (.inr hq)
  have pool : InRange (reg m .rdi) poolBytes q → False := fun h ↦ o3 (.inl (.inl h))
  have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
  have hwnw : NoWrap (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) (workerBytes * T) := (hA.rtAt.2.1.2.2 _ hA.there.live.2.1).2.1
  have hti' : Tiles T 0 y.tasks cs := hti
  rw [← runClaims_regions hti']
  refine hso q ?_
  rintro (h | h | h | ⟨h, -⟩)
  · exact o1 h
  · refine pool ?_
    unfold NoWrap poolBytes at hpnw
    rcases h with h | h | h
    · unfold InRange poolBytes poolCounter at *; bv_omega
    · unfold InRange poolBytes poolEntry at *; bv_omega
    · unfold InRange poolBytes poolExited at *; bv_omega
  · rcases h with (h | ⟨i, -, hi, h⟩) | ⟨i, -, hi, h⟩
    · exact o3 (.inl (.inr (.inr (.inr (.inr ⟨hT2, h⟩)))))
    · exact o2 (.inr ⟨E.idsOk, i, hi, by rw [E.idAt]; exact h⟩)
    · refine o3 (.inl (.inr (.inl ⟨hT2, .inr (.inl ?_)⟩)))
      show InRange (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) (workerBytes * T) q
      unfold NoWrap workerBytes at hwnw
      unfold InRange workerBytes at *
      bv_omega
  · rcases h with h | h | ⟨i, hi, h⟩
    · exact o4.1 h
    · have := hinv.mapped q (.inr hq)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact o4.2.2 i hi (.inr h)

/-- **The sums of a dispatch on a buffer of zeros** are the model's `stepSums`. -/
theorem dispatch_sums {Stp : MachineState → Prop} (hd : ClaimDrains rt S cell off) (hp : Placed code k) (hL : L = L1 ∨ L = L2) (hF : FoldsPlaced)
    (hS : stackRoom L rt.budget S) (y : Layout) (hK : y.K = L.K) (htr : code[0]? = some (.label y.tramp))
    (hA : DispatchAt rt S T tbs off (job y) cell σ lines wp o m slot priv out J₀ I Stp) (hinv : Inv y m.dmem)
    (hs : ∀ stk mem, SiteBytes y (dispOf rt S T tbs off (job y) cell σ lines 0 m slot priv Stp stk mem))
    (hz : ∀ q, InRange y.buf (24 * y.N) q → m.dmem.get? q = some 0) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (job y) 0 y.eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
      Woken T wp σ.thr m.dmem st.data.dmem ∧
      y.sums.size = y.N ∧ ∀ e < y.N, F192At (fun _ ↦ True) st.data.dmem (y.elA e) (y.sums.getD e 0)) o := by
  refine (dispatch C hd hp hL hF hS y hK htr hA hinv hs).mono fun st hst ↦ hst.imp_right fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, ?_⟩
  have hs0 := hs (fun _ ↦ 0) m.dmem
  exact y.sums_at (y.el_taskRegions (cell := cell) hinv.bufN fun i hi hb ↦ (hs0.off _ (.inr hb)).2.1 (.inl (inRange_ofNat hi (by decide))))
    hinv.env.gs hinv.env.nLog9 hinv.env.n_pos hz h6

end

/-! ## The two instances -/

public section

variable [Host] {k : Nat}

/-- **`step_sums::<1>`'s trampoline**, `open`'s, on a claim of its job. -/
theorem claimRun1 (hp : Placed OpenStepSumsClosure03.code k) (hF : FoldsPlaced) (rt : Runtime) {S T : Nat} (hS : stackRoom L1 rt.budget S)
    (y : Layout) (hK : y.K = 1) (htr : OpenStepSumsClosure03.code[0]? = some (.label y.tramp)) (cell : BitVec 64) {stop : MachineState → Prop} :
    ClaimRunIn rt S T (job y) cell (Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop :=
  claimRun K1.tramp hp (.inl rfl) hF rt hS y hK htr cell

/-- **`step_sums::<2>`'s trampoline**, `Witness::prove`'s, on a claim of its job. -/
theorem claimRun2 (hp : Placed OpenStepSumsClosure04.code k) (hF : FoldsPlaced) (rt : Runtime) {S T : Nat} (hS : stackRoom L2 rt.budget S)
    (y : Layout) (hK : y.K = 2) (htr : OpenStepSumsClosure04.code[0]? = some (.label y.tramp)) (cell : BitVec 64) {stop : MachineState → Prop} :
    ClaimRunIn rt S T (job y) cell (Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop :=
  claimRun K2.tramp hp (.inr rfl) hF rt hS y hK htr cell

end

#guard_axioms claimRun1
#guard_axioms claimRun2
#guard_axioms dispatch_sums

end ProverX64V3Clmul.KeccakGkr.StepSums
