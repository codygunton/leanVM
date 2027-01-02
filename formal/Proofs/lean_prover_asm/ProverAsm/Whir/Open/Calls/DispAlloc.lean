module

public import ProverAsm.Whir.Open.Calls.Disp
public import ProverAsm.Runtime.X64.LoneAlloc
public import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Runtime.PoolCarry
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A dispatch whose claims allocate, inside a call that keeps `CallKept` (x86-64)

As `Disp.lean`, for a job with the contract `ClaimRunAlloc`: each claim frees what it allocates, and a refused allocation is a stop.

- `AllocBody`: such a job of the body. Its bytes are in the frame, in held blocks or in read-only data.
- `alloc_pool`: **the dispatch** on the pool. `alloc_lone`: **the call** by which the body runs all tasks itself. Both leave `Dispatched`, or the run is at a stop of a claim.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A job of the body whose claims allocate**, at the site `C`, whose frame is at `Fr`, from the state `s`. `J`: the bytes that the claims use besides the GOT slots; `ts`: the read-only data among them;
`Wr`: those that the claims write. `T'` is the number of the threads that run it. -/
structure AllocBody [Host] (C : SiteC) (rt : Runtime) (T' : Nat) (tbs : Nat → BitVec 64) (cell : BitVec 64) (m0 : MachineData) (F Sd : Nat) (own ts : List (BitVec 64 × Nat)) (job : Job) (J : BitVec 64 → Prop)
    (R W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Inv : DataMem → Prop) (N : Claim → Nat) (Wr : BitVec 64 → Prop) (stop : MachineState → Prop) (s : MachineData) : Prop where
  data : job.data = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  pos : 0 < job.tasks
  small : job.tasks < 2 ^ 62
  bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q
  reads : ∀ c q, R c q → J q
  writes : ∀ c q, W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → InRegions own q
  run : ClaimRunAlloc rt Sd T' tbs False job cell Inv (fun q ↦ J q ∨ HeapGot q) eff W R N stop
  conf : Confined eff W R cell
  apart : ∀ c c', ClaimOf T' job.tasks c → ClaimOf T' job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q
  inv : ∀ c d, (∀ q, R c q ∨ W c q → d.get? q = s.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d

end

public section

/-- A claim's stack is off the GOT slots, so its contract need not name them among the job's bytes. -/
theorem run_got [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {W R : Claim → BitVec 64 → Prop} {N : Claim → Nat} {stop : MachineState → Prop} (h : ClaimRunAlloc rt S T tbs False job cell Inv (fun q ↦ J q ∨ HeapGot q) eff W R N stop) :
    ClaimRunAlloc rt S T tbs False job cell Inv J eff W R N stop := fun c hc m ⟨a1, a2, a3, a4, a5, a6, a7⟩ hg _ hh ↦ by
  refine h c hc m ⟨a1, a2, a3, a4, a5, fun q hq hx ↦ hx.elim (a6 q hq) fun ⟨l, hl, _, hx⟩ ↦ ?_, a7⟩ hg False.elim hh
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
  exact hg.2 _ hq l hl i hi (inRange_self (by decide))

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F n k : Nat} {C : SiteC} {st : MachineState} {job : Job} {J : BitVec 64 → Prop}
  {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Inv : DataMem → Prop} {N : Claim → Nat} {Wr : BitVec 64 → Prop} {stop : MachineState → Prop}

/-- **The dispatch of a job whose claims allocate**, from the test of `POOL` to its end, or to a stop of a claim. -/
theorem alloc_pool (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hst : StopsOk stop) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok)
    (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off) (hhole : HoleOff rt)
    (B : AllocBody C rt T sc.tbs cell m0 F Sd own ts job J R W eff Inv N Wr stop st.data) (htk : job.tasks = (C.tkVal st.data (rspOf m0 - BitVec.ofNat 64 F)).toNat) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ stop e ∨ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      Dispatched rt S σ T pool wp tb cell sc blocks ps m0 own F n C job J eff Wr st.data e.data) st := by
  have loc : ∀ {m m' : MachineData} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat}, DrainEnd Sd T job 0 eff (LateFree σ' wp T sc.tbs) rt σ' sc.tbs sc.off lines' m m' σ1 l1 →
      ∀ q, ¬ Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs) m q → ¬ Wr q → m'.dmem.get? q = m.dmem.get? q := fun D q h3 h4 ↦ by
    obtain ⟨cs, -, hs⟩ := D.run
    rw [hs q fun hx ↦ h3 (hx.imp_right (Or.imp_right (Or.imp_right And.left)))]
    exact runClaims_out B.conf.1 (fun c hw ↦ h4 (B.writes c q hw).2) cs _
  refine (disp_ends (job := job) (J := J) (R := R) (W := W) (End := fun m d σ1 l1 ↦ DrainEnd Sd T job 0 eff (LateFree σ' wp T sc.tbs) rt σ' sc.tbs sc.off lines' m { m with dmem := d } σ1 l1) H h hst hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud B.wr
    (fun mE hE ↦ ?_) hpc).mono fun e hx ↦ hx.imp_right fun ⟨a, b, D⟩ ↦ ⟨a, b, D.rsp, D.df, D.kept, D.frame, D.held, D.state, ?_, D.map⟩
  · obtain ⟨g1, g2, g3⟩ := lead_bytes H h Ro L hF48 hS hT hfw hro B.bytes B.wr hE
    exact
      { data := B.data
        vtable := B.vtable
        entry := g1
        tasks := htk
        small := B.small
        byte := g2
        reads := fun c q _ hq ↦ .inl (B.reads c q hq)
        writes := fun c q _ hq ↦ B.writes c q hq
        wr := g3
        run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ (ClaimRunAlloc.dispatch hd hA (run_got B.run) B.conf B.apart hJ
          (fun c d _ hag hmj ↦ B.inv c d (fun q hq ↦ (hag q hq).trans (hm q (hq.elim (B.reads c q) fun hx ↦ (B.writes c q hx).1))) hmj) (hhole _ _ hA.rtAt.1) False.elim).mono
          fun st hx ↦ hx.imp_right fun ⟨a, b, c, ⟨σ1, l1, h⟩, w⟩ ↦ ⟨a, b, c, ⟨σ1, l1, h.step, h.hole, h.saved.2, loc (m' := { m with dmem := st.data.dmem }) h, h⟩, w, h.ids wp hA.there.array.1⟩ }
  · obtain ⟨m', d, σ1, l1, D', d1, d2, d3⟩ := D.run
    obtain ⟨cs, ht, hs⟩ := D'.run
    exact ⟨cs, m'.dmem, ht, d1, fun q hq ↦ (d3 q hq).trans (hs q fun hx ↦ d2 q hq (hx.imp_right (Or.imp_right (Or.imp_right And.left))))⟩

/-- **The job's trampoline called by the body**, from the state `c` at its entry, whose return address is pushed below the frame: all tasks as one claim of worker `0`. -/
theorem alloc_lone {c : MachineState} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
    (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 (F + 8) tb m1 { c.data with regs := m1.regs })
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + 768 + F ≤ S) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (hT : 0 < T) (hlib : LoneLib rt (sc.tbs 0)) (hhole : HoleOff rt)
    (B : AllocBody C rt 1 sc.tbs cell m0 F Sd own ts job J R W eff Inv N Wr stop c.data) (hsp : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hdf : c.data.df = false)
    (rdi : reg c.data .rdi = job.data) (rsi : (reg c.data .rsi).toNat = 0) (rdx : (reg c.data .rdx).toNat = job.tasks) (hpc : c.pc = job.entry) :
    Eventually (step1 Host.exe) (fun e ↦ stop e ∨ e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      Dispatched rt S σ T pool wp tb cell sc blocks ps m0 own F n C job J eff Wr { c.data with regs := m1.regs } e.data) c := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have h3 := H.sub (n := F + 8) (by omega)
  have hS48 : 48 ≤ S := by omega
  have hdr : drainFrame = 128 := rfl
  have D1 := lead_rt H h Ro L (by omega) hS48
  have hready : PoolReady σ' T pool wp cell { sc with lines := lines' } c.data.dmem := D1.2.2.1
  obtain ⟨-, rtL, src⟩ := lead_src H h L
  -- The stack below the frame.
  have hlow : ∀ {q}, LoneStk Sd c.data q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F + 8 := fun {q} hq ↦ by
    unfold LoneStk at hq
    rw [hsp, h3] at hq
    omega
  have hmine : ∀ {q}, LoneStk Sd c.data q → FrLow m0 S q := fun {q} hq ↦ by
    have := hlow hq
    unfold FrLow
    omega
  have mem : ∀ {q}, (m1.dmem.get? q).isSome → (c.data.dmem.get? q).isSome := fun hq ↦ L.kept _ hq
  have offRt : ∀ {q}, ¬ PoolByte σ T pool wp cell sc m0 q → ¬ RtMem σ' T lines' m1.dmem q → GotApart q 1 → OffRt σ' 1 sc.tbs sc.off lines' q := fun a b g ↦
    ⟨fun hx ↦ b (.inl hx), g, fun i hi hx ↦ hx.elim (fun hx ↦ a (.inr (.inr ⟨i, by omega, hx⟩))) fun hx ↦ b (.inr (.inr ⟨i, by omega, hx⟩))⟩
  have hcells : TlsScratch σ' 1 sc.tbs sc.off lines' c.data.dmem := fun i hi ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hready.1.2.2.2.1 i (by omega)
    exact ⟨t1, t2, fun j hj ↦ t3 j (by omega), t4, t5, fun q hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1, fun j hj ↦ (t6 q hq).2.2 j (by omega)⟩, t7⟩
  -- The words that a dispatch reads.
  have rd : ∀ {q}, DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q → ¬ LoneStk Sd c.data q ∧ GotApart q 1 ∧ ¬ RtMem σ' T lines' c.data.dmem q ∧ ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q :=
    fun {q} hq ↦ ⟨fun hx ↦ (lead_off H h Ro (Nat.le_refl S) hS48 (.inl (hmine hx))).1 (hq.imp_right .inl), H.got q hq, fun hx ↦ src hx (hq.imp_right .inl), fun i hi hx ↦ by
      obtain ⟨r, hr, hin⟩ := cell_region (sc := sc) hi hx
      exact (H.shared q hq).2.2 ⟨r, List.mem_append_left _ hr, hin⟩⟩
  have hstat : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → DispatchReads pool wp T cell m0.dmem q := fun q hq ↦
    .inr (hq.elim (fun hq ↦ hq.imp_right (Or.imp_right .inl)) fun hq ↦ .inr (.inr (.inr hq)))
  have hstat' : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → DispatchReads pool wp T cell c.data.dmem q := fun q hq ↦
    .inr (hq.elim (fun hq ↦ hq.imp_right (Or.imp_right .inl)) fun hq ↦ .inr (.inr (.inr hq)))
  have room : LoneRoom rt Sd sc.tbs sc.off cell σ' lines' c.data := by
    refine ⟨D1.1, hcells, fun i hi ↦ hready.2.1 i (by omega), by rw [hsp, h3]; omega, by rw [hsp, h3]; omega, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨a1, a2, a3⟩ := lead_off H h Ro (Nat.le_refl S) hS48 (.inl (hmine hq))
      exact ⟨offRt a1 a2 a3, mem (h.stk_map H (H.stkR.mpr (by have := hlow hq; omega)))⟩
    · obtain ⟨b1, b2, b3, b4⟩ := rd (.inl (hstat q hq))
      exact ⟨b1, ⟨fun hx ↦ b3 (.inl hx), b2, fun i hi hx ↦ hx.elim (b4 i (by omega)) fun hx ↦ b3 (.inr (.inr ⟨i, by omega, hx⟩))⟩, PoolReady.reads_mapped hready (.inl (hstat' q hq))⟩
  -- The job's bytes.
  obtain ⟨mE, -, hE⟩ := shifted H h hS48
  have back : ∀ {q}, PoolBytes σ' T pool wp cell sc.tbs mE.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ (hE.shared_back hq).imp_right .inl
  have hb : ∀ q, J q → JobByte C σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) (Sd + 632) lines' σ' { c.data with regs := m1.regs } q := fun q hq ↦
    lead_byte H h L hF48 (by omega) hfw hro B.bytes hE q hq
  have stkJ : ∀ q, J q → ¬ LoneStk Sd c.data q ∨ (rspOf c.data).toNat + 8 ≤ q.toNat := fun q hq ↦ by
    have := (hb q hq).stack
    rw [h2] at this
    unfold LoneStk
    rw [hsp, h3]
    omega
  have cellPool : ∀ {q}, InRange cell 8 q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ .inl (.inr (.inr (.inr (.inl hq))))
  have hcell : ∀ q, J q → ¬ InRange cell 8 q := fun q hq hx ↦ by
    have hq' := (hb q hq).pool
    exact hq' (.inl (.inr (.inr (.inr (.inl hx)))))
  have wrOff : ∀ {q}, Wr q → ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ scratchRet m0 S q := fun hq ↦ by
    obtain ⟨b, hb, hin⟩ := B.wr _ hq
    exact ⟨h.own_pool H hb hin, h.own_stk H hb hin⟩
  have hB := LoneRoom.bytes (stop := stop) room (J := J) (R := R) (W := W) (job := job)
    (fun q hq ↦ ⟨stkJ q hq, hcell q hq, ⟨(hb q hq).off.1, (hb q hq).off.2.1, fun i hi ↦ (hb q hq).off.2.2 i (by omega)⟩, (hb q hq).mapped⟩) (fun c q _ hq ↦ .inl (B.reads c q hq)) fun c q _ hq ↦ by
      obtain ⟨b1, b2⟩ := B.writes c q hq
      exact ⟨b1, fun hx ↦ (wrOff b2).2 (H.stkR.mpr (by have := hlow hx; omega)), fun hx ↦ (wrOff b2).1 (.inl (hstat q hx))⟩
  have hsub : (rspOf c.data - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (F + 8) - Sd := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsp, h3]; omega), hsp, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstk : ∀ {q}, scratchRet c.data Sd q → LoneStk Sd c.data q := fun {q} hq ↦ by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
    unfold LoneStk
    rw [hsp, h3]
    omega
  have hal := H.align
  have hpre : ClaimPre Sd job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨0, job.tasks, 0⟩ c.data :=
    ⟨rdi, rsi, rdx, ⟨by rw [hsp, h3]; omega, by rw [hsp, h3]; omega, fun i hi ↦ (room.stk _ (hstk (inRange_lt' hi))).2⟩, by rw [hsp, h3]; omega, fun _ _ h ↦ h, hready.1.2.2.1, trivial, trivial, hdf⟩
  have W0 : ∀ {q}, W ⟨0, job.tasks, 0⟩ q → J q ∧ Wr q := fun hq ↦ B.writes _ _ hq
  have hrun := ClaimRunAlloc.lone (T := T) (run_got B.run) hlib room hB B.conf B.apart (fun c d _ h1 h2 ↦ B.inv c d h1 h2) (hhole _ _ D1.1.1) B.pos hpre hT hready.1.2.2.2.1 fun w hw h0 q hq ↦
    ⟨fun hx ↦ (wrOff (W0 hx).2).1 (.inr (.inr ⟨w, hw, hq⟩)), fun hx ↦ (lead_off H h Ro (Nat.le_refl S) hS48 (.inl (hmine (hstk hx)))).1 (.inr (.inr ⟨w, hw, hq⟩))⟩
  rw [← hpc] at hrun
  refine hrun.mono fun e hx ↦ hx.imp_right fun E ↦ ?_
  obtain ⟨bs, σ2, l2, ⟨-, hval⟩, hstep, -, -, hkept⟩ := E.run
  have same : ∀ q, ¬ W ⟨0, job.tasks, 0⟩ q → ¬ scratchRet c.data Sd q → ¬ InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes q → ¬ RtMem σ' T lines' c.data.dmem q → e.data.dmem.get? q = c.data.dmem.get? q := fun q a1 a2 a3 a4 ↦ by
    have one : ∀ {i}, i < 1 → i < T := fun h ↦ by omega
    exact E.same q fun hx ↦ hx.elim a1 fun hx ↦ hx.elim a2 fun hx ↦ hx.elim a3 fun hx ↦ a4 (hx.imp_right (Or.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, one hi, hx⟩))
  have sameP : ∀ q, DispatchReads pool wp T cell m1.dmem q ∨ WorkerMem σ' wp T sc.tbs m1.dmem q → e.data.dmem.get? q = c.data.dmem.get? q := fun q hq ↦ by
    have hq := h.shared_back hq
    obtain ⟨b1, b2, b3, b4⟩ := rd hq
    exact same q (fun hx ↦ (wrOff (W0 hx).2).1 (hq.imp_right .inl)) (fun hx ↦ b1 (hstk hx)) (b4 0 hT) b3
  have arr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → e.data.dmem.get? q = c.data.dmem.get? q := fun hT q hq ↦ sameP q (.inl (.inl ⟨hT, .inr (.inl hq)⟩))
  have hrsp : rspOf e.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [E.rsp, hsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have D2 : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 { c.data with regs := m1.regs } e.data := by
    refine site_rt H h Ro L (by omega) hS48 hstep (fun hT ↦ ?_)
      (fun q hq ↦ sameP q (.inl (.inr (hq.elim (fun hq ↦ hq.imp_right (Or.imp_right .inl)) fun hq ↦ .inr (.inr (.inr hq))))))
      (fun hT ↦ Woken.of_kept (arr hT)) (fun hi i h0 hi' ho ↦ ?_) fun hT q hq ↦ arr hT q (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega)))
    · have W := (hready.1.2.1 hT).words.keep fun q hq ↦ sameP q (.inl (.inl ⟨hT, .inl hq⟩))
      exact ⟨W.1, W.2.1, W.2.2.1, W.2.2.2.2.2, W.2.2.2.1, W.2.2.2.2.1⟩
    · refine (hi i h0 hi' (ho.of_agree fun j hj ↦ (arr (by omega) _ (entry_inRange hi' (by unfold workerOnce workerBytes; omega))).symm)).of_agree fun j hj ↦ sameP _ (.inr (.inl ⟨i, hi', .inr (inRange_lt' hj)⟩))
  have hlowm : (rspOf m1 - BitVec.ofNat 64 (Sd + 632 + drainFrame + 8)).toNat = (rspOf m0).toNat - F - (Sd + 632 + drainFrame + 8) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h.rsp, h2]; omega), h.rsp, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨E.pc, E.regs, ?_⟩
  have D := left_of (n := n) (Sd := Sd + 632) (J := J) (Hl := fun _ _ ↦ False) (End := fun m d _ _ ↦ m.dmem = c.data.dmem ∧ d = e.data.dmem) H h hAr Ro L (by omega) (by omega) hF48 (by omega) hfw B.wr D2 hrsp E.df hkept (fun q a1 a2 _ ↦ ?_)
    ⟨c.data, e.data.dmem, σ2, l2, ⟨rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun _ _ ↦ rfl⟩
  · refine ⟨D.rsp, D.df, D.kept, D.frame, D.held, D.state, ⟨[⟨0, job.tasks, 0⟩], c.data.dmem, ⟨rfl, B.pos, Nat.le_refl _, hT, Nat.le_refl _⟩, fun _ _ ↦ rfl, fun q hq ↦ ?_⟩, D.map⟩
    show _ = (eff ⟨0, job.tasks, 0⟩ c.data.dmem).get? q
    by_cases hw : W ⟨0, job.tasks, 0⟩ q
    · exact hval q hw
    · have b := hb q hq
      refine (same q hw (fun hx ↦ ?_) (fun hx ↦ b.off.2.2 0 hT (.inl hx)) fun hx ↦ ?_).trans (B.conf.1 _ _ _ hw).symm
      · have := hstk hx
        have := stkJ q hq
        unfold scratchRet at hx
        rw [inRange_iff (by rw [hsub]; omega), hsub] at hx
        have := b.stack
        rw [h2] at this
        omega
      · rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact b.off.1 hx
        · exact not_none_of_some b.mapped hx
        · exact b.off.2.2 i hi (.inr hx)
  · refine same q (fun hx ↦ a2 (W0 hx).2) (fun hx ↦ a1 (.inl ?_)) (fun hx ↦ ?_) fun hx ↦ ?_
    · have := hstk hx
      unfold LoneStk at this
      unfold scratchRet at hx
      rw [inRange_iff (by rw [hsub]; omega), hsub] at hx
      unfold scratch
      rw [inRange_iff (by rw [hlowm]; omega), hlowm]
      omega
    · exact a1 (.inr (.inr (.inr (.inr (.inl ⟨0, hT, .inl hx⟩)))))
    · rcases rtL hx with hx | hx | ⟨i, hi, hx⟩
      · exact a1 (.inr (.inl hx))
      · exact a1 (.inr (.inr (.inl hx)))
      · exact a1 (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))

end

#guard_axioms alloc_pool
#guard_axioms alloc_lone

end

end ProverAsm.Whir.Open
