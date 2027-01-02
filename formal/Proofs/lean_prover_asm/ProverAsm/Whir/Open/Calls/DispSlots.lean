module

public import ProverAsm.Whir.Open.Calls.Disp
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.CauseDispatch
public import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Runtime.Order
import ProverAsm.Runtime.EndState
import ProverAsm.Heavy

/-!
# An inlined dispatch whose claims fold into their worker's slot (x86-64)

As `Disp.lean`, for a job with the contract `ClaimRunSlots`: a claim reads its thread's number and writes the slot of this worker. No slot has a heap block.

- `SlotsBody`: such a job of the body. Its bytes are in the frame, in held blocks or in read-only data.
- `slots_end`: what the pool's contract leaves of it, as the end of a job at a site.
- `disp_slots`: **the dispatch**. Each slot holds what its worker's claims left, in their order.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A job of the body that folds into slots**, at the site `C`, whose frame is at `Fr`, from the state `s`. `J`: the bytes that the claims use; `ts`: the read-only data among them; `Wr`: those that the claims write. -/
structure SlotsBody [Host] (C : SiteC) (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (cell : BitVec 64) (m0 : MachineData) (F Sd : Nat) (own ts : List (BitVec 64 × Nat)) (job : Job) (J : BitVec 64 → Prop)
    (K : Slots) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat) (Wr : BitVec 64 → Prop) (s : MachineData) : Prop where
  data : job.data = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  tasks : job.tasks = (C.tkVal s (rspOf m0 - BitVec.ofNat 64 F)).toNat
  small : job.tasks < 2 ^ 62
  bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → InRegions own q
  run : EachCause (fun h e ↦ @ClaimRunSlots h rt Sd T tbs True job cell J K R W Q N e s.dmem) (fun _ ↦ False)
  use : SlotUse T job.tasks J K R W Q s.dmem
  none : ∀ c bs d, Q c bs d → bs = []

/-- **The slots after all claims.** -/
def SlotsDone (T n : Nat) (K : Slots) (d : DataMem) : Prop := ∃ cs, Tiles T 0 n cs ∧ ∀ w < T, K.I w (cs.filter (·.worker == w)) d

end

public section

/-- **What the pool's contract leaves of such a job** is a job's end at a site. -/
theorem slots_end [Host] {rt : Runtime} {Sd : Nat} {σ : RtState} {T : Nat} {wp cell : BitVec 64} {sc : Scratches} {l : Nat → BitVec 64 × Nat} {job : Job} {stop : MachineState → Prop} {K : Slots} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {Wr : BitVec 64 → Prop} {m : MachineData} (hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {slot priv : BitVec 64 → Prop} {γ : Ghost} {d : DataMem} (hW : ∀ c q, ClaimOf T job.tasks c → W c q → Wr q)
    (h : SlotReal (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False K W Q γ d) :
    (∃ σ' l', JobEnd rt T wp sc Sd l σ Wr (fun _ d _ _ ↦ SlotsDone T job.tasks K d) m d σ' l') ∧ Woken T wp σ.thr m.dmem d ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d) := by
  subst hwp
  obtain ⟨cs0, gs0, ht0, -, hsl, ⟨⟨cs, gs, l', ht, hQ, hdis, hU, hst, hnew, hhole, hkept, -, hso⟩, hw, hid⟩⟩ := h.out
  obtain ⟨hl1, hl2⟩ := hU id
  refine ⟨⟨γ.rt, l', hst, hhole, hkept, fun q hq hn ↦ ?_, cs0, ht0, fun w hw ↦ (hsl w hw).1⟩, hw, hid⟩
  by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
  · obtain ⟨w, hw, hs⟩ := hs
    exact hl2 w hw q hs
  · refine hso q ?_
    rintro ((hx | hx | hx | hx) | hx | hx | ⟨c, hc, hx⟩)
    · exact hq (.inl hx)
    · exact hq (.inr (.inl (.inl hx)))
    · exact hq (.inr (.inl (.inr hx)))
    · exact hq (.inr (.inr (.inl hx)))
    · exact hq (.inr (.inr (.inr hx)))
    · exact hs hx
    · exact hn (hW c q (ht.claimOf c hc) hx)

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F n k : Nat} {C : SiteC} {st : MachineState} {job : Job} {J : BitVec 64 → Prop}
  {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {Wr : BitVec 64 → Prop}

/-- **The dispatch of a job that folds into slots**, from the test of `POOL` to its end. -/
theorem disp_slots (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok)
    (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off) (hhole : HoleOff rt)
    (B : SlotsBody C rt T sc.tbs cell m0 F Sd own ts job J K R W Q N Wr st.data) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J (fun _ d _ _ ↦ SlotsDone T job.tasks K d) (Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs)) Wr st.data e.data) st := by
  refine disp_to (job := job) (J := J) (R := R) (W := W) H h hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud B.wr (fun mE hE ↦ ?_) hpc
  obtain ⟨g1, g2, g3⟩ := lead_bytes H h Ro L hF48 hS hT hfw hro B.bytes B.wr hE
  refine
    { data := B.data
      vtable := B.vtable
      entry := g1
      tasks := B.tasks
      small := B.small
      byte := g2
      reads := fun c q hc hq ↦ .inl (B.reads c q hc hq)
      writes := B.writes
      wr := g3
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  have hcell := h.ready.1.2.2.2.2.2.1
  have hnw : ∀ w < T, NoWrap (sc.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    by_cases h0 : w = 0
    · subst h0
      rw [show sc.tbs 0 + addrOf workerIdDtpoffLabel = cell from hA.cellEq.symm]
      exact hcell
    · exact (hA.there.start hT).2.1.2 w (by omega) hw
  have hinit : ∀ w < T, K.H w m.dmem = [] ∧ K.I w [] m.dmem := fun w hw ↦ by
    obtain ⟨i1, i2⟩ := B.use.init w hw
    have hv : ∀ q, K.V w q → m.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hm q (B.use.slot w q hw hq)
    refine ⟨(B.use.blocks w _ _ hv).trans i1, B.use.keep w _ _ _ i2 fun q hq ↦ hq.elim (hv q) fun ⟨b, hb, _⟩ ↦ ?_⟩
    rw [i1] at hb
    exact (nomatch hb)
  have huse : SlotUse T job.tasks J K R W Q m.dmem := { B.use with init := hinit }
  obtain ⟨stp, hcs, hrn⟩ := B.run.mono fun _ h ↦ h.elim
  refine (ClaimRunSlots.dispatch_each hd hA (ids := True) (N := N) ⟨stp, hcs, fun short c hc m' ks h1 h2 h3 h4 hh h5 ↦ hrn short c hc m' ks h1 h2 h3 h4 hh fun q hq ↦
    (h5 q hq).trans (hm q (hq.1.elim (B.reads c q hc) fun hx ↦ (B.writes c q hc hx).1))⟩ huse hJ (hhole _ _ hA.rtAt.1) (fun _ ↦ hnw)).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?_
  obtain ⟨h1, h2⟩ := slots_end (there_wp hA.there) (fun c q hc hq ↦ (B.writes c q hc hq).2) hγ
  exact ⟨a, b, w, h1, h2⟩

#guard_axioms disp_slots

end

end

end ProverAsm.Whir.Open
