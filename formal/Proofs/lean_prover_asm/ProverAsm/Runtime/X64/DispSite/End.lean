module

public import ProverAsm.Runtime.X64.DispSite.Site
public import ProverAsm.Runtime.ThereOf

/-!
# A pool's dispatch inlined in a function: the whole site (x86-64)

`rel_core`: from the end of the wait (`WaitEnd`) the locks' release (`rel_run`) reaches the site's end (`SiteTo`),
stated against the state before
the publication. `site_to`: the whole site, from the test of `POOL` to its end, or to a stop of the job's claims, for
any job. `JobAt`, `SiteEnd`,
`site_run`: a job of effects, whose claims keep no block.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Runtime

@[expose] public section

/-- The value of a register at the site's end, from the state `s` before the publication, the frame at `F`. -/
def RV.val (slots : List Nat) (s : MachineData) (F : BitVec 64) (r : Reg64) : RV → BitVec 64
  | .kept => reg s r
  | .sav _ | .win _ | .wsav _ _ | .via _ => reg s r
  | .wait j => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 (slots.getD j 0)) 8)
  | .rel o => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 o) 8)

/-- **The site's end**, from the state `s` before the publication, for a job that ends as `End` says. -/
structure SiteTo [Host] (C : SiteC) (k : Nat) (rt : Runtime) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (F : BitVec 64) (Sd : Nat)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (J : BitVec 64 → Prop) (End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop)
    (Wr : BitVec 64 → Prop) (s : MachineData) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat)
        (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = F
  df : st.data.df = false
  regs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.val C.slots s F p.1
  step : RtStep rt T sc.tbs sc.off σ l σ1 l1 s st.data
  hole : HoleKept s st.data
  kept : KeptOff (RtMem σ T l s.dmem) s.dmem st.data.dmem
  idle : PoolIdle pool wp T st.data.dmem
  statics : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q
      = s.dmem.get? q
  woken : Woken T wp σ.thr s.dmem st.data.dmem
  /-- The workers' numbers are kept. -/
  ids : WorkerIdsSet T wp sc.tbs s.dmem → WorkerIdsSet T wp sc.tbs st.data.dmem
  arr0 : ∀ q, InRange wp workerBytes q → st.data.dmem.get? q = s.dmem.get? q
  off : ∀ q, ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → ¬ (F.toNat -
      (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat) →
    ¬ RtMem σ T l s.dmem q → ¬ Wr q → ¬ FrW C F q → st.data.dmem.get? q = s.dmem.get? q
  ends : ∃ m d, End m d σ1 l1 ∧ (∀ q, J q → m.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, J q → ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q) ∧ (∀ q, J q → st.data.dmem.get? q = d.get? q) ∧
    Kept d st.data.dmem ∧ SameOutside d st.data.dmem (InRange pool poolBytes)

/-- **A job of effects at a site**: its claims keep no block. From the state `s` before the publication, for `Sd` bytes
of stack a claim. -/
structure JobAt [Host] (C : SiteC) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (mE : MachineData)
    (F : BitVec 64) (Sd : Nat) (l : Nat → BitVec 64 × Nat) (σ : RtState) (job : Job) (J : BitVec 64 → Prop)
    (R W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 → Prop)
        (stop : MachineState → Prop)
    (s : MachineData) : Prop where
  data : job.data = F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  /-- The vtable's entry is the job's. -/
  entry : VtableSlotAt mE.dmem (addrOf C.vt) vtableCall job.entry
  tasks : job.tasks = (C.tkVal s F).toNat
  small : job.tasks < 2 ^ 62
  byte : ∀ q, J q → JobByte C σ0 T pool wp cell sc mE F Sd l σ s q
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q ∨ CallGot q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → ¬ scratchRet mE S q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q ∧ ¬ ReadOnly cell C.vt q
  run : ∀ {o : MachineState} {m : MachineData} {slot : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop},
    DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o m slot (PrivW C F) out J₀ I stop → (∀ q,
        J q → m.dmem.get? q = s.dmem.get? q) →
    (∀ q, (m.dmem.get? q).isSome = (s.dmem.get? q).isSome) →
    (∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot (PrivW C F) stop stk mem) J R W) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' l', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := st.data.dmem }
          σ' l') ∧
      Woken T wp σ.thr m.dmem st.data.dmem) o
  loc : ∀ {m m' : MachineData} {σ' : RtState} {l' : Nat → BitVec 64 × Nat},
    DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ' l' → (∀ q,
        J q → m.dmem.get? q = s.dmem.get? q) →
    ∀ q, ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q → ¬ Wr q → m'.dmem.get? q = m.dmem.get? q

/-- **The site's end for a job of effects**, from the state `s` before the publication. -/
structure SiteEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (F : BitVec 64) (Sd : Nat)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem)
        (Wr : BitVec 64 → Prop)
    (s : MachineData) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = F
  df : st.data.df = false
  regs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.val C.slots s F p.1
  step : RtStep rt T sc.tbs sc.off σ l σ1 l1 s st.data
  new : NewLiveIn σ σ1 T l l1 []
  hole : HoleKept s st.data
  kept : KeptOff (RtMem σ T l s.dmem) s.dmem st.data.dmem
  idle : PoolIdle pool wp T st.data.dmem
  statics : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q
      = s.dmem.get? q
  woken : Woken T wp σ.thr s.dmem st.data.dmem
  /-- The workers' numbers are kept. -/
  ids : WorkerIdsSet T wp sc.tbs s.dmem → WorkerIdsSet T wp sc.tbs st.data.dmem
  arr0 : ∀ q, InRange wp workerBytes q → st.data.dmem.get? q = s.dmem.get? q
  off : ∀ q, ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → ¬ (F.toNat -
      (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat) →
    ¬ RtMem σ T l s.dmem q → ¬ Wr q → ¬ FrW C F q → st.data.dmem.get? q = s.dmem.get? q
  ends : ∃ m m', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ1 l1 ∧ (∀ q,
      J q → m.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, J q → ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q) ∧ ∀ q, J q → st.data.dmem.get? q = m'.dmem.get? q

end

public section

variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {s : MachineData} {o st : MachineState}

/-- The publication maps no byte and unmaps none. -/
theorem AtOpen.map (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o) (hC : C.Ok)
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (q : BitVec 64) : (o.data.dmem.get? q).isSome = (s.dmem.get? q).isSome := by
  by_cases h1 : InRange pool poolBytes q
  · rw [(P.pool_byte O.since (P.pool_in h1)).2.2, (P.pool_byte P.since (P.pool_in h1)).2.2]
  · by_cases h2 : FrW C F q
    · have h3 := (P.frame (frW_frame hC h2)).1
      rw [(P.stk_byte O.since h3).1, (P.stk_byte P.since h3).1]
    · rw [O.keep q h1 h2]

theorem AtOpen.unm (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o) (hC : C.Ok)
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    {q : BitVec 64} (h : (o.data.dmem.get? q).isNone) : (s.dmem.get? q).isNone := by
  rwa [← Option.not_isSome, O.map hC P, Option.not_isSome] at h

/-- **From the wait's end to the site's end.** -/
theorem rel_core (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} {stop : MachineState → Prop} (hJ : JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W
        End Wr stop s) {m : MachineData}
    (hq : WaitEnd C k rt T pool wp sc F l σ Sd J End Wr s o.data.dmem m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ1 l1, SiteTo C k rt T pool wp cell sc F Sd l σ J End Wr s σ1 l1 st')
        st := by
  obtain ⟨σ1, l1, hend⟩ := hq.ends
  obtain ⟨j, hwait⟩ := hq.waited
  have hT := P.two
  obtain ⟨_, E⟩ := P.entry
  have hF := P.top
  have hSd := P.low
  have L := O.since
  have hd128 : drainFrame = 128 := rfl
  have hlv := P.live
  have PF := since_facts hT E L hlv
  have PP := E.ready.1.2.1 hT
  have hlo := E.ready.2.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hstk := fun q hq ↦ P.stk_byte (q := q) L hq
  have hpb := fun q hq ↦ P.pool_byte (q := q) L hq
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnb2, hthr2⟩ := id hend.step
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := P.pool_in
  have hal : ∀ {q}, InRange wp (workerBytes * T) q → PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := P.arr_in
  have hap : ∀ q, InRange pool poolBytes q → ¬ InRange wp (workerBytes * T) q := fun q h1 h2 ↦
    not_both_of_apart PP.workers (show NoWrap pool poolBytes from hpnw) hanw h1 h2
  have pin : ∀ {c w : Nat} {q : BitVec 64}, c + w ≤ poolBytes → InRange
      (pool + BitVec.ofNat 64 c) w q → InRange pool poolBytes q :=
    fun h1 hq ↦ BarFix.sub hq h1 (by decide)
  -- No claim writes the pool or the stack.
  have wrP : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q → ¬ Wr q := fun hb hw ↦ (hJ.wr _ hw).2.1 hb
  have wrF : ∀ {q}, scratchRet mE S q → ¬ Wr q := fun hf hw ↦ (hJ.wr _ hw).1 hf
  -- What the view changes; what `drain` leaves.
  have hrm : ∀ q, RtMem σ T l m.dmem q ↔ RtMem σ T l o.data.dmem q := fun q ↦ by
    unfold RtMem
    rw [← Option.not_isSome, ← Option.not_isSome, hq.map]
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hrow : ∀ {q}, InRange (F - 8#64) 8 q → F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat := fun {q} hq ↦ by
    rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
    omega
  have hprv : ∀ {q}, PrivW C F q → scratchRet mE S q := fun hq ↦ (P.frame (frW_frame hC (hq.frW hC))).1
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ (F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat) → ¬ PrivW C F q →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 ↦ hq.view q fun hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact h2 (hrow hq)
    · exact h1 (Nat.lt_of_lt_of_le hq (by decide))
    · exact h1 (pin (by decide) hq)
    · exact h3 hq
  have hsm : ∀ q, scratch m (Sd + drainFrame) q → F.toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat <
      F.toNat := fun q hs ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = F.toNat - 8 - (Sd + 128) := by
      rw [hq.rspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hs
    omega
  have nrt : ∀ q, (o.data.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off l q → ¬ RtMem σ T l o.data.dmem q := by
    rintro q h1 h2 (h3 | h3 | ⟨i, hi, h3⟩)
    · exact h2.1 h3
    · rw [← Option.not_isSome, h1] at h3; cases h3
    · exact h2.2.2 i hi (.inr h3)
  have lateB : ∀ q, LateFree σ wp T sc.tbs q → PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q ∧ ¬ InRange pool poolBytes
      q ∧
      (InRange wp (workerBytes * T) q ∨ LateMem σ0 T sc.tbs q) := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · have hq := lateMem_same L.threads hq
      exact ⟨(PF.late q hq).1, (hlo q hq).1, .inr hq⟩
    · have ha : InRange wp (workerBytes * T) q := by
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at h1
        bv_omega
      exact ⟨hal ha, fun hin ↦ hap q hin ha, .inl ha⟩
  have hD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange pool poolBytes q ∨ ¬ (InRange
      (pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts pool q) →
      ¬ LateFree σ wp T sc.tbs q → ¬ RtMem σ T l o.data.dmem q → ¬ Wr q → st.data.dmem.get? q = m.dmem.get? q := fun q
          h1 h2 h3 h4 h5 ↦
    hend.loc q (by
      rintro (hx | hx | hx | hx)
      · exact h1 hx
      · rw [hq.rdim] at hx
        refine h2.elim (fun h2 ↦ h2 ?_) fun h2 ↦ h2 hx
        rcases hx with hx | hx | hx
        · exact pin (by decide) hx
        · exact pin (by decide) hx
        · exact pin (by decide) hx
      · exact h3 hx
      · exact h4 ((hrm q).1 hx)) h5
  have hsM : ∀ q, (o.data.dmem.get? q).isSome → ¬ RtMem σ T l o.data.dmem q →
      (st.data.dmem.get? q).isSome := fun q h1 h2 ↦
    hend.kept q (fun h3 ↦ h2 ((hrm q).1 h3)) (by rw [hq.map]; exact h1)
  -- The pool's words but its counts, and the frame.
  have hP2 : ∀ i < 640, 392 ≤ i → st.data.dmem.get? (pool + BitVec.ofNat 64 i) = o.data.dmem.get?
      (pool + BitVec.ofNat 64 i) := fun i hi h392 ↦ by
    have e : (pool + BitVec.ofNat 64 i).toNat = pool.toNat + i := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_ofLt hi
    obtain ⟨b2, b4, b5⟩ := hpb _ (hpl hin)
    have hnw : ∀ {c : Nat}, c + 8 ≤ 392 → ¬ InRange (pool + BitVec.ofNat 64 c) 8
        (pool + BitVec.ofNat 64 i) := fun hc hq ↦ by
      rw [in_iff (by omega) (by decide), e] at hq
      omega
    rw [hD _ (fun hs ↦ b2 ((by have := hsm _ hs; exact P.stk _ (by omega) (by omega)))) (.inr (by
        rintro (hq | hq | hq)
        · exact hnw (c := 128) (by decide) hq
        · exact hnw (c := 256) (by decide) hq
        · exact hnw (c := 384) (by decide) hq)) (fun hl ↦ (lateB _ hl).2.1 hin) (nrt _ b5 b4) (wrP (hpl hin))]
    refine hq.view _ fun hq ↦ ?_
    rcases hq with hq | hq | hq | hq
    · exact b2 (P.stk _ (by have := hrow hq; omega) (by have := hrow hq; omega))
    · rw [Sym.inRange_iff (by omega), e] at hq; omega
    · exact hnw (c := 256) (by decide) hq
    · exact b2 (hprv hq)
  have hP2w : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 640 → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hP2 _ (by omega) (by omega)
  -- A byte that no claim writes, off the pool, the threads and the stack.
  have hfix : ∀ q, ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → ¬ (F.toNat -
      (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat) →
      ¬ RtMem σ T l o.data.dmem q → ¬ Wr q → ¬ PrivW C F q → st.data.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 h4 h5 h6 ↦
    (hD q (fun hx ↦ h3 (hsm q hx)) (.inl h1) h2 h4 h5).trans (hkeep q h1 (fun hx ↦ h3 (by omega)) h6)
  have hfrs : ∀ {q}, InRange F C.N q → scratchRet mE S q := fun hq ↦ (P.frame hq).1
  have hfm : ∀ q, InRange (F) C.N q → st.data.dmem.get? q = m.dmem.get? q ∧
      (st.data.dmem.get? q).isSome := fun q hq ↦ by
    have hs := hfrs hq
    have hn := hstk q hs
    have hx := (P.frame hq).2
    exact ⟨hD q (fun hx ↦ by have := hsm q hx; omega) (.inl fun hx ↦ (hpb q (hpl hx)).1 hs) (fun hx ↦ (hpb q (lateB q hx).1).1 hs)
        (nrt q hn.1 hn.2) (wrF hs), hsM q hn.1 (nrt q hn.1 hn.2)⟩
  have hfr : ∀ q, InRange (F) C.N q → ¬ PrivW C F q → st.data.dmem.get? q = o.data.dmem.get? q := fun q hq hp ↦ by
    have hx := (P.frame hq).2
    exact (hfm q hq).1.trans (hkeep q (fun hx ↦ (hpb q (hpl hx)).1 (hfrs hq)) (by omega) hp)
  -- The statics that a dispatch reads.
  have hst2 : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q
      = mE.dmem.get? q ∧
      ¬ InRange pool poolBytes q := fun q hq ↦ by
    have hro : ReadOnly cell C.vt q := hq.imp_right fun hq ↦ .inr (.inr hq)
    have hb : PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := static_byte hq
    obtain ⟨b2, b4, b5⟩ := hpb q hb
    have np : ¬ InRange pool poolBytes q := fun hin ↦ P.ro_pool hro ⟨hT, .inl hin⟩
    refine ⟨(hfix q np ?_ (fun hx ↦ b2 (P.stk q (by omega) (by omega))) (nrt q b5 b4) (wrP hb) fun hx ↦ b2 (hprv hx)).trans (O.fixed q hro),
        np⟩
    intro hl
    rcases (lateB q hl).2.2 with hl | hl
    · exact P.ro_pool hro ⟨hT, .inr (.inl hl)⟩
    · have := (hlo q hl).2.2
      exact hq.elim this.1 this.2
  -- The release.
  have hpM : Mapped st.data.dmem pool 640 := fun i hi ↦ by
    obtain ⟨-, b4, b5⟩ := hpb _ (hpl (show InRange pool poolBytes (pool + BitVec.ofNat 64 i) from inRange_ofLt hi))
    exact hsM _ b5 (nrt _ b5 b4)
  have hnp0 : WordAt mE.dmem (addrOf globalPanicCountLabel) 8 0 := E.ready.1.2.2.2.2.2.2.2.2
  have hgw : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 := hnp0.of_agree fun i hi ↦ (hst2 _ (.inr
      (inRange_ofLt hi))).1
  have fw : ∀ {c n i : Nat}, c + n ≤ C.N → i < n → InRange (F) C.N
      (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := fun h1 h2 ↦ by
    rw [add_ofNat_add]
    exact inRange_ofLt (by omega)
  -- A word of the frame that the window does not write.
  have npr : ∀ {c : Nat}, c + 8 ≤ C.N → (∀ x ∈ C.wrs, x.1 + 8 ≤ c ∨ c + 8 ≤ x.1) → ∀ i < 8, ¬ PrivW C F (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) :=
    fun {c} h1 h2 i hi ⟨o', ho, hq⟩ ↦ by
      rw [hC.cert.1] at ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      have h3 := h2 x hx
      have h4 := (hC.frW _ (hC.cert.2.2.2.1 x hx)).1
      have h4 : x.1 + 8 ≤ C.N := h4
      rw [add_ofNat_add, in_iff (by omega) (by decide), toNat_add_ofNat _ _ (by omega)] at hq
      omega
  refine (rel_run hC hp hq.pc hq.rsp hq.pR hq.lk hq.df (fun i hi ↦ (hfm _ (inRange_ofLt hi)).2) hF hpM hpnw
    P.gpc
    (apart_of (by have := hC.pos; omega) (by decide) fun q h1 h2 ↦ (hpb q (hpl h2)).1 (hfrs h1))
    (apart_of (by have := hC.pos; omega) (by decide) fun q h1 h2 ↦ (hpb q (static_byte (.inr h2))).1 (hfrs h1))
    (apart_of (by decide) (by decide) fun q h1 h2 ↦ (hst2 q (.inr h2)).2 h1)
    (fun c hc ↦ (O.pub.guard c hc).of_agree fun i hi ↦ hfr _ (fw (hC.lslot c hc) hi)
      (npr (hC.lslot c hc) (hC.cert.2.2.2.2.2.2 c (List.mem_append_left _ (List.mem_append_left _ hc))) i hi))
    (fun c hc ↦ (List.mem_append.1 hc).elim (fun hc ↦ (O.pub.pslot c hc).2.of_agree fun i hi ↦ hfr _ (fw (O.pub.pslot c hc).1 hi)
      (npr (O.pub.pslot c hc).1 (hC.cert.2.2.2.2.2.2 c (List.mem_append_right _ (hC.rd.1.2 c hc))) i hi)) fun hc ↦ by
      obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hc
      split at e
      swap
      · cases e
      rename_i e1
      obtain rfl := Option.some.inj e
      have h1 : x.1 + 8 ≤ C.N := (hC.frW _ (hC.cert.2.2.2.1 x hx)).1
      have hw := hq.wins x hx
      rw [show C.winV pool s x.2 = pool from ite_eq_left e1] at hw
      exact hw.of_agree fun i hi ↦ (hfm _ (fw h1 hi)).1)
    ⟨hP2w (by decide) (by decide) O.pub.lock, hP2w (by decide) (by decide) O.mutex,
        hP2w (by decide) (by decide) O.payload, hgw⟩).mono fun st6 Z ↦ ?_
  -- At the end.
  have hR : ∀ q, ¬ InRange pool poolBytes q → st6.data.dmem.get? q = st.data.dmem.get? q := Z.off
  have hw6 : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 536 ∨ 540 ≤ c ∧ c + w ≤ 544 ∨ 548 ≤ c ∧ c + w ≤ 552 ∨ 560 ≤ c ∧ c + w ≤
      640 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v → WordAt st6.data.dmem
          (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (Z.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hmut : WordAt st6.data.dmem (pool + BitVec.ofNat 64 548) 1 0 := hw6 (by decide) (by decide)
      (wordAt_zero_iff.mpr fun i hi ↦ by
    have := wordAt_zero_iff.mp O.mutex (4 + i) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rwa [show 548 + i = 544 + (4 + i) by omega])
  have j5 : ∀ {c : Nat}, WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) 4 0 → WordAt st6.data.dmem
      (pool + BitVec.ofNat 64 (c + 4)) 1 0 →
      WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) 5 0 := fun h1 h2 ↦
    WordAt.zero_append h1 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h2)
  have hclosed : WordAt st6.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8
      (entryClosed + j) := hwait.1.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Z.words _ (by unfold poolEntry; omega) (by unfold poolEntry; omega)
  have hidle : PoolIdle pool wp T st6.data.dmem :=
    ⟨j5 Z.lock (hw6 (by decide) (by decide) O.poison), j5 Z.mutex hmut, Z.payload, ⟨_, Nat.le_add_right _ _, hclosed⟩,
      hw6 (by decide) (by decide) O.workers, hw6 (by decide) (by decide) O.len⟩
  -- The workers' array.
  have harr0 : ∀ q, InRange wp workerBytes q → st6.data.dmem.get? q = o.data.dmem.get? q := fun q hq ↦ by
    have ha : InRange wp (workerBytes * T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at this
      omega
    have np : ¬ InRange pool poolBytes q := fun hin ↦ hap q hin ha
    obtain ⟨b2, b4, b5⟩ := hpb q (hal ha)
    rw [hR q np]
    refine hfix q np ?_ (fun hx ↦ b2 (P.stk q (by omega) (by omega))) (nrt q b5 b4) (wrP (hal ha)) fun hx ↦ b2 (hprv hx)
    rintro (hl | ⟨i, h0, hi, hl⟩)
    · exact (hlo q (lateMem_same L.threads hl)).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl
      unfold workerBytes at h1
      bv_omega
  have hwkn : Woken T wp σ.thr o.data.dmem st6.data.dmem :=
    ((Woken.of_kept fun q hq ↦ hkeep q (fun hin ↦ hap q hin hq) (fun hx ↦ (hpb q (hal hq)).1 (P.stk q (by omega)
        (by omega))) fun hx ↦ (hpb q (hal hq)).1 (hprv hx)).trans hq.woken).trans
      (Woken.of_kept fun q hq ↦ hR q fun hin ↦ hap q hin hq)
  -- The workers' numbers: the array and the `WORKER_ID` words (late memory) are bytes of the pool's, off the pool and the stack.
  have hidB : ∀ q, IdMem T sc.tbs q → PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q ∧ ¬ InRange pool poolBytes q :=
    fun q hx ↦ (lateB q (Or.inl (Or.inr hx))).imp_right And.left
  have hids : WorkerIdsSet T wp sc.tbs s.dmem → WorkerIdsSet T wp sc.tbs st6.data.dmem := fun h ↦
    have ho : WorkerIdsSet T wp sc.tbs o.data.dmem := h.of_same (fun _ q hx ↦
        O.keep q (fun hin ↦ hap q hin hx) fun hy ↦ (hpb q (hal hx)).1 (hfrs (frW_frame hC hy))) fun q hx ↦
      O.keep q (hidB q hx).2 fun hy ↦ (hpb q (hidB q hx).1).1 (hfrs (frW_frame hC hy))
    have hm : WorkerIdsSet T wp sc.tbs m.dmem := ho.of_same
      (fun _ q hx ↦ hkeep q (fun hin ↦ hap q hin hx) (fun hy ↦ (hpb q (hal hx)).1 (P.stk q (by omega) (by omega)))
        fun hy ↦ (hpb q (hal hx)).1 (hprv hy))
      fun q hx ↦ hkeep q (hidB q hx).2 (fun hy ↦ (hpb q (hidB q hx).1).1 (P.stk q (by omega) (by omega)))
        fun hy ↦ (hpb q (hidB q hx).1).1 (hprv hy)
    (hq.ids hm).of_same (fun _ q hx ↦ hR q fun hin ↦ hap q hin hx) fun q hx ↦ hR q (hidB q hx).2
  have hwords : ∀ i < 8, st6.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      o.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hw : poolWorkers = 576 := rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (Z.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hkZ : KeptOff (RtMem σ T l o.data.dmem) o.data.dmem st6.data.dmem := fun q h1 h2 ↦ Z.kept q (hsM q h2 h1)
  have hpo : ∀ q, InRange pool poolBytes q → OffRt σ T sc.tbs sc.off l q ∧ (o.data.dmem.get? q).isSome := fun q hin ↦
      (hpb q (hpl hin)).2
  have hrt6 : RtAt rt σ1 st6.data.dmem := RtAt.of_same hrt2 Z.kept (W := InRange pool poolBytes) (fun q hq ↦ hR q hq)
    (fun q hq ho ↦ nrt q (hpo q hq).2 (hpo q hq).1 ((hrm q).1 (hown2 q ho)))
    fun x hx i hi hq ↦ (hpo _ hq).1.2.1 x hx i hi (BarFix.self _)
  have htls6 : TlsScratch σ1 T sc.tbs sc.off l1 st6.data.dmem :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside htls2 Z.kept (R := InRange pool poolBytes)
        (fun q hq ↦ hR q hq)
      fun i hi q hq hin ↦ (hpo q hin).1.2.2 i hi (.inl hq)
  have hos : ∀ q, RtMem σ T l o.data.dmem q → RtMem σ T l s.dmem q := fun q hx ↦ hx.imp_right (.imp_left (O.unm hC P))
  -- What the site changes of the state before the publication.
  have hall : ∀ q, ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → ¬ (F.toNat -
      (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat) →
      ¬ RtMem σ T l s.dmem q → ¬ Wr q → ¬ FrW C F q → st6.data.dmem.get? q = s.dmem.get? q := fun q h1 h2 h3 h4 h5 h6 ↦
    ((hR q h1).trans (hfix q h1 h2 h3 (fun hx ↦ h4 (hos q hx)) h5 fun hx ↦ h6 (hx.frW hC))).trans (O.keep q h1 h6)
  have hks : KeptOff (RtMem σ T l s.dmem) s.dmem st6.data.dmem := fun q h1 h2 ↦ hkZ q (fun hx ↦ h1 (hos q hx))
      (O.pub.kept q h2)
  have up : ∀ q, RtMem σ T l m.dmem q → RtMem σ T l s.dmem q := fun q hx ↦ hos q ((hrm q).1 hx)
  have wfr : ∀ {c : Nat}, c + 8 ≤ C.N → (∀ x ∈ C.frW, x.1 + x.2 ≤ c ∨ c + 8 ≤ x.1) → ∀ i < 8,
      o.data.dmem.get? (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) = s.dmem.get?
          (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := fun {c} h1 h2 i hi ↦ by
    have hin := fw (i := i) h1 hi
    refine O.keep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin)) fun ⟨x, hx, hy⟩ ↦ ?_
    have h3 := h2 x hx
    have h4 := (hC.frW x hx).1
    have h5 : 0 < x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hy
      exact absurd hy (Nat.not_lt_zero _)
    have e : (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = F.toNat + (c + i) := by
      rw [add_ofNat_add]; exact toNat_add_ofNat _ _ (by omega)
    have e' : (F + BitVec.ofNat 64 x.1).toNat = F.toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [Sym.inRange_iff (by rw [e']; omega), e, e'] at hy
    omega
  have hoa : ∀ q, InRange wp (workerBytes * T) q → o.data.dmem.get? q = s.dmem.get? q := fun q hx ↦
    O.keep q (fun hin ↦ hap q hin hx) fun hy ↦ (hpb q (hal hx)).1 (hfrs (frW_frame hC hy))
  refine ⟨σ1, l1, {
    pc := Z.pc
    rsp := Z.rsp
    df := Z.df
    regs := fun p hp' ↦ ?_
    step := ⟨hrt6, htls6, fun i hi q hq ↦ up q (hnl2 i hi q hq), hlv2,
        fun q hy ↦ (hown2 q hy).imp_right (.imp_left fun hx ↦ O.unm hC P ?_),
      fun b hb hn q hq ↦ up q (hnb2 b hb hn q hq), hthr2⟩
    hole := fun q hh hu ↦ ?_
    kept := hks
    idle := hidle
    statics := fun q hx ↦ ?_
    woken := (Woken.of_kept fun q hx ↦ ?_).trans hwkn
    ids := hids
    arr0 := fun q hx ↦ (harr0 q hx).trans (hoa q (by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hx ⊢
      unfold workerBytes at this
      omega))
    off := hall
    ends := ⟨m, _, hend.val, hq.jview, fun q hj ↦ ?_, fun q hj ↦ hR q fun hx ↦ (hJ.byte q hj).pool (hpl hx), Z.kept,
        hR⟩ }⟩
  · have hz := Z.regs p hp'
    obtain ⟨r, v⟩ := p
    cases v with
    | kept => exact hz.trans (hq.kept r hp')
    | sav c =>
      obtain ⟨h1, hw⟩ := O.pub.savs _ hp' c List.mem_cons_self
      refine hz.trans ?_
      show BitVec.ofNat 64 (wordOf st.data.dmem (F + BitVec.ofNat 64 c) 8) = reg s r
      rw [(hw.of_agree fun i hi ↦ hfr _ (fw h1 hi) (npr h1 (hC.cert.2.2.2.2.2.2 c (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, hp', List.mem_cons_self⟩)))) i hi)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | via r' => exact hz.trans (hq.vias (r, r') (List.mem_filterMap.2 ⟨_, hp', rfl⟩))
    | wsav c j =>
      obtain ⟨h1, hw⟩ := O.pub.savs _ hp' c List.mem_cons_self
      have hjl : j < C.slots.length := (hC.waits _ hp').1 j List.mem_cons_self
      have hjc : C.slots.getD j 0 = c := of_decide_eq_true (hC.waits _ hp').2
      have hc : c ∈ C.slots := by
        rw [← hjc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        exact List.getElem_mem hjl
      refine hz.trans ((hq.waits r j (.inr ⟨c, hp'⟩)).trans ?_)
      rw [hjc]
      show BitVec.ofNat 64 (wordOf m.dmem (F + BitVec.ofNat 64 c) 8) = reg s r
      rw [(hw.of_agree fun i hi ↦ by
        have hin := fw (i := i) h1 hi
        have hx := (P.frame hin).2
        exact hkeep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin)) (by omega)
          (npr h1 (hC.cert.2.2.2.2.2.2 c (List.mem_append_right _ hc)) i hi)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | win c =>
      have hw : (c, r) ∈ C.wrs := by
        obtain ⟨⟨a, b⟩, hx, h⟩ := List.any_eq_true.1 (hC.cert.2.2.2.2.2.1 _ hp' c List.mem_cons_self)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hx
      have h1 : c + 8 ≤ C.N := (hC.frW _ (hC.cert.2.2.2.1 _ hw)).1
      refine hz.trans ?_
      have hne : r ≠ C.pO := by
        have hf := hC.fin
        unfold SiteC.finOk at hf
        exact of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hf).2).1 _ hp')
      have hv : C.winV pool s r = reg s r := ite_eq_right hne
      show BitVec.ofNat 64 (wordOf st.data.dmem (F + BitVec.ofNat 64 c) 8) = reg s r
      rw [← hv, ((hq.wins _ hw).of_agree fun i hi ↦ (hfm _ (fw h1 hi)).1).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | wait j =>
      refine hz.trans ((hq.waits r j (.inl hp')).trans (congrArg _ (wordOf_congr fun i hi ↦ ?_)))
      have hjl : j < C.slots.length := (hC.waits _ hp').1 j List.mem_cons_self
      have hc : C.slots.getD j 0 ∈ C.slots := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        exact List.getElem_mem hjl
      have hws : C.slots.getD j 0 ∉ C.wslots := fun hx ↦ by
        have h : (!C.wslots.contains (C.slots.getD j 0)) = true := (hC.waits _ hp').2
        rw [List.contains_iff_mem.2 hx] at h
        cases h
      have hin := fw (i := i) (hC.slots _ hc) hi
      have hx := (P.frame hin).2
      rw [hkeep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin)) (by omega)
        (npr (hC.slots _ hc) (fun x hx ↦ ((hC.frW _ (hC.cert.2.2.2.1 x hx)).2 _ hc).resolve_left hws) i hi)]
      exact wfr (hC.slots _ hc) (fun x hx ↦ ((hC.frW x hx).2 _ hc).resolve_left hws) i hi
    | rel c =>
      obtain ⟨h1, h2⟩ := hC.relW _ hp' c List.mem_cons_self
      refine hz.trans ?_
      show BitVec.ofNat 64 _ = BitVec.ofNat 64 _
      refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
      exact (hfr _ (fw h1 hi) (npr h1 (fun x hx ↦ h2 _ (hC.cert.2.2.2.1 x hx)) i hi)).trans (wfr h1 h2 i hi)
  · rwa [← Option.not_isSome, hq.map, Option.not_isSome] at hx
  · have np : ¬ InRange pool poolBytes q := fun hx ↦ by
      rw [← Option.not_isSome, (P.pool_byte P.since (hpl hx)).2.2] at hu; cases hu
    rw [hR q np]
    refine hend.hole q hh ?_
    rw [← Option.not_isSome, hq.map, O.map hC P, Option.not_isSome]
    exact hu
  · rw [hR q (hst2 q hx).2]
    exact (hst2 q hx).1.trans (P.ro q (hx.imp_right fun hx ↦ .inr (.inr hx))).symm
  · exact hoa q hx
  · have hb := (hJ.byte q hj)
    rintro (hx | hx | hx | hx)
    · exact hb.stack (hsm q hx)
    · rw [hq.rdim] at hx
      refine hb.pool (hpl ?_)
      rcases hx with hx | hx | hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
    · exact hb.pool (lateB q hx).1
    · exact nrt q (O.pub.kept q hb.mapped) hb.off ((hrm q).1 hx)

/-- **A whole site**, from the test of `POOL` to its end, or to a stop of the job's claims: any job. -/
theorem site_to (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {s : MachineState}
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs)
    (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false)
        (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} {stop : MachineState → Prop} (hst : StopsOk stop)
        (hJ : JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W End Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteTo C k rt T pool wp cell sc F Sd l σ J End Wr s.data
        σ1 l1 st) s :=
  Eventually.bind (at_open hC hp P hpc hrsp hdf) fun _ O ↦
    Eventually.bind (disp_run hC hp P O hbud hst hJ) fun _ hq ↦ hq.elim (fun hs ↦ .done _ (.inl hs)) fun ⟨_, hq⟩ ↦
      (rel_core hC hp P O hJ hq).mono fun _ hx ↦ .inr hx

/-- **The generation at the end of the wait** is the one at the opening, one higher: nothing writes it after the view of `drain`'s call. -/
theorem gen_end (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} {stop : MachineState → Prop} (hJ : JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W
        End Wr stop s) {m : MachineData}
    (hq : WaitEnd C k rt T pool wp sc F l σ Sd J End Wr s o.data.dmem m st) :
    WordAt st.data.dmem pool 8 ((wordOf o.data.dmem pool 8 + 1) % 2 ^ 64) := by
  obtain ⟨σ1, l1, hend⟩ := hq.ends
  have hT := P.two
  obtain ⟨_, E⟩ := P.entry
  have hF := P.top
  have hSd := P.low
  have L := O.since
  have hd128 : drainFrame = 128 := rfl
  have PF := since_facts hT E L P.live
  have PP := E.ready.1.2.1 hT
  have hlo := E.ready.2.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  refine hq.gen.of_agree fun i hi ↦ ?_
  have e : (pool + BitVec.ofNat 64 i).toNat = pool.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_ofLt (by unfold poolBytes; omega)
  obtain ⟨b2, b4, b5⟩ := P.pool_byte L (P.pool_in hin)
  have hnw : ∀ {c : Nat}, 8 ≤ c → c + 8 ≤ 392 → ¬ InRange (pool + BitVec.ofNat 64 c) 8 (pool + BitVec.ofNat 64 i) := fun h8 hc hq ↦ by
    rw [in_iff (by omega) (by decide), e] at hq
    omega
  refine hend.loc _ ?_ fun hw ↦ (hJ.wr _ hw).2.1 (P.pool_in hin)
  rintro (hx | hx | hx | hx)
  · have hF8 : (F - 8#64).toNat = F.toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
    have e2 : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = F.toNat - 8 - (Sd + 128) := by
      rw [hq.rspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratch at hx
    rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hx
    exact b2 (P.stk _ (by omega) (by omega))
  · rw [hq.rdim] at hx
    rcases hx with hx | hx | hx
    · exact hnw (c := 128) (by decide) (by decide) hx
    · exact hnw (c := 256) (by decide) (by decide) hx
    · exact hnw (c := 384) (by decide) (by decide) hx
  · rcases hx with hx | ⟨i', -, hi', hx⟩
    · exact (hlo _ (lateMem_same L.threads hx)).1 hin
    · refine not_both_of_apart PP.workers (show NoWrap pool poolBytes from hpnw) hanw hin ?_
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi')
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hx ⊢
      unfold workerBytes at h1
      bv_omega
  · rcases hx with h3 | h3 | ⟨i', hi', h3⟩
    · exact b4.1 h3
    · rw [← Option.not_isSome, hq.map, b5] at h3; cases h3
    · exact b4.2.2 i' hi' (.inr h3)

/-- **At the end of the wait** of a job of effects (`w`), from the opening `o`: `WaitEnd` with `drain`'s end (`DrainEnd`) from the view `m` of its call, and the
generation one higher. -/
@[expose] def JoinAt (C : SiteC) (k : Nat) (rt : Runtime) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (F : BitVec 64) (l : Nat → BitVec 64 × Nat)
    (σ : RtState) (Sd : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 → Prop) (s : MachineData)
    (o w : MachineState) : Prop :=
  ∃ m, WaitEnd C k rt T pool wp sc F l σ Sd J (fun m d σ' l' ↦
      DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := d } σ' l') Wr s o.data.dmem m w ∧
    WordAt w.data.dmem pool 8 ((wordOf o.data.dmem pool 8 + 1) % 2 ^ 64)

/-- **A whole site of a job of effects**, from the test of `POOL` to its end, or to a stop of the job's claims: with the store that opens the dispatch and the end of the wait on the way. -/
theorem site_visits (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {s : MachineState}
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs)
    (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false)
        (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Wr : BitVec
        64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hJ : JobAt C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W eff
        Wr stop s.data) :
    Eventually (step1 Host.exe) (fun o ↦ AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s.data o ∧
      Eventually (step1 Host.exe) (fun w ↦ stop w ∨ JoinAt C k rt T pool wp sc F l σ Sd job J eff Wr s.data o w ∧
        Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteEnd C k rt T pool wp cell sc F Sd l σ job J eff Wr s.data σ1 l1 st) w) o) s := by
  have hJ' : JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W (fun m d σ' l' ↦
      DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := d } σ' l') Wr stop
          s.data :=
    { hJ with run := fun {_ m _ _ _ _} hD h1 h2 h3 ↦ (hJ.run hD h1 h2 h3).mono fun st hx ↦ hx.imp_right fun ⟨a, b, c,
        ⟨σ', l', h⟩, w⟩ ↦
        ⟨a, b, c, ⟨σ', l', h.step, h.hole, h.saved.2, hJ.loc (m' := { m with dmem := st.data.dmem }) h h1, h⟩, w,
          h.ids wp hD.there.array.1⟩ }
  refine (at_open hC hp P hpc hrsp hdf).mono fun o O ↦ ⟨O, (disp_run hC hp P O hbud hst hJ').mono fun w hq ↦ hq.imp_right fun ⟨m, hq⟩ ↦
    ⟨⟨m, hq, gen_end P O hJ' hq⟩, (rel_core hC hp P O hJ' hq).mono fun _ ⟨σ1, l1, E⟩ ↦ ⟨σ1, l1, ?_⟩⟩⟩
  obtain ⟨m, d, h, h1, h2, h3, -⟩ := E.ends
  exact ⟨E.pc, E.rsp, E.df, E.regs, E.step, h.new, E.hole, E.kept, E.idle, E.statics, E.woken, E.ids, E.arr0, E.off, m, _, h,
      h1, h2, h3⟩

/-- **A whole site of a job of effects**, from the test of `POOL` to its end, or to a stop of the job's claims. -/
theorem site_run (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {s : MachineState}
    (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs)
    (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false)
        (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Wr : BitVec
        64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hJ : JobAt C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W eff
        Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteEnd C k rt T pool wp cell sc F Sd l σ job J eff Wr
        s.data σ1 l1 st) s :=
  (site_visits hC hp P hpc hrsp hdf hbud hst hJ).bind fun _ h ↦ h.2.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦
    h.2.mono fun _ h ↦ .inr h

end

#guard_axioms ProverAsm.Runtime.X64.DispSite.site_to
#guard_axioms ProverAsm.Runtime.X64.DispSite.site_run

end ProverAsm.Runtime.X64.DispSite
