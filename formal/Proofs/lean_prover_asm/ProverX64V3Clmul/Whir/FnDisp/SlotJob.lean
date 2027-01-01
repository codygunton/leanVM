module

public import ProverX64V3Clmul.Whir.FnDisp.Chunk
public import ProverX64V3Clmul.Whir.Slots.Turns
public import ProverAsm.Runtime.X64.LoneSlots
public import ProverAsm.Runtime.Hole
import ProverAsm.Runtime.Sites.Commit.Merkle
import ProverAsm.Heavy

/-!
# A function of WHIR whose tasks fold into the workers' slots (x86-64)

- `SlotIn`: the point before the tasks, for a job `J` of tasks that fold into slots (`SlotTasks`); what the tasks write is in new blocks of the function. `SlotDone`: the point after them: the slots
  hold what the claims left, and each task has done its own bytes.
- `SlotIn.pooled`: **the tasks on the pool**, by a dispatch inlined in the function (`SiteC`).
- `SlotIn.alone`: **the tasks by the function itself**, which calls the job's trampoline on all of them, as one thread does. The trampoline asks for the thread's number.

Both take the claims' contract `ClaimRunSlots` from every memory that has the job's bytes of the point before the tasks.
-/

namespace ProverX64V3Clmul.Whir.FnDisp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Slots (SlotTasks)

@[expose] public section

/-- What the job's `n` tasks write on `T` workers: the slots and the tasks' bytes. -/
def _root_.ProverX64V3Clmul.Whir.Slots.SlotTasks.Out (J : SlotTasks) (T n : Nat) (q : BitVec 64) : Prop := (∃ w < T, J.K.V w q) ∨ ∃ t < n, J.P t q

/-- **Before the `n` tasks of `J`**, at the state `s`: `B` are the job's bytes, each in the frame and none of `Fw`, or in an argument's region, or in a new block of `bl`; what the tasks write is in
these blocks. -/
structure SlotIn [Kraken.Labels] (c : Fn) (J : SlotTasks) (n : Nat) (B : BitVec 64 → Prop) (F : BitVec 64) (N : Nat) (Fw : BitVec 64 → Prop) (bl : List (BitVec 64 × Nat)) (σ1 : RtState)
    (s : MachineData) (X : BitVec 64 → Prop) : Prop where
  before : Before c σ1 s X
  wr : ∀ q, X q → InRegions c.rw q ∧ (c.m.dmem.get? q).isSome
  ok : ∀ e : DataMem, (∀ q, B q → e.get? q = s.dmem.get? q) → J.Ok c.T n B e
  pos : 0 < n
  blocks : ∀ b ∈ bl, b ∈ σ1.live ∧ b ∉ c.σ.live ∧ 0 < b.2
  bytes : ∀ q, B q → (F.toNat ≤ q.toNat ∧ q.toNat < F.toNat + N ∧ ¬ Fw q) ∨ (∃ r ∈ c.rw ++ c.ro, InRange r.1 r.2 q ∧ (c.m.dmem.get? q).isSome) ∨ ∃ b ∈ bl, InRange b.1 b.2 q
  out : ∀ q, J.Out c.T n q → ∃ b ∈ bl, InRange b.1 b.2 q
  fw : ∀ q, Fw q → scratch c.m c.S q

/-- What the claims left: a tiling of the tasks, each worker's slot after its claims, and each task's own bytes. -/
def SlotRun (J : SlotTasks) (T n : Nat) (d : DataMem) : Prop := ∃ cs, Tiles T 0 n cs ∧ (∀ w < T, J.K.I w (cs.filter (·.worker == w)) d) ∧ ∀ t < n, J.New t d

/-- **After the tasks**, at `e`, from `s`. -/
structure SlotDone [Kraken.Labels] (c : Fn) (J : SlotTasks) (n : Nat) (F : BitVec 64) (Fw : BitVec 64 → Prop) (bl : List (BitVec 64 × Nat)) (s : MachineData) (X : BitVec 64 → Prop)
    (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (e : MachineData) : Prop where
  since : Since c σ2 l2 e X
  blocks : ∀ b ∈ bl, b ∈ σ2.live ∧ ∀ i < c.T, b ≠ lineBlock (l2 i)
  run : SlotRun J c.T n e.dmem
  hole : HoleKept s e
  keep : ∀ q, ¬ c.Disp q → ¬ scratchRet c.m c.S q ∨ F.toNat ≤ q.toNat → ¬ Fw q → e.dmem.get? q = s.dmem.get? q

/-- **The claims' contract** on `T` workers, with `Sd` bytes of stack a claim, from every memory with the job's bytes of `d`. -/
def SlotsRun [Host] (c : Fn) (J : SlotTasks) (job : Job) (T Sd : Nat) (B : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∀ e : DataMem, (∀ q, B q → e.get? q = d.get? q) → ClaimRunSlots c.rt Sd T c.sc.tbs True job c.cell B J.K (fun _ ↦ J.R) J.W J.Q (fun _ ↦ 1) (fun _ ↦ False) e

end

public section

theorem SlotRun.congr [Kraken.Labels] {J : SlotTasks} {T n : Nat} {B : BitVec 64 → Prop} {e d d' : DataMem} (ok : J.Ok T n B e) (h : SlotRun J T n d) (hq : ∀ q, B q → d'.get? q = d.get? q) :
    SlotRun J T n d' := by
  obtain ⟨cs, h1, h2, h3⟩ := h
  exact ⟨cs, h1, fun w hw ↦ ok.keep w _ _ _ (h2 w hw) fun q hv ↦ hq q (ok.slot w hw q hv).1, fun t ht ↦ ok.new t ht _ _ (h3 t ht) fun q hp ↦ hq q (ok.own t ht q hp).1⟩

section
variable [Kraken.Labels] {c : Fn} {J : SlotTasks} {n : Nat} {B : BitVec 64 → Prop} {F : BitVec 64} {N d S1 : Nat} {Fw : BitVec 64 → Prop} {bl : List (BitVec 64 × Nat)} {σ1 : RtState}
  {s : MachineData} {X : BitVec 64 → Prop} {q : BitVec 64}

omit [Kraken.Labels] in
/-- What a claim writes. -/
theorem slot_out {cl : Claim} {T : Nat} (hc : ClaimOf T n cl) (h : J.W cl q) : J.Out T n q := h.elim (fun h ↦ .inl ⟨_, hc.2.2, h⟩) fun ⟨t, ht, h⟩ ↦
  .inr ⟨t, by have := (SlotTasks.mem_tasks.1 ht).2; have := hc.2.1; omega, h⟩

theorem SlotIn.okS (h : SlotIn c J n B F N Fw bl σ1 s X) : J.Ok c.T n B s.dmem := h.ok _ fun _ _ ↦ rfl

theorem SlotIn.outB (h : SlotIn c J n B F N Fw bl σ1 s X) (hq : J.Out c.T n q) : B q := hq.elim (fun ⟨w, hw, hq⟩ ↦ (h.okS.slot w hw q hq).1) fun ⟨t, ht, hq⟩ ↦ (h.okS.own t ht q hq).1

/-- A new block is no worker's line. -/
theorem SlotIn.line (h : SlotIn c J n B F N Fw bl σ1 s X) (hc : c.Ok) {b : BitVec 64 × Nat} (hb : b ∈ bl) : ∀ i < c.T, b ≠ lineBlock (c.sc.lines i) := fun i hi e ↦ by
  obtain ⟨-, h2, h3⟩ := h.blocks b hb
  refine h2 (e ▸ (hc.ready.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_))
  have : (lineBlock (c.sc.lines i)).2 = 0 := by unfold lineBlock lineBytes; simp [h0]
  rw [e] at h3
  omega

theorem SlotIn.blk_rt (h : SlotIn c J n B F N Fw bl σ1 s X) {b : BitVec 64 × Nat} (hb : b ∈ bl) (hq : InRange b.1 b.2 q) : c.Rt q :=
  h.before.since.new (h.blocks b hb).1 (h.blocks b hb).2.1 hq

theorem SlotIn.out_rt (h : SlotIn c J n B F N Fw bl σ1 s X) (hq : J.Out c.T n q) : c.Rt q := by
  obtain ⟨b, hb, hq⟩ := h.out q hq
  exact h.blk_rt hb hq

/-- **A byte of the job.** -/
theorem SlotIn.byte (h : SlotIn c J n B F N Fw bl σ1 s X) (hc : c.Ok) (g : Geo c F N d S1) (hq : B q) :
    (¬ scratchRet c.m c.S q ∨ F.toNat ≤ q.toNat) ∧ ¬ c.Used q ∧ OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome ∧ ¬ Fw q := by
  have P := h.before.since
  have g1 := g.at_; have g2 := g.top; have g3 := g.low
  rcases h.bytes q hq with ⟨a1, a2, a3⟩ | ⟨r, hr, hx, hm⟩ | ⟨b, hb, hx⟩
  · have hs : scratchRet c.m c.S q := hc.stk.2 (by omega)
    have hd := hc.stk_disp hs
    obtain ⟨j, hj, e⟩ := off_of_inRange hs
    exact ⟨.inr a1, fun hu ↦ (hc.used hu).1 hs, P.off hd (hc.stk_got hs), P.mapped hd (by rw [e]; exact hc.rt.1.2.2 j hj), a3⟩
  · obtain ⟨b1, -, b3, -, b5⟩ := hc.reg hr hx
    have hd := hc.reg_disp hr hx hm
    exact ⟨.inl b1, b5, P.off hd b3, P.mapped hd hm, fun hf ↦ b1 (LibcWitness.scratch_scratchRet (h.fw q hf))⟩
  · have hr := h.blk_rt hb hx
    have hs : ¬ scratchRet c.m c.S q := fun hs ↦ hc.stk_disp hs (rt_disp hr)
    obtain ⟨b1, b2⟩ := P.block (h.blocks b hb).1 (h.line hc hb) hx
    exact ⟨.inl hs, hc.rt_used hr, b1, b2, fun hf ↦ hs (LibcWitness.scratch_scratchRet (h.fw q hf))⟩

end

/-! ## On the pool -/

section
variable [Host] {c : Fn} {J : SlotTasks} {n : Nat} {B : BitVec 64 → Prop} {C : SiteC} {F : BitVec 64} {d Sd : Nat} {bl : List (BitVec 64 × Nat)} {σ1 : RtState} {s : MachineData}
  {X : BitVec 64 → Prop} {entry : Int64} {data : BitVec 64}

/-- **What the pool's contract leaves of the job** is a job's end at a site. -/
theorem slot_end {job : Job} {m : MachineData} {wp : BitVec 64} (hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp) {rt : Runtime} {T : Nat} {sc : Scratches}
    {cell : BitVec 64} {l : Nat → BitVec 64 × Nat} {σ : RtState} {stop : MachineState → Prop} {slot priv : BitVec 64 → Prop} {γ : Ghost} {e : DataMem}
    (h : SlotReal (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False J.K J.W J.Q γ e) :
    (∃ σ' l', JobEnd rt T wp sc Sd l σ (J.Out T job.tasks) (fun _ e _ _ ↦ SlotRun J T job.tasks e) m e σ' l') ∧
      Woken T wp σ.thr m.dmem e ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs e) := by
  subst hwp
  obtain ⟨cs, gs, ht, hQ, hS, h⟩ := h.out
  obtain ⟨⟨cs', gs', l', ht', hQ', -, hU, hst, -, hhole, hkept, -, hso⟩, hw, hid⟩ := h
  obtain ⟨hl1, hl2⟩ := hU id
  refine ⟨⟨γ.rt, l', hst, hhole, hkept, fun q hq hn ↦ ?_, cs, ht, fun w hw ↦ (hS w hw).1, fun t htn ↦ ?_⟩, hw, hid⟩
  · by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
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
      · exact hn (slot_out (ht'.claimOf c hc) hx)
  · have hm : t ∈ cs.flatMap fun c ↦ List.range' c.start (c.stop - c.start) := by
      rw [show cs.flatMap (fun c ↦ List.range' c.start (c.stop - c.start)) = List.range' 0 (job.tasks - 0) from ht.flatMap_tasks]
      exact List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hm
    exact (hQ c hc).2 t hm

/-- **The tasks are a job of the site.** -/
theorem SlotIn.jobTo (h : SlotIn c J n B F C.N (FrW C F) bl σ1 s X) (hc : c.Ok) (hole : HoleUnmapped s.dmem) (g : Geo c F C.N d (Sd + drainFrame + 8)) (hT : 2 ≤ c.T)
    (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry) (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) (hdata : data = F + BitVec.ofNat 64 C.env)
    (htk : n = (reg s C.tk).toNat) (hsm : n < 2 ^ 62) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    (hrun : SlotsRun c J ⟨data, addrOf C.vt, n, entry⟩ c.T Sd B s.dmem) :
    JobTo C c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.m F Sd c.sc.lines σ1 ⟨data, addrOf C.vt, n, entry⟩ B (fun _ ↦ J.R) J.W (fun _ e _ _ ↦ SlotRun J c.T n e) (J.Out c.T n)
      (fun _ ↦ False) s := by
  have vt : ∀ {q}, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRange (addrOf C.vt) (vtableCall + 8) q := fun hq ↦ BarFix.sub hq (Nat.le_refl _) (by decide)
  refine
    { data := hdata
      vtable := rfl
      entry := hv
      tasks := htk
      small := hsm
      byte := fun q hq ↦ ?_
      reads := fun _ q _ hq ↦ .inl (h.okS.reads q hq).1
      writes := fun cl q hcl hq ↦ ⟨h.outB (slot_out hcl hq), slot_out hcl hq⟩
      wr := fun q hq ↦ ?_
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h.byte hc g hq
    refine ⟨b4, b2, b3, fun hx ↦ b1.elim (fun h ↦ h (hc.stk.2 ?_)) fun h ↦ by omega, b5⟩
    have := g.at_; have := g.low
    omega
  · have hx := h.out_rt hq
    refine ⟨fun hs ↦ hc.stk_disp hs (rt_disp hx), hc.rt_used hx, fun hy ↦ ?_⟩
    rcases hy with hy | hy | hy | hy
    · exact hc.rt_used hx (h.before.since.pool (.inr (.inl hy)))
    · obtain ⟨-, r2, r3, r4, -⟩ := hc.threadRo hT hy
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact r2 hx
      · exact not_none_of_some r3 hx
      · exact r4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
    · exact hc.reg_disp (List.mem_append_right _ hr) (vt hy) (LocalJob.mapped_at hv.1.1 hy) (rt_disp hx)
    · exact hc.rt_used hx (h.before.since.pool (.inr (.inr (.inl hy))))
  · refine (ClaimRunSlots.dispatch hd hA (hrun _ hm) (h.ok _ hm).use hJ (fun q hq ↦ ?_) fun _ w hw ↦ ?_).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?_
    · rw [← Option.not_isSome, hmap q, Option.not_isSome]
      exact hole q hq
    · rcases Nat.eq_zero_or_pos w with rfl | h0
      · rw [← hc.ready.1.2.2.2.2.1]; exact hc.ready.1.2.2.2.2.2.1
      · exact (hc.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
    · obtain ⟨h1, h2⟩ := slot_end (there_wp hA.there) hγ
      exact ⟨a, b, w, h1, h2⟩

/-- **The tasks on the pool**, from the test of `POOL` to the end of the dispatch. -/
theorem SlotIn.pooled {k : Nat} (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {st : MachineState} (h : SlotIn c J n B F C.N (FrW C F) bl σ1 st.data X) (hc : c.Ok) (hole : HoleUnmapped st.data.dmem)
    (g : Geo c F C.N d (Sd + drainFrame + 8)) (hT : 2 ≤ c.T) (hal : F.toNat % 16 = 0) (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry)
    (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hdata : data = F + BitVec.ofNat 64 C.env)
    (htk : n = (reg st.data C.tk).toNat) (hsm : n < 2 ^ 62) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hbud : c.rt.budget ≤ Sd + drainFrame)
    (hrun : SlotsRun c J ⟨data, addrOf C.vt, n, entry⟩ c.T Sd B st.data.dmem) (hpc : st.pc = Host.addrOf (k + C.start)) (hrsp : rspOf st.data = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + C.fin) ∧ rspOf st'.data = F ∧ st'.data.df = false ∧
      (∀ p ∈ C.regs, reg st'.data p.1 = p.2.val C.slots st.data F p.1) ∧ ∃ σ2 l2, SlotDone c J n F (FrW C F) bl st.data X σ2 l2 st'.data) st := by
  have P := h.before.since
  have hj := h.jobTo hc hole g hT hv hr hdata htk hsm hd hrun
  refine (site_to hC hp (h.before.pt hc (fun q hq ↦ (h.wr q hq).1) g hT hal hv hr hkn) hpc hrsp hdf hbud (stop := fun _ ↦ False) ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩ hj).mono fun st' hx ↦ ?_
  obtain ⟨σ2, l2, E⟩ := hx.resolve_left id
  have g1 := g.at_; have g3 := g.low
  have hdr : drainFrame = 128 := rfl
  obtain ⟨k1, k2, -⟩ := hc.rt.1
  have hP := P.rt.2.2.1
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  have hlow : ∀ q, scratch st.data (Sd + drainFrame + 8) q ↔ F.toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat := fun q ↦ by
    have e : (F - BitVec.ofNat 64 (Sd + drainFrame + 8)).toNat = F.toNat - (Sd + drainFrame + 8) := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [hrsp, Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have hst : ∀ q, scratch st.data (Sd + drainFrame + 8) q → scratch c.m c.S q := fun q hq ↦ by
    have := (hlow q).1 hq
    have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  -- a byte that no part of the dispatch writes
  have off : ∀ q, ¬ DispatchMem (Sd + drainFrame + 8) σ1 c.pool c.wp c.T c.sc st.data q → ¬ J.Out c.T n q → ¬ FrW C F q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 ↦ by
    refine E.off q (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ h1 (.inl ((hlow q).2 hx))) (fun hx ↦ ?_) h2 h3
    · exact h1 (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))
    · refine h1 (.inr (.inr (.inr (.inl ?_))))
      rcases hx with hx | ⟨i, -, hi, hx⟩
      · exact .inr ⟨hT, hx⟩
      · refine .inl ⟨hT, .inr (.inl ?_)⟩
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hx ⊢
        unfold workerBytes at h1
        bv_omega
    · rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact h1 (.inr (.inl hx))
      · exact h1 (.inr (.inr (.inl hx)))
      · exact h1 (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  refine ⟨E.pc, E.rsp, E.df, E.regs, σ2, l2, P.step hc (E.dispatchRt hT hP (fun i hi q hq hx ↦ ?_) fun i h0 hi j hj e ↦ ?_) E.kept hst fun q hq ↦ ?_, fun b hb ↦ ⟨E.step.2.2.2.1 _ (h.blocks b hb).1 (h.line hc hb),
    fun i hi e ↦ ?_⟩, ?_, E.hole, fun q h1 h2 h3 ↦ ?_⟩
  · exact hc.rt_used (.inr (.inr ⟨i, hi, hq⟩)) (P.pool (.inl hx))
  · have hl := ((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1
    have hpos := (P.rt.1.2.1.2.2 _ hl).2.2.2.2.1
    have hin : InRange (σ1.thr i) threadBytes (σ1.thr i) := inRange_self hpos
    have et := congrFun P.rt.2.2.2.2.2.2.2.2 i
    exact hc.rt_used (.inr (.inr ⟨j, hj, by rw [← e]; exact hin⟩)) (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (by rw [← et]; exact hin)⟩⟩))
  · exact off q (fun hx ↦ hq (.inl hx)) (fun hx ↦ hq (.inr (.inr (.inl (h.out_rt hx))))) fun hx ↦ hq (.inr (.inr (.inr (h.fw q hx))))
  · obtain ⟨b1, -, b3⟩ := h.blocks b hb
    have hin : InRange b.1 b.2 b.1 := inRange_self b3
    obtain ⟨⟨c1, -, c3⟩, c4⟩ := P.block b1 (h.line hc hb) hin
    rcases E.step.2.2.1 i hi b.1 (by rw [← e]; exact hin) with hx | hx | ⟨i, hi, hx⟩
    · exact c1 hx
    · exact not_none_of_some c4 hx
    · exact c3 i hi (.inr hx)
  · obtain ⟨m, d, hE, -, -, d3, -⟩ := E.ends
    exact hE.congr h.okS d3
  · refine off q (fun hx ↦ ?_) (fun hx ↦ h1 (rt_disp (h.out_rt hx))) h3
    rcases P.disp hx with hx | hx
    · have := (hlow q).1 hx
      exact h2.elim (fun h ↦ h (LibcWitness.scratch_scratchRet (hst q hx))) fun h ↦ by omega
    · exact h1 hx

#guard_axioms SlotIn.pooled

/-! ## By the function itself -/

/-- **The tasks by the function itself**, on one thread: from the call of the trampoline, whose return address is the word below `F`, to its return. -/
theorem SlotIn.alone {N S1 : Nat} {Fw : BitVec 64 → Prop} {vt : BitVec 64} (h : SlotIn c J n B F N Fw bl σ1 s X) (hc : c.Ok) (hole : HoleUnmapped s.dmem) (g : Geo c F N d (S1 + 768))
    (hal : F.toNat % 16 = 0) (hT : c.T = 1) (L : LoneLib c.rt (c.sc.tbs 0)) (hrun : SlotsRun c J ⟨data, vt, n, entry⟩ 1 S1 B s.dmem) {e : MachineData}
    (hsp : rspOf e = F - 8#64) (hs : SameOutside s.dmem e.dmem fun q ↦ F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat) (hk : Kept s.dmem e.dmem) (hdf : e.df = false)
    (h1 : reg e .rdi = data) (h2 : (reg e .rsi).toNat = 0) (h3 : (reg e .rdx).toNat = n) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf e ∧ rspOf st.data = F ∧ st.data.df = false ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = e.regs.get64 r) ∧
      ∃ σ2 l2, SlotDone c J n F Fw bl s X σ2 l2 st.data) ⟨e, entry⟩ := by
  have g1 := g.at_; have g2 := g.top; have g3 := g.low
  obtain ⟨k1, k2, -⟩ := hc.rt.1
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := by rw [BitVec.toNat_sub]; simp; omega
  have e1 : (rspOf e - BitVec.ofNat 64 S1).toNat = F.toNat - 8 - S1 := by rw [hsp, BitVec.toNat_sub, hF8, BitVec.toNat_ofNat]; omega
  have hsr : ∀ q, scratchRet e S1 q ↔ F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat := fun q ↦ by
    unfold scratchRet; rw [Sym.inRange_iff (by rw [e1]; omega), e1]; omega
  have hlow : ∀ q, F.toNat - 8 - S1 ≤ q.toNat → q.toNat < F.toNat → scratch c.m c.S q := fun q a b ↦ by
    have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have lone : ∀ {q}, LoneStk S1 e q → scratchRet c.m c.S q ∧ q.toNat < F.toNat + 8 := fun {q} hq ↦ by
    unfold LoneStk at hq
    rw [hsp, hF8] at hq
    exact ⟨hc.stk.2 (by omega), by omega⟩
  -- the point at the trampoline's entry
  have P : Since c σ1 c.sc.lines e X := h.before.since.quiet hc hs hk h.wr fun q hq ↦ .inl (hlow q (by omega) hq.2)
  have bytes : ∀ q, B q → ¬ (F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat) := fun q hq hx ↦
    (h.byte hc g hq).1.elim (fun h ↦ h (LibcWitness.scratch_scratchRet (hlow q hx.1 hx.2))) fun h ↦ by omega
  have he : ∀ q, B q → e.dmem.get? q = s.dmem.get? q := fun q hq ↦ hs q fun hx ↦ bytes q hq (by omega)
  have hcell : ∀ {q}, InRange c.cell 8 q → c.Used q := fun hq ↦ .inl (.inr (.inr (.inr (.inl hq))))
  have one : ∀ {q}, OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q → OffRt σ1 1 c.sc.tbs c.sc.off c.sc.lines q := fun hx ↦ by rwa [hT] at hx
  have stk : ∀ {q}, scratchRet c.m c.S q → OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (e.dmem.get? q).isSome := fun {q} hs ↦ by
    have hn := hc.stk_disp hs
    obtain ⟨i, hi, e⟩ := off_of_inRange hs
    exact ⟨P.off hn (hc.stk_got hs), P.mapped hn (by rw [e]; exact hc.rt.1.2.2 i hi)⟩
  have hP := P.rt.2.2.1
  have R : LoneRoom c.rt S1 c.sc.tbs c.sc.off c.cell σ1 c.sc.lines e := by
    refine ⟨P.rt.1, by have := hP.1.2.2.2.1; rwa [hT] at this, by have := hP.2.1; rwa [hT] at this, by rw [hsp, hF8]; omega, by rw [hsp, hF8]; omega,
      fun q hq ↦ ⟨one (stk (lone hq).1).1, (stk (lone hq).1).2⟩, fun q hq ↦ ?_⟩
    have hu : c.Used q := by
      rcases hq with (hq | hq | hq) | hq
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr (.inl hq)))
      · exact hcell hq
      · exact .inl (.inr (.inr (.inr (.inr hq))))
    obtain ⟨u1, u2, u3, u4, -, u6⟩ := hc.used hu
    have hn : ¬ c.Rt q := fun hx ↦ hc.rt_used hx hu
    refine ⟨fun hx ↦ u1 (lone hx).1, one ⟨fun ho ↦ hn (P.rtMem (.inl ho)), u3, fun i hi hx ↦ ?_⟩, P.kept q hn u6⟩
    rcases hx with hx | hx
    · exact u4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩
    · exact hn (P.rtMem (.inr (.inr ⟨i, hi, hx⟩)))
  have okE := h.ok _ he
  rw [hT] at okE
  have all : ClaimOf 1 n ⟨0, n, 0⟩ := ⟨h.pos, Nat.le_refl _, Nat.zero_lt_one⟩
  have hB : ClaimBytes (loneDisp c.rt S1 c.sc.tbs c.sc.off ⟨data, vt, n, entry⟩ c.cell σ1 c.sc.lines e fun _ ↦ False) B (fun _ ↦ J.R) J.W := by
    refine R.bytes (fun q hq ↦ ?_) (fun _ q _ hq ↦ .inl (okE.reads q hq).1) fun cl q hcl hq ↦ ?_
    · obtain ⟨b1, b2, b3, b4, -⟩ := h.byte hc g hq
      refine ⟨?_, fun hx ↦ b2 (hcell hx), one b3, hk q b4⟩
      by_cases hl : LoneStk S1 e q
      · exact .inr (by rw [hsp, hF8]; exact b1.elim (fun h ↦ absurd (lone hl).1 h) fun h ↦ by omega)
      · exact .inl hl
    · have ho : J.Out c.T n q := by rw [hT]; exact slot_out hcl hq
      have hr := h.out_rt ho
      refine ⟨h.outB ho, fun hl ↦ hc.stk_disp (lone hl).1 (rt_disp hr), fun hy ↦ hc.rt_used hr ?_⟩
      rcases hy with (hy | hy | hy) | hy
      · exact .inl (.inr (.inl hy))
      · exact .inl (.inr (.inr (.inl hy)))
      · exact hcell hy
      · exact .inl (.inr (.inr (.inr (.inr hy))))
  have hst : StackOk e S1 := ⟨by rw [hsp, hF8]; omega, by rw [hsp, hF8]; omega, fun i hi ↦ by
    have hx := (hsr _).1 (inRange_ofNat (a := rspOf e - BitVec.ofNat 64 S1) hi (by omega))
    exact (stk (LibcWitness.scratch_scratchRet (hlow _ hx.1 hx.2))).2⟩
  have h0 : WordAt e.dmem c.cell 8 0 := hP.1.2.2.1
  have stkm : ∀ q, F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat → (s.dmem.get? q).isSome := fun q hq ↦ by
    have hq := LibcWitness.scratch_scratchRet (hlow q (by omega) hq.2)
    exact h.before.since.mapped (hc.stk_disp hq) (by obtain ⟨j, hj, e⟩ := off_of_inRange hq; rw [e]; exact hc.rt.1.2.2 j hj)
  refine (ClaimRunSlots.lone (T := c.T) (hrun _ he) okE.use L R hB (hole.of_kept (m := s) (HoleKept.of_sameOutside hs stkm)) hc.ready.1.2.2.2.2.1 hc.ready.1.2.2.2.2.2.1 h.pos
    ⟨h1, h2, h3, hst, by rw [hsp, hF8]; omega, fun _ _ h ↦ h.elim, h0, trivial, trivial, hdf⟩ h0 (by omega) hP.1.2.2.2.1 fun w hw hn ↦ by omega).mono fun st E ↦ ?_
  obtain E := E.resolve_left id
  obtain ⟨bs, σ2, l2, hQ, hstep, -, hhole, hkept⟩ := E.run
  have hQ : J.Q ⟨0, n, 0⟩ bs st.data.dmem ∧ J.K.I 0 [⟨0, n, 0⟩] st.data.dmem := hQ
  have hstep : RtStep c.rt c.T c.sc.tbs c.sc.off σ1 c.sc.lines σ2 l2 e st.data := hstep
  have hkept : KeptOff (RtMem σ1 c.T c.sc.lines e.dmem) e.dmem st.data.dmem := hkept
  -- what the claim changed
  have same : SameOutside e.dmem st.data.dmem fun q ↦ J.Out c.T n q ∨ scratchRet e S1 q ∨ InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes q ∨ RtMem σ1 c.T c.sc.lines e.dmem q :=
    E.same.mono fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inl (by rw [hT]; exact slot_out all hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (by rw [hT]; exact hq)))
  have used : ∀ {q}, c.Used q → st.data.dmem.get? q = e.dmem.get? q := fun {q} hu ↦ same q fun hx ↦ by
    obtain ⟨u1, -, -, u4, -⟩ := hc.used hu
    rcases hx with hx | hx | hx | hx
    · exact hc.rt_used (h.out_rt hx) hu
    · exact u1 (LibcWitness.scratch_scratchRet (hlow q ((hsr q).1 hx).1 ((hsr q).1 hx).2))
    · exact u4 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_cons_self⟩, hx⟩
    · exact hc.rt_used (P.rtMem hx) hu
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hstep
  have no2 : ¬ 2 ≤ c.T := by omega
  have D : DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T c.sc [] l2 e st.data := by
    refine ⟨r1, fun b hb hn _ ↦ r4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), ?_, fun q hq ↦ absurd hq.1 no2, fun i hi q hq ↦ .inl (r3 i hi q hq),
      fun b hb hn q hq ↦ .inl (r6 b hb hn q hq), fun q hq ↦ ?_, r7⟩
    · exact PoolReady.carry (sc := c.sc) (lines' := l2) hP r7 r1.2.1 r1.2.2 r2 (fun b hb ⟨q, hq, hm⟩ ↦ absurd hm.1 no2) (fun i h0 hi ↦ by omega) (fun h ↦ absurd h no2)
        (fun q hq ↦ used (P.pool (.inr hq))) (fun h ↦ absurd h no2) fun hw ↦ hw.of_same (fun h ↦ absurd h no2) fun q ⟨i, h0, hi, _⟩ ↦ by omega
    · refine (r5 q hq).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hstk' : ∀ q, scratchRet e S1 q → scratch c.m c.S q := fun q hq ↦ hlow q ((hsr q).1 hq).1 ((hsr q).1 hq).2
  refine ⟨E.pc, by rw [E.rsp, hsp, BitVec.sub_add_cancel], E.df, E.regs, σ2, l2, P.step hc D hkept (S1 := 0) (fun q hq ↦ ?_) fun q hq ↦ same q fun hx ↦ hq ?_, fun b hb ↦ ?_, ⟨[⟨0, n, 0⟩], ?_, fun w hw ↦ ?_, fun t ht ↦ ?_⟩,
    (HoleKept.of_sameOutside hs stkm).trans hhole, fun q a b _ ↦ ?_⟩
  · unfold scratch InRange at hq
    omega
  · rcases hx with hx | hx | hx | hx
    · exact .inr (.inr (.inl (h.out_rt hx)))
    · exact .inr (.inr (.inr (hstk' q hx)))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨0, by omega, .inl hx⟩)))))
    · exact .inr (.inr (.inl (P.rtMem hx)))
  · obtain ⟨b1, -, b3⟩ := h.blocks b hb
    have hin : InRange b.1 b.2 b.1 := inRange_self b3
    obtain ⟨⟨c1, -, c3⟩, c4⟩ := P.block b1 (h.line hc hb) hin
    refine ⟨r4 _ b1 (h.line hc hb), fun i hi e ↦ ?_⟩
    rcases r3 i hi b.1 (by rw [← e]; exact hin) with hx | hx | ⟨i, hi, hx⟩
    · exact c1 hx
    · exact not_none_of_some c4 hx
    · exact c3 i hi (.inr hx)
  · rw [hT]; exact ⟨rfl, h.pos, Nat.le_refl _, Nat.zero_lt_one, Nat.le_refl _⟩
  · obtain rfl : w = 0 := by omega
    exact hQ.2
  · exact hQ.1.2 t (SlotTasks.mem_tasks.2 ⟨Nat.zero_le _, ht⟩)
  · refine (same q fun hx ↦ ?_).trans (hs q fun hx ↦ ?_)
    · rcases hx with hx | hx | hx | hx
      · exact a (rt_disp (h.out_rt hx))
      · have := (hsr q).1 hx
        exact b.elim (fun b ↦ b (LibcWitness.scratch_scratchRet (hstk' q hx))) fun b ↦ by omega
      · exact a (.inr (.inr (.inr (.inl ⟨0, by omega, .inl hx⟩))))
      · exact a (rt_disp (P.rtMem hx))
    · exact b.elim (fun b ↦ b (LibcWitness.scratch_scratchRet (hlow q (by omega) hx.2))) fun b ↦ by omega

#guard_axioms SlotIn.alone

end

end

end ProverX64V3Clmul.Whir.FnDisp
