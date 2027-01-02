module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.Ntt.RowsDisp.JobBytes
public import ProverX64V3Clmul.Ntt.RowsDisp.Wait
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# A dispatch of `rows` on the pool: from a site's first directive to the end of its wait

`PoolSite.run` takes the pool's contract and the job's own proof (`LocalJob`) and gives `Joined`: where the machine is
after the wait, the registers and the frame that the site keeps, what the job's claims leave, and the record of the
runtime and memory once the pool's locks are free again (`Released`).
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_off WaitEnd Released)

set_option Elab.async false

@[expose] public section

/-- **After the wait** of the site `X`, from `s0` at its first directive: the registers, the frame but for the site's
words, the pool's words that the release needs, what the claims leave (`Q`), and the record after the release. -/
structure Joined [Host] (X : PubSite) (c : Call) (k : Nat) (O : BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + X.ret + X.out)
  rsp : rspOf st.data = c.fbase + 8#64
  df : st.data.df = false
  pool : reg st.data X.pR = c.pool
  regs : ∀ r ∈ X.saved, reg st.data r = reg s0 r
  saves : ∀ y ∈ X.saves, WordAt st.data.dmem (c.fr y.1) 8 (reg s0 y.2).toNat
  slots : ∀ y ∈ X.slots, reg st.data y.2 = BitVec.ofNat 64 (wordOf s0.dmem (c.fr (8 + y.1)) 8)
  env : (poEnv c.fbase c.pool st.data).WFRo
  waitEnd : WaitEnd c.pool st.data.dmem
  lockw : WordAt st.data.dmem (c.fr X.lockO) 8 (c.pool + BitVec.ofNat 64 poolDispatchLock).toNat
  frame : ∀ i, 8 ≤ i → i < 616 → (∀ w ∈ X.wr, i < w.1 ∨ w.1 + w.2 ≤ i) →
    st.data.dmem.get? (c.fr i) = s0.dmem.get? (c.fr i)
  claims : ∃ cs, Tiles c.T 0 c.n cs ∧ ∀ c' ∈ cs, ∃ bs, Q c' bs st.data.dmem
  mapped : ∀ q, ¬ c.Gone q → (st.data.dmem.get? q).isSome
  mem : SameOutside c.m0.dmem st.data.dmem (c.RecW O)
  task : TaskOk c → st.data.dmem.get? c.it = s0.dmem.get? c.it
  record : ∀ d, Released c.pool st.data.dmem d → ∃ σ' ls', c.Rec O σ' ls' d

end

public section

/-- Each task is in a claim. -/
theorem tiles_cover {T : Nat} : ∀ {cs : List Claim} {a n : Nat}, Tiles T a n cs → ∀ i, a ≤ i → i < n →
    ∃ c ∈ cs, c.start ≤ i ∧ i < c.stop
  | [], _, _, h, i, h1, h2 => absurd (show _ ≤ _ from h) (by omega)
  | c :: _, _, _, ⟨e, _, _, _, ht⟩, i, h1, h2 => by
    by_cases hi : i < c.stop
    · exact ⟨c, List.mem_cons_self, by omega, hi⟩
    · obtain ⟨c', hc, h3⟩ := tiles_cover ht i (by omega) h2
      exact ⟨c', List.mem_cons_of_mem _ hc, h3⟩

section
variable [Host] {k S : Nat} {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat}

/-- What the pool's threads may write, in a later state's terms. -/
theorem Call.Core.lateFree {d : DataMem} (h : c.Core O σ ls d) {q : BitVec 64} (hq : LateFree σ c.wp c.T c.sc.tbs q) :
    LateFree c.σ c.wp c.T c.sc.tbs q := hq.imp_left fun hx => lateMem_same h.threads hx

/-- What a worker's start writes is one of the pool's bytes. -/
theorem late_pool (hT : 2 ≤ c.T) {q : BitVec 64} (h : LateMem c.σ c.T c.sc.tbs q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  rcases h with h | ⟨i, -, hi, h⟩
  · exact .inr (.inr ⟨hT, h⟩)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)

/-- **A site's dispatch on the pool.** -/
theorem PoolSite.run {st : MachineState} (h : PoolSite X c ls σ st.data) (L : c.Rec O σ ls st.data.dmem)
    (hk : NativeRustcX64.Placed code k) (hX : X.Ok) (hp : Pre X c) (hO : OutOk c O)
    (hS : S + drainFrame + 608 ≤ c.S) (hbud : c.rt.budget ≤ S) (hpc : st.pc = Host.addrOf (k + X.start))
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {Stp : MachineState → Prop} (hStp : StopsOk Stp) {own : Prop → MachineState → Prop} (hC : CauseStops own Stp) {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Prop → Disp → Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hW : ∀ c' q, ClaimOf c.T c.n c' → W c' q → O q) (hQ : ∀ c' bs d, Q c' bs d → bs = [])
    (hJ : ∀ o m, DrainEntry X c k S ls σ st.data o m → ∀ slot : BitVec 64 → Prop,
      (∀ q, slot q → scratchRet c.m0 c.S q) → ∀ (short : Prop) stk mem D, D = c.disp X S σ ls m slot stk mem (fun s => own short s ∨ Stp s) → EntryAt D →
      BarFix D → ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem → @LocalJob (Host.because short) D True False R W Q n (B short D)) :
    Eventually (step1 Host.exe) (fun s => Stp s ∨ Joined X c k O Q st.data s) st := by
  have hB2 : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  refine (h.to_drain hk hX hp hS hbud hpc).bind fun o ⟨_, E⟩ => ?_
  generalize c.poView X k S σ.thr o.data = m at E
  have A := E.dispatchAt hk hX hp hS h hStp
  obtain ⟨μ, hopen⟩ := A.opened
  have hwp := there_wp A.there
  have hslot : ∀ q, (X.waitCtx c.pool m).Slot q → scratchRet c.m0 c.S q := fun q ⟨y, hy, hq⟩ => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have h16 := (hX.slots z hz).1
    refine hp.fr_stk ?_
    have hq : InRange (rspOf m + 8#64 + BitVec.ofNat 64 z.1) 8 q := hq
    rw [E.rsp, show c.fbase + 8#64 + BitVec.ofNat 64 z.1 = c.fbase + BitVec.ofNat 64 (8 + z.1) from po_off _ 8 _] at hq
    exact BarFix.sub hq (by omega) (by decide)
  refine (hd c.T (X.job c) 0 σ c.sc.tbs ls (fun γ d => LocalReal
    (c.disp X S σ ls m (X.waitCtx c.pool m).Slot (fun _ => 0) m.dmem Stp) True W Q γ d) (X.waitCtx c.pool m).Slot _
    (fun _ => False) _ _ (fun short s => own short s ∨ Stp s) μ _ o m A.pre A.cellEq A.rtAt A.tls A.cells A.loc A.there A.room A.entry0 A.exited0
    hopen
    A.quiet (hC.ok hStp) fun short stk mem P => ⟨A.slots stk mem, ?_⟩).mono fun s hs => hs.imp hC.drain ?_
  · rw [← hwp]
    have A' := A.restop (hC.ok hStp short)
    exact @LocalJob.dispatch (Host.because short) _ _ _ _ _ _ _ _ (A'.entry stk mem) P (hJ o m E _ hslot short stk mem _ rfl (A'.entry stk mem) (A'.pool stk mem) P)
  rintro ⟨hpc', hi, ⟨j, -, hw⟩, γ, ⟨cs, gs, ls', h1, h2, -, -, h3, h4, h5, h6, -, h7⟩, hwk, hids⟩
  obtain ⟨a1, a2, a3, a4⟩ := hX.at_out hk hi hpc'
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c' hc => hQ c' _ _ (h2 c' hc).1
  rw [hgs] at h4
  have hrdi : reg m .rdi = c.pool := E.rdi
  -- the bytes that nobody writes
  have hWS : c.WaitSame S σ ls O m s.data.dmem := by
    intro q g1 g2 g3 g4 g5 g6 g7
    refine h7 q ?_
    rintro ((hx | hx | hx | hx) | (hx | hx | ⟨i, hi, hx⟩) | ⟨i, hi, hx⟩ | ⟨c', hc, hx⟩)
    · exact g4 hx
    · exact g5.1 (by rw [← hrdi]; exact hx)
    · exact g5.2 (by rw [← hrdi]; exact hx)
    · exact g6 (by rw [← hwp]; exact hx)
    · exact g1 hx
    · exact ProverAsm.Runtime.not_none_of_some g3 hx
    · exact g2 i hi (.inr hx)
    · exact g2 i hi (.inl hx)
    · exact g7 (hW c' q (h1.claimOf c' hc) hx)
  have hOP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ O q := fun q hq hx =>
    hO.pool q hx hq
  have hOS : ∀ q, scratchRet c.m0 c.S q → ¬ O q := fun q hq hx => hO.stack q hx hq
  -- the record at `drain`'s entry, with the dispatch lock taken, and at the end of the wait
  have Cm : c.Core O σ ls m.dmem := L.toCore.write E.mem.kept E.mem.same (fun q hq => by
    rcases hq with hq | hq
    · have hq := hp.fr_stk (hX.inWr hq)
      exact ⟨hp.stk_gone hq, (h.stack_off hp hq).2.2.1, fun hx => hp.entry.scr q hx hq,
        fun hT hx => (hp.pool_off (.inl (.inl ⟨hT, .inr (.inl hx)⟩))).1 hq, .inr (.inr (.inl hq))⟩
    · obtain ⟨p1, p2, p3, p4⟩ := hp.pool_quiet h.two hq
      exact ⟨p1, p2, p3, fun _ => p4, .inr (.inr (.inr (.inr (.inr ⟨h.two, .inl hq⟩))))⟩)
    -- nor a worker's `WORKER_ID`
    fun q hq ⟨i, h0, hi, hx⟩ => by
      have hP : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := .inr (.inl ⟨i, hi, .inr hx⟩)
      rcases hq with hq | hq
      · exact (hp.pool_off hP).1 (hp.fr_stk (hX.inWr hq))
      · exact (hp.entry.ready.2.2.1 h.two q (.inr ⟨i, h0, hi, hx⟩)).1 hq
  have Cs : c.Core O γ.rt ls' s.data.dmem := Cm.step (m := m) (m' := { m with dmem := s.data.dmem }) hp h3 h4 h5 h6
    (fun q hq => h7 q fun hx => hq (by
      rcases hx with (hx | hx | hx | hx) | hx | ⟨i, hi, hx⟩ | ⟨c', hc, hx⟩
      · exact .inr (.inr (.inl (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1))
      · rw [show reg (Disp.m (c.disp X S σ ls m (X.waitCtx c.pool m).Slot (fun _ => 0) m.dmem Stp)) .rdi = c.pool
          from hrdi] at hx
        exact .inr (.inr (.inr (.inr (.inr ⟨h.two, .inl (BarFix.sub hx (by decide) (by decide))⟩))))
      · rw [show reg (Disp.m (c.disp X S σ ls m (X.waitCtx c.pool m).Slot (fun _ => 0) m.dmem Stp)) .rdi = c.pool
          from hrdi] at hx
        exact .inr (.inr (.inr (.inr (.inr ⟨h.two, .inl (counts_pool hx)⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨h.two, .inr (Cm.lateFree (by rw [← hwp]; exact hx))⟩))))
      · exact .inr (.inr (.inr (.inl (Cm.gone hx))))
      · exact .inr (.inr (.inr (.inr (.inl (cell_region hi hx)))))
      · exact .inr (.inl (hW c' q (h1.claimOf c' hc) hx)))) (fun _ => by
      rw [← hwp]
      exact hwk) (by rw [← hwp]; exact hids)
  have frame : ∀ i, 8 ≤ i → i < 616 → s.data.dmem.get? (c.fr i) = m.dmem.get? (c.fr i) := fun i h8 hlt =>
    hWS.frame E h hX hp hS hOS h8 hlt
  -- the frame's words that the site does not write
  have fsame : ∀ i, 8 ≤ i → i < 616 → (∀ w ∈ X.wr, i < w.1 ∨ w.1 + w.2 ≤ i) →
      m.dmem.get? (c.fr i) = st.data.dmem.get? (c.fr i) := fun i h8 hlt hn => by
    have hin : InRange c.fbase 616 (c.fr i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hlt
    refine E.mem.same _ fun hx => hx.elim (fun ⟨w, hw, hx⟩ => ?_)
      fun hx => (h.stack_off hp (hp.fr_stk hin)).1 ⟨h.two, .inl hx⟩
    have h616 := (hX.wr w hw).2
    have hx : InRange (c.fbase + BitVec.ofNat 64 w.1) w.2 (c.fbase + BitVec.ofNat 64 i) := hx
    rw [po_in (hX.wr w hw).1 (by omega), po_add (by omega)] at hx
    have := hn w hw
    omega
  exact {
    pc := hpc'
    rsp := by rw [a1, E.rsp]
    df := a3
    pool := (a2 _ List.mem_cons_self).trans E.pool
    regs := fun r hr => (a2 r (List.mem_cons_of_mem _ hr)).trans (E.regs r hr)
    saves := fun y hy => (E.saves y hy).of_agree fun i hi => by
      have hl := hX.saves y hy
      rw [show c.fr y.1 + BitVec.ofNat 64 i = c.fr (y.1 + i) from po_off _ _ _]
      exact frame _ (by omega) (by omega)
    slots := fun y hy => by
      obtain ⟨h16, hn⟩ := hX.slots y hy
      refine (a4 y hy).trans (congrArg (BitVec.ofNat 64) ?_)
      rw [E.rsp, show c.fbase + 8#64 + BitVec.ofNat 64 y.1 = c.fr (8 + y.1) from po_off _ 8 _]
      refine (ProverAsm.Runtime.wordOf_congr fun i hi => ?_).symm
      have := fsame (8 + y.1 + i) (by omega) (by omega) fun w hw => by
        have := hn w hw
        omega
      rw [show c.fr (8 + y.1) + BitVec.ofNat 64 i = c.fr (8 + y.1 + i) from po_off _ _ _]
      exact this.symm
    env := E.env_wf h hp h6
    waitEnd := hWS.waitEnd E h hX hp hS hOP
    lockw := E.mem.lockw.of_agree fun i hi => by
      have hl := hX.lockO
      rw [show c.fbase + BitVec.ofNat 64 X.lockO + BitVec.ofNat 64 i = c.fr (X.lockO + i) from po_off _ _ _]
      exact frame _ (by omega) (by omega)
    frame := fun i h8 hlt hn => (frame i h8 hlt).trans (fsame i h8 hlt hn)
    claims := ⟨cs, h1, fun c' hc => ⟨_, (h2 c' hc).1⟩⟩
    mapped := fun q hq => Cs.kept q hq (gone_some hq)
    mem := Cs.mem
    task := fun hi => by
      have hP : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 c.it := fun ho hx =>
        hi.pool (.inl (.inl ⟨h.two, .inl (BarFix.sub hx ho (by decide))⟩))
      have hg := hi.gone
      refine (hWS _ (fun hx => hg (L.own _ hx)) (fun i hj hx => hx.elim (fun hx => hi.scr (cell_region hj hx))
        fun hx => hg (L.lines i hj _ hx)) (E.mem.kept _ (L.kept _ hg hi.some)) (fun hx =>
          hi.stack (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1) ⟨hP (by decide), fun hx => hx.elim (hP (by decide))
            (hP (by decide))⟩ (fun hx => ?_) fun hx => hO.task _ hx rfl).trans (E.mem.same _ fun hx => ?_)
      · rcases Call.Rec.lateFree_mem hp h.two (L.toCore.lateFree hx) with hx | hx
        · exact hi.pool (.inl (.inl hx))
        · exact hi.pool (late_pool h.two hx)
      · exact hx.elim (fun hx => hi.stack (hp.fr_stk (hX.inWr hx))) fun hx =>
          hi.pool (.inl (.inl ⟨h.two, .inl hx⟩))
    record := fun d hrel => ⟨_, _, {
      toCore := Cs.write hrel.kept (W := InRange c.pool poolBytes) hrel.far (fun q hq => by
        obtain ⟨p1, p2, p3, p4⟩ := hp.pool_quiet h.two hq
        exact ⟨p1, p2, p3, fun _ => p4, .inr (.inr (.inr (.inr (.inr ⟨h.two, .inl hq⟩))))⟩)
        -- a worker's `WORKER_ID` is late memory, off the pool
        fun q hq ⟨i, h0, hi, hx⟩ => (hp.entry.ready.2.2.1 h.two q (Or.inr ⟨i, h0, hi, hx⟩)).1 hq
      words := fun _ => hWS.words E h hX hp hS hOP ⟨j, hw⟩ hrel }⟩ }

end

end

#guard_axioms PoolSite.run

end ProverX64V3Clmul.Ntt.RowsDisp
