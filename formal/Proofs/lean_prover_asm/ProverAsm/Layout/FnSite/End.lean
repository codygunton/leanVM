module

public import ProverAsm.Layout.FnSite.Run
public import ProverX64V3Clmul.Runtime.Join
public import ProverAsm.Runtime.DispatchRt

/-!
# A dispatch inlined in a function: the whole site (x86-64)

`rel_core`: from the end of the wait (`WaitEnd`) the locks' release (`rel_run`) reaches the site's end, and the pool
is ready again there (`Way`).
`site_run`: the whole site, from the test of `POOL` to its end (`SiteEnd`), or to a stop of the job's claims. The
claims write no worker's `SCRATCH`
cell, so the workers' lines at the end are those of the start (`SiteEnd.lines`).
-/

namespace ProverAsm.Layout.FnSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Fragment (sub_toNat not_apart)

@[expose] public section

/-- The value of a register at the site's end, from the state `s` before the publication, the frame at `F`. -/
def RV.val (slots : List Nat) (s : MachineData) (F : BitVec 64) (r : Reg64) : RV → BitVec 64
  | .kept => reg s r
  | .wait j => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 (slots.getD j 0)) 8)
  | .rel o => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 o) 8)

/-- **The bytes of the pool and of its threads that a dispatch may write**: the `Pool`, the workers' array, what a
thread writes at any time. -/
def PoolW [Kraken.Labels] (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (tbs : Nat → BitVec 64) (q : BitVec 64) :
    Prop :=
  InRange pool poolBytes q ∨ InRange wp (workerBytes * T) q ∨ LateMem σ0 T tbs q

/-- **The site's end**, from the state `s` before the publication. -/
structure SiteEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S Sd : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (m0 : MachineData) (F : BitVec 64) (l : Nat → BitVec 64 × Nat) (σ : RtState)
        (job : Job)
    (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 → Prop) (s : MachineData) (σ1 : RtState)
    (l1 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = F
  df : st.data.df = false
  regs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.val C.slots s F p.1
  way : Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l1 σ1 st.data.dmem
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live
  lines : ∀ i < T, l1 i = l i
  own : ∀ q, σ1.own q → RtMem σ T l s.dmem q
  new : NewLiveIn σ σ1 T l l1 []
  threads : SameThreads σ σ1
  hole : ∀ q, InHole q → (s.dmem.get? q).isNone → (st.data.dmem.get? q).isNone
  kept : KeptOff (RtMem σ T l s.dmem) s.dmem st.data.dmem
  out : SameOutside s.dmem st.data.dmem fun q ↦ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < F.toNat) ∨
    PoolW σ0 T pool wp sc.tbs q ∨ RtMem σ T l s.dmem q ∨ Wr q ∨ FrW C F q
  ends : ∃ m m', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ1 l1 ∧ (∀ q, J q →
      m.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, J q → ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q) ∧ ∀ q, J q → st.data.dmem.get? q = m'.dmem.get? q

end

public section

theorem PoolW.net [Kraken.Labels] {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {tbs : Nat → BitVec 64}
    {d : DataMem} (hT : 2 ≤ T)
    {q : BitVec 64} (h : PoolW σ0 T pool wp tbs q) : BarFix.PoolNet σ0 T pool wp cell tbs d q := by
  rcases h with h | h | h
  · exact .inl ⟨hT, .inl h⟩
  · exact .inl ⟨hT, .inr (.inl h)⟩
  · exact lateMem_net hT h

/-- **A byte that a job can use, but no claim writes**, is at the end as before the publication. -/
theorem SiteEnd.same [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ σ1 : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
    {rs : List (BitVec 64 × Nat)} {m0 s : MachineData} {F : BitVec 64} {l l1 : Nat → BitVec 64 × Nat} {job : Job}
        {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} {Wr : BitVec 64 → Prop} {st : MachineState}
    (E : SiteEnd C k rt S Sd σ0 T pool wp cell sc rs m0 F l σ job J eff Wr s σ1 l1 st) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : JByte S σ0 T pool wp cell sc m0 F l σ s.dmem q) (hw : ¬ Wr q) (hf : ¬ FrW C F q) :
        st.data.dmem.get? q = s.dmem.get? q := E.out q (by
  rintro (hx | hx | (hx | hx | ⟨i, hi, hx⟩) | hx | hx)
  · exact hq.stack hx
  · exact hq.pool (hx.net hT)
  · exact hq.off.1 hx
  · rw [← Option.not_isSome, hq.mapped] at hx; cases hx
  · exact hq.off.2.2 i hi (.inr hx)
  · exact hw hx
  · exact hf hx)

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {entry : Int64} {m0 : MachineData} {F : BitVec 64} {l : Nat → BitVec 64 × Nat}
      {s : MachineData}
  {o st : MachineState}

/-- **From the wait's end to the site's end.** `hfree`: the blocks that the function may give back are no other live
blocks. -/
theorem rel_core (hC : C.Ok) (hp : Placed C.code k) (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F)
    (hT : 2 ≤ T)
    (W : Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l σ s.dmem)
    (hfree : ∀ b ∈ σ0.live, b ∉ rs → ∀ r ∈ rs, ∀ {q}, InRange b.1 b.2 q → ¬ InRange r.1 r.2 q)
    (O : AtOpen C k rt σ0 T pool wp cell sc rs m0 F l σ s o)
    {job : Job} {J : BitVec 64 → Prop} {R Wc : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
        {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hJ : JobAt C rt S Sd σ0 T pool wp cell sc m0 F l σ job J R Wc eff Wr stop s)
        {m : MachineData}
    (hq : WaitEnd C k rt T pool wp sc F l σ Sd job J eff s o.data.dmem m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ1 l1,
        SiteEnd C k rt S Sd σ0 T pool wp cell sc rs m0 F l σ job J eff Wr s σ1 l1 st') st := by
  obtain ⟨σ1, l1, hend⟩ := hq.ends
  obtain ⟨j, hwait⟩ := hq.waited
  have E := h.ok
  have hF : F.toNat + C.fsz ≤ 2 ^ 64 := h.top
  have hlow := h.low
  have hhigh := h.high
  have hSF := E.rt.1.1
  have h0 : 0 < C.fsz := Nat.lt_of_lt_of_le (Nat.succ_pos _) hC.env
  have hsc := fun q ↦ h.stk_iff (q := q)
  have stc := fun {q} hq ↦ h.readOnly hT (q := q) hq
  have npo := fun {q} (hq : ReadOnly cell (addrOf C.vt) q) ↦ (stc hq).2.1
  have L := O.since
  obtain ⟨hstk0, hpb0⟩ := W.bytes E hT
  have hd128 : drainFrame = 128 := rfl
  have hlv := W.live
  have PF := since_facts hT E L hlv
  have PP := E.ready.1.2.1 hT
  have hlo := E.ready.2.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hstk : ∀ q, scratchRet m0 S q → (o.data.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off l q := fun q hq ↦
    ProverX64V3Clmul.Trace.Append.Body.stack_since (md := o.data) E L hq
  have hpb : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ scratchRet m0 S q ∧ OffRt σ T sc.tbs sc.off l q ∧
      (o.data.dmem.get? q).isSome :=
    fun q hq ↦ by
      have := PF.shared q hq (E.poolBytes_mapped hT hq)
      exact ⟨this.2.1, this.1, this.2.2⟩
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnb2, hthr2⟩ := id hend.step
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl (.inl
      ⟨hT, .inl hq⟩)
  have hal : ∀ {q}, InRange wp (workerBytes * T) q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl
      (.inl ⟨hT, .inr (.inl hq)⟩)
  have hap : ∀ q, InRange pool poolBytes q → ¬ InRange wp (workerBytes * T) q := fun q h1 h2 ↦
    not_apart (show NoWrap pool poolBytes from hpnw) hanw h1 h2 PP.workers
  have pin : ∀ {c w : Nat} {q : BitVec 64}, c + w ≤ poolBytes → InRange (pool + BitVec.ofNat 64 c) w q →
      InRange pool poolBytes q :=
    fun h1 hq ↦ BarFix.sub hq h1 (by decide)
  -- No claim writes the pool or the frame.
  have wrP : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ Wr q := fun hb hw ↦ (hJ.wr _ hw).2.1 hb
  have wrF : ∀ {q}, InRange F C.fsz q → ¬ Wr q := fun hf hw ↦ (hJ.wr _ hw).2.2.2.2 hf
  -- What the view changes; what `drain` leaves.
  have hrm : ∀ q, RtMem σ T l m.dmem q ↔ RtMem σ T l o.data.dmem q := fun q ↦ by
    unfold RtMem
    rw [← Option.not_isSome, ← Option.not_isSome, hq.map]
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := sub_toNat (n := 8) (by omega)
  have hrow : ∀ {q}, InRange (F - 8#64) 8 q → F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat := fun {q} hq ↦ by
    rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
    omega
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ (F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat) →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ hq.view q fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact h2 (hrow hq)
    · exact h1 (Nat.lt_of_lt_of_le hq (by decide))
    · exact h1 (pin (by decide) hq)
  have hsm : ∀ q, scratch m (Sd + drainFrame) q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < F.toNat := fun q hs ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = F.toNat - 8 - (Sd + 128) := by
      rw [hq.rspm, sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hs
    omega
  have nrt : ∀ q, (o.data.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off l q → ¬ RtMem σ T l o.data.dmem q := by
    rintro q h1 h2 (h3 | h3 | ⟨i, hi, h3⟩)
    · exact h2.1 h3
    · rw [← Option.not_isSome, h1] at h3; cases h3
    · exact h2.2.2 i hi (.inr h3)
  have lateB : ∀ q, LateFree σ wp T sc.tbs q → BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q ∧
      ¬ InRange pool poolBytes q ∧
      (InRange wp (workerBytes * T) q ∨ LateMem σ0 T sc.tbs q) := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · have hq := lateMem_same L.threads hq
      exact ⟨lateMem_net hT hq, (hlo q hq).1, .inr hq⟩
    · have ha : InRange wp (workerBytes * T) q := by
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at h1
        bv_omega
      exact ⟨.inl ⟨hT, .inr (.inl ha)⟩, fun hin ↦ hap q hin ha, .inl ha⟩
  have hD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange pool poolBytes q ∨ ¬ (InRange
      (pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts pool q) →
      ¬ LateFree σ wp T sc.tbs q → ¬ RtMem σ T l o.data.dmem q → ¬ Wr q → st.data.dmem.get? q = m.dmem.get? q :=
          fun q h1 h2 h3 h4 h5 ↦
    hJ.loc hend hq.jview q (by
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
  have hsM : ∀ q, (o.data.dmem.get? q).isSome → ¬ RtMem σ T l o.data.dmem q → (st.data.dmem.get? q).isSome :=
      fun q h1 h2 ↦
    hend.saved.2 q (fun h3 ↦ h2 ((hrm q).1 h3)) (by rw [hq.map]; exact h1)
  -- The pool's words but its counts, and the frame.
  have hP2 : ∀ i < 640, 392 ≤ i → st.data.dmem.get? (pool + BitVec.ofNat 64 i) = o.data.dmem.get?
      (pool + BitVec.ofNat 64 i) := fun i hi h392 ↦ by
    have e : (pool + BitVec.ofNat 64 i).toNat = pool.toNat + i := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_ofLt hi
    obtain ⟨b2, b4, b5⟩ := hpb _ (hpl hin)
    have hnw : ∀ {c : Nat}, c + 8 ≤ 392 → ¬ InRange (pool + BitVec.ofNat 64 c) 8 (pool + BitVec.ofNat 64 i) :=
        fun hc hq ↦ by
      rw [in_iff (by omega) (by decide), e] at hq
      omega
    rw [hD _ (fun hs ↦ b2 ((hsc _).2 (by have := hsm _ hs; omega))) (.inr (by
        rintro (hq | hq | hq)
        · exact hnw (c := 128) (by decide) hq
        · exact hnw (c := 256) (by decide) hq
        · exact hnw (c := 384) (by decide) hq)) (fun hl ↦ (lateB _ hl).2.1 hin) (nrt _ b5 b4) (wrP (hpl hin))]
    refine hq.view _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact b2 ((hsc _).2 (by have := hrow hq; omega))
    · rw [Sym.inRange_iff (by omega), e] at hq; omega
    · exact hnw (c := 256) (by decide) hq
  have hP2w : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 640 → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hP2 _ (by omega) (by omega)
  -- A byte that no claim writes, off the pool, the threads and the stack.
  have hfix : ∀ q, ¬ InRange pool poolBytes q → ¬ LateFree σ wp T sc.tbs q → ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧
      q.toNat < F.toNat) →
      ¬ RtMem σ T l o.data.dmem q → ¬ Wr q → st.data.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    (hD q (fun hx ↦ h3 (hsm q hx)) (.inl h1) h2 h4 h5).trans (hkeep q h1 fun hx ↦ h3 (by omega))
  have hfrs : ∀ {q}, InRange F C.fsz q → scratchRet m0 S q := fun hq ↦ h.frame_stk hq
  have hfr : ∀ q, InRange F C.fsz q → st.data.dmem.get? q = o.data.dmem.get? q ∧ (st.data.dmem.get? q).isSome :=
      fun q hq ↦ by
    have hs := hfrs hq
    have hn := hstk q hs
    have hx := h.frame_iff.1 hq
    exact ⟨hfix q (fun hx ↦ (hpb q (hpl hx)).1 hs) (fun hx ↦ (hpb q (lateB q hx).1.bytes).1 hs) (by omega)
        (nrt q hn.1 hn.2) (wrF hq),
      hsM q hn.1 (nrt q hn.1 hn.2)⟩
  -- The statics that a dispatch reads.
  have hst2 : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
      st.data.dmem.get? q = m0.dmem.get? q ∧
      ¬ InRange pool poolBytes q := fun q hq ↦ by
    have hro : ReadOnly cell (addrOf C.vt) q := hq.imp_right fun hq ↦ .inr (.inr hq)
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr (by
      rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))))
    obtain ⟨b2, b4, b5⟩ := hpb q hb
    have np : ¬ InRange pool poolBytes q := fun hin ↦ npo hro ⟨hT, .inl hin⟩
    refine ⟨(hfix q np ?_ (fun hx ↦ b2 ((hsc q).2 (by omega))) (nrt q b5 b4) (wrP hb)).trans (O.fixed q hro), np⟩
    intro hl
    rcases (lateB q hl).2.2 with hl | hl
    · exact npo hro ⟨hT, .inr (.inl hl)⟩
    · have := (hlo q hl).2.2
      exact hq.elim this.1 this.2
  -- The release.
  have apart : ∀ {x y : BitVec 64} {u v : Nat}, 0 < u → 0 < v → (∀ q, InRange x u q → ¬ InRange y v q) → v ≤ 2 ^ 32 →
      Apart x u y v :=
    fun h1 h2 hx _ ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun i hi hin ↦ hx _ hin (inRange_ofLt hi)
  have hpM : Mapped st.data.dmem pool 640 := fun i hi ↦ by
    obtain ⟨-, b4, b5⟩ := hpb _ (hpl (show InRange pool poolBytes (pool + BitVec.ofNat 64 i) from inRange_ofLt hi))
    exact hsM _ b5 (nrt _ b5 b4)
  have hnp0 : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := E.ready.1.2.2.2.2.2.2.2.2
  have hgw : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 := hnp0.of_agree fun i hi ↦ (hst2 _ (.inr
      (inRange_ofLt hi))).1
  have fw : ∀ {c n i : Nat}, c + n ≤ C.fsz → i < n → InRange F C.fsz (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) :=
      fun h1 h2 ↦ by
    rw [add_ofNat_add]
    exact inRange_ofLt (by omega)
  refine (rel_run hC hp hq.pc hq.rsp hq.pR hq.lk hq.df (fun i hi ↦ (hfr _ (inRange_ofLt hi)).2) hF hpM hpnw
    h.panicNw
    (apart h0 (by decide) (fun q h1 h2 ↦ (hpb q (hpl h2)).1 (hfrs h1)) (by decide))
    (apart h0 (by decide) (fun q h1 h2 ↦ (hpb q (.inl (.inr (.inr (.inr (.inr h2)))))).1 (hfrs h1)) (by decide))
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hst2 q (.inr h2)).2 h1) (by decide))
    (fun c hc ↦ (O.pub.guard c hc).of_agree fun i hi ↦ (hfr _ (fw (hC.lslot c hc) hi)).1)
    ⟨hP2w (by decide) (by decide) O.pub.lock, hP2w (by decide) (by decide) O.mutex, hP2w (by decide)
        (by decide) O.payload, hgw⟩).mono fun st6 Z ↦ ?_
  -- At the end.
  have hR : ∀ q, ¬ InRange pool poolBytes q → st6.data.dmem.get? q = st.data.dmem.get? q := Z.off
  have hw6 : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 536 ∨ 540 ≤ c ∧ c + w ≤ 544 ∨ 548 ≤ c ∧ c + w ≤ 552 ∨ 560 ≤ c ∧
      c + w ≤ 640 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v → WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) w v :=
          fun {c w v} h1 h2 hw ↦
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
  have hclosed : WordAt st6.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 (entryClosed + j) :=
      hwait.1.of_agree fun i hi ↦ by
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
    refine hfix q np ?_ (fun hx ↦ b2 ((hsc q).2 (by omega))) (nrt q b5 b4) (wrP (hal ha))
    rintro (hl | ⟨i, h0, hi, hl⟩)
    · exact (hlo q (lateMem_same L.threads hl)).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl
      unfold workerBytes at h1
      bv_omega
  have hwkn : Woken T wp σ.thr o.data.dmem st6.data.dmem :=
    ((Woken.of_kept fun q hq ↦ hkeep q (fun hin ↦ hap q hin hq) fun hx ↦ (hpb q (hal hq)).1 ((hsc q).2
        (by omega))).trans hq.woken).trans
      (Woken.of_kept fun q hq ↦ hR q fun hin ↦ hap q hin hq)
  have hwords : ∀ i < 8, st6.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      o.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hw : poolWorkers = 576 := rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (Z.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hkZ : KeptOff (RtMem σ T l o.data.dmem) o.data.dmem st6.data.dmem := fun q h1 h2 ↦ Z.kept q (hsM q h2 h1)
  -- The workers' numbers: through the view (off the pool and the stack), the drain (`DrainEnd.ids`) and the release.
  have hwpm : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8 wp.toNat := by
    rw [hq.rdim]
    refine O.workers.of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (pool + BitVec.ofNat 64 (poolWorkers + i)).toNat = pool.toNat + (poolWorkers + i) :=
      toNat_add_ofNat _ _ (by unfold poolWorkers; omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 (poolWorkers + i)) :=
      inRange_ofLt (by unfold poolWorkers poolBytes; omega)
    refine hq.view _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact (hpb _ (hpl hin)).1 ((hsc _).2 (by have := hrow hq; omega))
    · rw [Sym.inRange_iff (by omega), e] at hq; unfold poolWorkers at hq; omega
    · rw [in_iff (by omega) (by decide), e] at hq; unfold poolWorkers at hq; omega
  have etb : ∀ i < T, σ.tls i = sc.tbs i := fun i hi ↦ by rw [L.threads.1]; exact (E.ready.1.2.2.2.1 i hi).2.2.2.2.1
  have hidB : ∀ q, IdMem T sc.tbs q → ¬ InRange pool poolBytes q ∧ ¬ scratchRet m0 S q :=
    fun q ⟨i, h0, hi, hx⟩ ↦ ⟨(hlo q (Or.inr ⟨i, h0, hi, hx⟩)).1, (hpb q (.inr (.inl ⟨i, hi, .inr hx⟩))).1⟩
  have hids6 : WorkerIdsSet T wp σ.tls o.data.dmem → WorkerIdsSet T wp σ.tls st6.data.dmem := fun h0 ↦
    have hm : WorkerIdsSet T wp sc.tbs m.dmem := (h0.congr_tbs etb).of_same
      (fun _ q hq ↦ hkeep q (fun hin ↦ hap q hin hq) fun hx ↦ (hpb q (hal hq)).1 ((hsc q).2 (by omega)))
      fun q hq ↦ hkeep q (hidB q hq).1 fun hx ↦ (hidB q hq).2 ((hsc q).2 (by omega))
    ((hend.ids wp hwpm hm).of_same (fun _ q hq ↦ hR q fun hin ↦ hap q hin hq) fun q hq ↦ hR q (hidB q hq).1).congr_tbs
      fun i hi ↦ (etb i hi).symm
  have lz : ∀ {rs : List (BitVec 64 × Nat)}, CallSince T pool wp rs σ l o.data.dmem σ1 l1 st6.data.dmem :=
    ⟨fun q hn hm ↦ hkZ q (fun hx ↦ hn (.inl hx)) hm, fun q hq ↦ .inl ((hrm q).1 (hown2 q hq)), fun w hw q hq ↦ .inl
        ((hrm q).1 (hnl2 w hw q hq)), hthr2,
      wordOf_congr hwords, fun i hi ho ↦ hwkn.started harr0 hi ho, hids6⟩
  have hpo : ∀ q, InRange pool poolBytes q → OffRt σ T sc.tbs sc.off l q ∧ (o.data.dmem.get? q).isSome := fun q hin ↦
      (hpb q (hpl hin)).2
  have hrt6 : RtAt rt σ1 st6.data.dmem := RtAt.of_same hrt2 Z.kept (W := InRange pool poolBytes) (fun q hq ↦ hR q hq)
    (fun q hq ho ↦ nrt q (hpo q hq).2 (hpo q hq).1 ((hrm q).1 (hown2 q ho)))
    fun x hx i hi hq ↦ (hpo _ hq).1.2.1 x hx i hi (BarFix.self _)
  have htls6 : TlsScratch σ1 T sc.tbs sc.off l1 st6.data.dmem :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside htls2 Z.kept (R := InRange pool poolBytes)
        (fun q hq ↦ hR q hq)
      fun i hi q hq hin ↦ (hpo q hin).1.2.2 i hi (.inl hq)
  -- What the runtime had at the opening, it had before the publication.
  have rl : ∀ {q}, RtMem σ T l m.dmem q → RtMem σ T l s.dmem q := fun {q} hx ↦ by
    rcases (hrm q).1 hx with hx | hx | hx
    · exact .inl hx
    · refine .inr (.inl ?_)
      cases hc : s.dmem.get? q with
      | none => rfl
      | some v =>
        have := O.pub.kept q (by rw [hc]; rfl)
        rw [← Option.not_isSome, this] at hx
        cases hx
    · exact .inr (.inr hx)
  have rl' : ∀ {q}, ¬ RtMem σ T l s.dmem q → ¬ RtMem σ T l o.data.dmem q := fun hn hx ↦ hn (rl ((hrm _).2 hx))
  have hFrW : ∀ {q}, FrW C F q → InRange F C.fsz q := fun hq ↦ frW_frame hC hq
  have hout : SameOutside s.dmem st6.data.dmem fun q ↦ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < F.toNat) ∨
      PoolW σ0 T pool wp sc.tbs q ∨ RtMem σ T l s.dmem q ∨ Wr q ∨ FrW C F q := fun q hn ↦ by
    have np : ¬ InRange pool poolBytes q := fun hx ↦ hn (.inr (.inl (.inl hx)))
    exact ((hR q np).trans (hfix q np (fun hx ↦ hn (.inr (.inl (.inr (lateB q hx).2.2)))) (fun hx ↦ hn (.inl hx))
        (rl' fun hx ↦ hn (.inr (.inr (.inl hx))))
      fun hx ↦ hn (.inr (.inr (.inr (.inl hx)))))).trans (O.keep q np fun hx ↦ hn (.inr (.inr (.inr (.inr hx)))))
  have hlines : ∀ i < T, l1 i = l i := fun i hi ↦ by
    -- A line is what its cell says, and the dispatch writes no cell.
    obtain ⟨t1, -, t3, t4, -⟩ := O.tls i hi
    obtain ⟨u1, -⟩ := htls6 i hi
    have hs6 : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
        st6.data.dmem.get? q = o.data.dmem.get? q := fun q hq ↦ by
      have hreg : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
      have npb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hb ↦
        (E.shared.2.2.2.1 q hb).2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
            List.mem_cons_self⟩), hq⟩
      have np : ¬ InRange pool poolBytes q := fun hx ↦ npb (hpl hx)
      refine (hR q np).trans (hfix q np (fun hx ↦ npb (lateB q hx).1.bytes) (fun hx ↦
          E.scr q hreg ((hsc q).2 (by omega))) ?_
        fun hw ↦ (hJ.byte q (hJ.wr q hw).1).1.off.2.2 i hi (.inl hq))
      rintro (hx | hx | ⟨w, hw, hx⟩)
      · exact (t4 q hq).1 hx
      · rw [← Option.not_isSome, BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq] at hx; cases hx
      · by_cases hiw : i = w
        · exact (t4 q hq).2 (hiw ▸ hx)
        · exact t3 w hw hiw q (.inl hq) (.inr hx)
    have word : ∀ {c x y : Nat}, c + 8 ≤ scratchCellBytes → WordAt st6.data.dmem (scratchCell
        (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 x →
        WordAt o.data.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 y → x = y := fun hc hx hy ↦
      hx.2.symm.trans ((hy.of_agree fun j hj ↦ hs6 _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_ofLt (by omega))).2)
    exact Prod.ext (BitVec.eq_of_toNat_eq (word (c := 16) (by decide) u1.2.2.1 t1.2.2.1)) (word (c := 8)
        (by decide) u1.2.1 t1.2.1)
  have way : Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l1 σ1 st6.data.dmem := {
    rt := hrt6
    live := fun b hb h1 h2 ↦ hlv2 b (hlv b hb h1 h2) fun i hi he ↦ by
      -- A line now was loose at the entry, so it is no other live block of it.
      have hbm := E.rt.2.2.1.2.2 b hb
      have h0 : InRange b.1 b.2 b.1 := by
        unfold InRange
        rw [BitVec.sub_self]
        exact hbm.2.2.2.2.1
      rcases O.since.lines i hi b.1 (he ▸ h0) with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
      · have := E.rt.2.2.1.1 b hb _ h0
        rw [BarFix.at_off] at this
        exact this hx
      · rw [← Option.not_isSome, BarFix.mapped hbm.1 h0] at hx; cases hx
      · have hpos : 0 < (sc.lines j).2 := Nat.pos_of_ne_zero fun hz ↦ by
          unfold lineBlock InRange at hx
          rw [hz] at hx
          exact absurd hx (Nat.not_lt_zero _)
        exact live_not_both E.rt.2.2.1 hb ((E.ready.1.2.2.2.1 j hj).2.1 hpos) (h1 j hj) h0 hx
      · exact hfree b hb h2 r hr h0 hx
    since := O.since.trans lz
    tls := htls6
    idle := fun _ ↦ hidle
    fixed := fun _ q hq ↦ by
      obtain ⟨hm, hnp, hns⟩ := stc hq
      have np : ¬ InRange pool poolBytes q := fun hx ↦ hnp ⟨hT, .inl hx⟩
      have nl : ¬ LateFree σ wp T sc.tbs q := fun hx ↦ by
        rcases (lateB q hx).2.2 with hx | hx
        · exact hnp ⟨hT, .inr (.inl hx)⟩
        · rcases hq with hq | hq | hq | hq
          · exact (hlo q hx).2.2.1 hq
          · exact ((E.ready.2.2.2.1 hT).2.2 q hq).2 hx
          · exact h.vtFree q hq (lateMem_net hT hx)
          · exact (hlo q hx).2.2.2 hq
      have nr : ¬ RtMem σ T l o.data.dmem q := by
        rcases hq with hq | hq | hq | hq
        · obtain ⟨-, b4, b5⟩ := hpb q (.inl (.inr (by
            rcases hq with hq | hq | hq
            · exact .inl hq
            · exact .inr (.inl hq)
            · exact .inr (.inr (.inl hq)))))
          exact nrt q b5 b4
        · exact nrt q (PF.ro q hq).2.2 (PF.ro q hq).1
        · obtain ⟨v1, v2, v3, v4⟩ := E.vt q hq
          obtain ⟨w1, w2, w3⟩ := PF.off q v3 v2 v1 v4
          rintro (hx | hx | ⟨i, hi, hx⟩)
          · exact w1 hx
          · rw [← Option.not_isSome, w3] at hx; cases hx
          · exact w2 i hi (.inr hx)
        · obtain ⟨-, b4, b5⟩ := hpb q (.inl (.inr (.inr (.inr (.inr hq)))))
          exact nrt q b5 b4
      have nw : ¬ Wr q := fun hw ↦ by
        obtain ⟨-, jp, j2, j3, -⟩ := hJ.wr q hw
        rcases hq with hq | hq | hq | hq
        · refine jp (.inl (.inr ?_))
          rcases hq with hq | hq | hq
          · exact .inl hq
          · exact .inr (.inl hq)
          · exact .inr (.inr (.inl hq))
        · exact j3 hq
        · exact j2 hq
        · exact jp (.inl (.inr (.inr (.inr (.inr hq)))))
      exact ((hR q np).trans (hfix q np nl (fun hx ↦ hns ((hsc q).2 (by omega))) nr nw)).trans (O.fixed q hq) }
  have wfr : ∀ {c : Nat}, c + 8 ≤ C.fsz → (∀ x ∈ C.frW, x.1 + x.2 ≤ c ∨ c + 8 ≤ x.1) → ∀ i < 8,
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
  have hhole : ∀ q, InHole q → (s.dmem.get? q).isNone → (st6.data.dmem.get? q).isNone := fun q hh hu ↦ by
    by_cases hx : (o.data.dmem.get? q).isNone
    · by_cases np : InRange pool poolBytes q
      · rw [← Option.not_isSome, (hpo q np).2] at hx; cases hx
      · rw [hR q np]
        exact hend.hole q hh (by rw [← Option.not_isSome, hq.map, Option.not_isSome]; exact hx)
    · -- The publication maps nothing: it writes the pool and the frame, which are data memory.
      exfalso
      refine hx ?_
      rw [O.keep q (fun hp' ↦ ?_) fun hf ↦ ?_]
      · exact hu
      · have := (hpb0 q (hpl hp')).2.2
        rw [← Option.not_isSome, this] at hu; cases hu
      · have := (hstk0 q (hfrs (hFrW hf))).1
        rw [← Option.not_isSome, this] at hu; cases hu
  refine ⟨σ1, l1, {
    pc := Z.pc
    rsp := Z.rsp
    df := Z.df
    way := way
    live := hlv2
    lines := hlines
    own := fun q hq ↦ rl (hown2 q hq)
    new := hend.new
    threads := hthr2
    hole := hhole
    kept := fun q hn hm ↦ hkZ q (rl' hn) (O.pub.kept q hm)
    out := hout
    regs := fun p hp' ↦ ?_
    ends := ⟨m, _, hend, hq.jview, fun q hj ↦ ?_, fun q hj ↦ hR q fun hx ↦ (hJ.byte q hj).1.pool
        (.inl ⟨hT, .inl hx⟩)⟩ }⟩
  · have hz := Z.regs p hp'
    obtain ⟨r, v⟩ := p
    cases v with
    | kept => exact hz.trans (hq.kept r hp')
    | wait j =>
      refine hz.trans ((hq.waits r j hp').trans (congrArg _ (wordOf_congr fun i hi ↦ ?_)))
      have hjl : j < C.slots.length := hC.waits _ hp' j List.mem_cons_self
      have hc : C.slots.getD j 0 ∈ C.slots := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        exact List.getElem_mem hjl
      have hin := fw (i := i) (hC.slots _ hc) hi
      have hx := h.frame_iff.1 hin
      rw [hkeep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin)) (by omega)]
      exact wfr (hC.slots _ hc) (fun x hx ↦ (hC.frW x hx).2 _ hc) i hi
    | rel c =>
      obtain ⟨h1, h2⟩ := hC.relW _ hp' c List.mem_cons_self
      refine hz.trans ?_
      show BitVec.ofNat 64 _ = BitVec.ofNat 64 _
      refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
      exact (hfr _ (fw h1 hi)).1.trans (wfr h1 h2 i hi)
  · have hb := (hJ.byte q hj).1
    rintro (hx | hx | hx | hx)
    · exact hb.stack (hsm q hx)
    · rw [hq.rdim] at hx
      refine hb.pool (.inl ⟨hT, .inl ?_⟩)
      rcases hx with hx | hx | hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
    · exact hb.pool (lateB q hx).1
    · exact nrt q (O.pub.kept q hb.mapped) hb.off ((hrm q).1 hx)

/-- **A whole site**, from the test of `POOL` to its end, or to a stop of the job's claims. -/
theorem site_run (hC : C.Ok) (hp : Placed C.code k) (h : Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F)
    (hT : 2 ≤ T) {s : MachineState}
    (W : Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l σ s.data.dmem)
    (hfree : ∀ b ∈ σ0.live, b ∉ rs → ∀ r ∈ rs, ∀ {q}, InRange b.1 b.2 q → ¬ InRange r.1 r.2 q)
    (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false)
    (henv : ∀ r ∈ C.envR.toList, reg s.data r = F + BitVec.ofNat 64 C.env) (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R Wc : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
        {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = entry)
    (hJ : JobAt C rt S Sd σ0 T pool wp cell sc m0 F l σ job J R Wc eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1,
        SiteEnd C k rt S Sd σ0 T pool wp cell sc rs m0 F l σ job J eff Wr s.data σ1 l1 st) s :=
  Eventually.bind (at_open hC hp h hT W hpc hrsp hdf henv) fun _ O ↦
    Eventually.bind (disp_run hC hp h hT W O hbud hst hent hJ) fun _ hq ↦ hq.elim (fun hs ↦ .done _ (.inl hs)) fun ⟨_,
        hq⟩ ↦
      (rel_core hC hp h hT W hfree O hJ hq).mono fun _ hx ↦ .inr hx

end

end

#guard_axioms ProverAsm.Layout.FnSite.site_run

end ProverAsm.Layout.FnSite
