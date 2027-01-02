module

public import ProverAsm.Layout.X64.Build.D1Site
public import ProverAsm.Layout.X64.Build.D1Rel
public import ProverAsm.Runtime.PoolCarry
public import ProverX64V3Clmul.Pool.GPowers.End
public import ProverX64V3Clmul.Runtime.HoleDispatch

/-!
# `g_powers`' dispatch (D1), whole: from its opening (259) to the end of the locks' release (339) (x86-64)

`d1_run`: `d1_dispatch`, then `rel_run`, and what they leave (`AtDone`), stated from the opening's state: `DispatchRt` with no block
freed, the hole left alone (`HoleKept`), memory as it was but for `DispatchMem` and the buffer, which holds the `n` powers; and
from the fragment's start `CallSince`, the live blocks and the buffer's block, which the next dispatch needs. The workers' lines are
the start's (`lines`: the claims write no `SCRATCH` cell), and `away` says which bytes the dispatch leaves.
`AtDone.rt_hole`: the same dispatch at `holeRt`.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Pool.GPowers (gWord gPowers_end)
open ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The end of the dispatch** (339): the machine at `st`, the opening's at `o`, the fragment's start at `m0`; the runtime was at `σ` at the start,
at `σ'` at the opening, and is at `σ1` with the workers' lines `lines1`. -/
structure AtDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (σ' : RtState) (base : BitVec 64) (n : Nat) (o st : MachineState) (σ1 : RtState) (lines1 : Nat → BitVec 64 × Nat) :
    Prop where
  pc : st.pc = Host.addrOf (k + 339)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = base
  r15 : reg st.data .r15 = base
  r14 : reg st.data .r14 = BitVec.ofNat 64 (wordOf o.data.dmem (rspOf m0 + BitVec.ofNat 64 192) 8)
  rbp : reg st.data .rbp = BitVec.ofNat 64 2305843009213693951
  rt : DispatchRt rt σ' σ1 pool wp cell T sc [] lines1 o.data st.data
  hole : HoleKept o.data st.data
  kept : KeptOff (RtMem σ' T sc.lines o.data.dmem) o.data.dmem st.data.dmem
  mem : SameOutside o.data.dmem st.data.dmem fun q ↦ DispatchMem S σ' pool wp T sc o.data q ∨ InRange base (8 * n) q
  words : ∀ j < n, WordAt st.data.dmem (base + BitVec.ofNat 64 (8 * j)) 8 (gWord j).toNat
  buf : n = 0 ∨ FreshK σ σ1 m0 (base, 8 * n) st.data
  since : CallSince T pool wp a.taken σ sc.lines m0.dmem σ1 lines1 st.data.dmem
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ1.live
  lines : ∀ i < T, lines1 i = sc.lines i
  away : ∀ q, (m0.dmem.get? q).isSome → ¬ Loose σ T sc.lines a.taken m0.dmem q → ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q →
    ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) S q → st.data.dmem.get? q = o.data.dmem.get? q

end

public section

/-- **The dispatch with the hole owned.** -/
theorem AtDone.rt_hole [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {m0 : MachineData} {σ' : RtState} {base : BitVec 64} {n : Nat} {o st : MachineState} {σ1 : RtState}
    {lines1 : Nat → BitVec 64 × Nat} (h : AtDone k rt S σ T pool wp cell sc a m0 σ' base n o st σ1 lines1) {d0 : DataMem}
    (hn : ∀ q, HoleFree d0 q → (o.data.dmem.get? q).isNone) :
    DispatchRt (holeRt rt d0) (withHole σ' d0) (withHole σ1 d0) pool wp cell T sc [] lines1 o.data st.data :=
  dispatchRt_hole h.rt hn h.hole

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {σ' : RtState} {base : BitVec 64} {n : Nat} {o st : MachineState}

/-- The buffer's block is none of the workers' lines. -/
theorem AtOpen.buf_ne (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) (ht : TlsScratch σ T sc.tbs sc.off sc.lines m0.dmem)
    (hf : FreshK σ σ' m0 (base, 8 * n) o.data) {i : Nat} (hi : i < T) : (base, 8 * n) ≠ lineBlock (sc.lines i) := fun he ↦ by
  have h0 := (h.rt.2.1.2.2 _ hf.1).2.2.2.2.1
  rw [he] at h0
  refine hf.2.1 (he ▸ (ht i hi).2.1 (Nat.pos_of_ne_zero fun hz ↦ ?_))
  simp only [lineBlock, hz, Nat.mul_zero] at h0
  exact absurd h0 (Nat.lt_irrefl _)

/-- `d1_run`'s second part from the entry `mE` that holds the frame: from the wait's end. -/
theorem rel_core (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ S) (hT : 2 ≤ T) {mE : MachineData}
    (E : EntryOk rt₀ (S + 2880) σ T pool wp cell sc a.taken (addrOf gPowersVtableLabel) mE)
    (ed : mE.dmem = m0.dmem) (hSF : S ≤ (rspOf m0).toNat) (hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64)
    (hsc : ∀ q, scratchRet mE (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888)
    (hgn : NoWrap (addrOf globalPanicCountLabel) 8)
    (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) {m : MachineData}
    (hq : Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ1 lines1, AtDone k rt S σ T pool wp cell sc a m0 σ' base n o st' σ1 lines1) st := by
  obtain ⟨⟨hrspm, hrdi, hvm, hW⟩, hpc, hrsp, hr13, hr15, hdf, hr14, ⟨j, hwait⟩, ⟨σ1, lines1, hend⟩, hwoken⟩ := hq
  have L : CallSince T pool wp a.taken σ sc.lines mE.dmem σ' sc.lines o.data.dmem := by rw [ed]; exact h.since
  have hd128 : drainFrame = 128 := rfl
  have PF := since_facts hT E L h.live
  have PP := E.ready.1.2.1 hT
  have hlo := E.ready.2.2.1 hT
  have ht0 : TlsScratch σ T sc.tbs sc.off sc.lines m0.dmem := by rw [← ed]; exact E.ready.1.2.2.2.1
  have hnp0 : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := by rw [← ed]; exact E.ready.1.2.2.2.2.2.2.2.2
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (h.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (h.rt.2.1.2.2 _ PF.live.2.1).2.1
  obtain ⟨hstk, hstk0, hpb⟩ := base_facts hT E ed h
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnb2, hthr2⟩ := id hend.step
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl (.inl ⟨hT, .inl hq⟩)
  have hal : ∀ {q}, InRange wp (workerBytes * T) q → PoolBytes σ T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl (.inl ⟨hT, .inr (.inl hq)⟩)
  have hap : ∀ q, InRange pool poolBytes q → ¬ InRange wp (workerBytes * T) q := fun q h1 h2 ↦
    Fragment.not_apart (show NoWrap pool poolBytes from hpnw) hanw h1 h2 PP.workers
  have pin : ∀ {c w : Nat} {q : BitVec 64}, c + w ≤ poolBytes → InRange (pool + BitVec.ofNat 64 c) w q → InRange pool poolBytes q :=
    fun h1 hq ↦ BarFix.sub hq h1 (by decide)
  -- What the view changes; what `drain` leaves.
  have hrm : ∀ q, RtMem σ' T sc.lines m.dmem q ↔ RtMem σ' T sc.lines o.data.dmem q := fun q ↦ by
    unfold RtMem
    rw [← Option.not_isSome, ← Option.not_isSome, hvm]
  have hF8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hrow : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q → (rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := fun {q} hq ↦ by
    rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
    omega
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ ((rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ hW q fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact h2 (hrow hq)
    · exact h1 (Nat.lt_of_lt_of_le hq (by decide))
    · exact h1 (pin (by decide) hq)
  have hsm : ∀ q, scratch m (Sd + drainFrame) q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := fun q hq ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = (rspOf m0).toNat - 8 - (Sd + 128) := by
      rw [hrspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratch at hq
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
    omega
  have hbuf : ∀ q, InRange base (8 * n) q → _ := fun q hq ↦ h.buf_byte ht0 hq
  have nb : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange base (8 * n) q := fun q h1 h2 hq ↦
    (hbuf q hq).1.elim h2 fun hu ↦ by rw [← Option.not_isSome, h1] at hu; cases hu
  have hbb : base.toNat + 8 * n < 2 ^ 64 := by
    rcases h.buf with h0 | hf
    · rw [h0]; exact base.isLt
    · exact (h.rt.2.1.2.2 _ hf.1).2.2.2.2.2
  have hcellB : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb := hpb (cell + BitVec.ofNat 64 i) (.inl (.inr (.inr (.inr (.inl (inRange_ofLt hi))))))
    exact nb _ hb.1 hb.2.2.1
  have nrt : ∀ q, (o.data.dmem.get? q).isSome → OffRt σ' T sc.tbs sc.off sc.lines q → ¬ RtMem σ' T sc.lines o.data.dmem q := by
    rintro q h1 h2 (h3 | h3 | ⟨i, hi, h3⟩)
    · exact h2.1 h3
    · rw [← Option.not_isSome, h1] at h3; cases h3
    · exact h2.2.2 i hi (.inr h3)
  have lateB : ∀ q, LateFree σ' wp T sc.tbs q → PoolBytes σ T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRange pool poolBytes q := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · have hq := lateMem_same L.threads hq
      exact ⟨lateMem_bytes hT hq, (hlo q hq).1⟩
    · have ha : InRange wp (workerBytes * T) q := by
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at h1
        bv_omega
      exact ⟨hal ha, fun hin ↦ hap q hin ha⟩
  have hD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ (InRange (pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts pool q) →
      ¬ LateFree σ' wp T sc.tbs q → ¬ RtMem σ' T sc.lines o.data.dmem q → _ := fun q h1 h2 h3 h4 ↦
    gPowers_end (cell := cell) gWord hbb hcellB hend (p := q) (by
      rw [hrdi, hrm]
      exact fun hx ↦ hx.elim h1 fun hx ↦ hx.elim h2 fun hx ↦ hx.elim h3 h4)
  have hsM : ∀ q, (o.data.dmem.get? q).isSome → ¬ RtMem σ' T sc.lines o.data.dmem q → (st.data.dmem.get? q).isSome := fun q h1 h2 ↦
    hend.saved.2 q (fun h3 ↦ h2 ((hrm q).1 h3)) (by rw [hvm]; exact h1)
  -- The pool's words but its counts, and the frame.
  have hP2 : ∀ i < 640, 392 ≤ i → st.data.dmem.get? (pool + BitVec.ofNat 64 i) = o.data.dmem.get? (pool + BitVec.ofNat 64 i) := fun i hi h392 ↦ by
    have e : (pool + BitVec.ofNat 64 i).toNat = pool.toNat + i := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_ofLt hi
    obtain ⟨b1, b2, b3, b4⟩ := hpb _ (hpl hin)
    have b5 := (PF.shared _ (by rw [ed]; exact hpl hin) (by rw [ed]; exact b1)).2.2
    have hnw : ∀ {c : Nat}, c + 8 ≤ 392 → ¬ InRange (pool + BitVec.ofNat 64 c) 8 (pool + BitVec.ofNat 64 i) := fun hc hq ↦ by
      rw [in_iff (by omega) (by decide), e] at hq
      omega
    rw [hD _ (fun hs ↦ b2 ((hsc _).2 (by have := hsm _ hs; omega))) (by
        rintro (hq | hq | hq)
        · exact hnw (c := 128) (by decide) hq
        · exact hnw (c := 256) (by decide) hq
        · exact hnw (c := 384) (by decide) hq) (fun hl ↦ (lateB _ hl).2 hin) (nrt _ b5 b4), ite_eq_right (nb _ b1 b3)]
    refine hW _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact b2 ((hsc _).2 (by have := hrow hq; omega))
    · rw [Sym.inRange_iff (by omega), e] at hq; omega
    · exact hnw (c := 256) (by decide) hq
  have hP2w : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 640 → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hP2 _ (by omega) (by omega)
  have hfr : ∀ q, (rspOf m0).toNat ≤ q.toNat → q.toNat < (rspOf m0).toNat + 2888 →
      st.data.dmem.get? q = o.data.dmem.get? q ∧ (st.data.dmem.get? q).isSome := fun q h1 h2 ↦ by
    have hs := (hsc q).2 ⟨by omega, h2⟩
    have hn := hstk q hs
    have npb : ∀ hb : PoolBytes σ T pool wp cell sc.tbs m0.dmem q, False := fun hb ↦ (hpb q hb).2.1 hs
    refine ⟨?_, hsM q hn.1 (nrt q hn.1 hn.2)⟩
    rw [hD q (fun hx ↦ by have := hsm q hx; omega) (by
        rintro (hq | hq | hq)
        · exact npb (hpl (pin (by decide) hq))
        · exact npb (hpl (pin (by decide) hq))
        · exact npb (hpl (pin (by decide) hq))) (fun hl ↦ npb (lateB q hl).1) (nrt q hn.1 hn.2), ite_eq_right (nb q (hstk0 q hs).1 (hstk0 q hs).2)]
    exact hkeep q (fun hin ↦ npb (hpl hin)) fun hx ↦ by omega
  -- The statics that a dispatch reads.
  have hst2 : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q = m0.dmem.get? q ∧
      ¬ InRange pool poolBytes q := fun q hq ↦ by
    have hb : PoolBytes σ T pool wp cell sc.tbs m0.dmem q := .inl (.inr (by
      rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))))
    obtain ⟨b1, b2, b3, b4⟩ := hpb q hb
    have b5 := (PF.shared q (by rw [ed]; exact hb) (by rw [ed]; exact b1)).2.2
    have npl : ∀ {x}, PoolMem pool wp T mE.dmem x → x = q → False := fun hm he ↦ by
      subst he
      exact hq.elim (PP.statics _ hm).1 (PP.statics _ hm).2
    have np : ¬ InRange pool poolBytes q := fun hin ↦ npl ⟨hT, .inl hin⟩ rfl
    have hno : o.data.dmem.get? q = m0.dmem.get? q := hq.elim (fun hq ↦ h.fixed q (.inl hq)) (h.panic q)
    refine ⟨?_, np⟩
    rw [hD q (fun hx ↦ b2 ((hsc q).2 (by have := hsm q hx; omega))) (by
        rintro (hq | hq | hq)
        · exact np (pin (by decide) hq)
        · exact np (pin (by decide) hq)
        · exact np (pin (by decide) hq)) ?_ (nrt q b5 b4), ite_eq_right (nb q b1 b3),
      hkeep q np fun hx ↦ b2 ((hsc q).2 (by omega)), hno]
    rintro (hl | ⟨i, -, hi, hl⟩)
    · have := (hlo q (lateMem_same L.threads hl)).2.2
      exact hq.elim this.1 this.2
    · refine npl ⟨hT, .inr (.inl ?_)⟩ rfl
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hl ⊢
      unfold workerBytes at h1
      bv_omega
  -- The release.
  have apart : ∀ {x y : BitVec 64} {u v : Nat}, 0 < u → 0 < v → (∀ q, InRange x u q → ¬ InRange y v q) → v ≤ 2 ^ 32 → Apart x u y v :=
    fun h1 h2 hx _ ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun i hi hin ↦ hx _ hin (inRange_ofLt hi)
  have hfs : ∀ {q}, InRange (rspOf m0) 2888 q → scratchRet mE (S + 2880) q := fun {q} hq ↦ by
    rw [Sym.inRange_iff hF] at hq
    exact (hsc q).2 (by omega)
  have hpM : Mapped st.data.dmem pool 640 := fun i hi ↦ by
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_ofLt hi
    obtain ⟨b1, -, -, b4⟩ := hpb _ (hpl hin)
    have b5 := (PF.shared _ (by rw [ed]; exact hpl hin) (by rw [ed]; exact b1)).2.2
    exact hsM _ b5 (nrt _ b5 b4)
  have hgw : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 := hnp0.of_agree fun i hi ↦ (hst2 _ (.inr (inRange_ofLt hi))).1
  refine (rel_run hp hpc hrsp hr13 hr15 hdf (fun i hi ↦ ?_) hF hpM hpnw hgn
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hpb q (hpl h2)).2.1 (hfs h1)) (by decide))
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hpb q (.inl (.inr (.inr (.inr (.inr h2)))))).2.1 (hfs h1)) (by decide))
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hst2 q (.inr h2)).2 h1) (by decide))
    (h.guard.of_agree fun i hi ↦ ?_)
    ⟨hP2w (by decide) (by decide) h.lock, hP2w (by decide) (by decide) h.mutex, hP2w (by decide) (by decide) h.payload, hgw⟩).mono fun st6 R ↦ ?_
  · have e : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
    exact (hfr _ (by omega) (by omega)).2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (rspOf m0 + BitVec.ofNat 64 (120 + i)).toNat = (rspOf m0).toNat + (120 + i) := toNat_add_ofNat _ _ (by omega)
    exact (hfr _ (by omega) (by omega)).1
  -- At 339.
  have hR : ∀ q, ¬ InRange pool poolBytes q → st6.data.dmem.get? q = st.data.dmem.get? q := R.off
  have hw6 : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 536 ∨ 540 ≤ c ∧ c + w ≤ 544 ∨ 548 ≤ c ∧ c + w ≤ 552 ∨ 560 ≤ c ∧ c + w ≤ 640 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v → WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (R.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hmut : WordAt st6.data.dmem (pool + BitVec.ofNat 64 548) 1 0 := hw6 (by decide) (by decide) (wordAt_zero_iff.mpr fun i hi ↦ by
    have := wordAt_zero_iff.mp h.mutex (4 + i) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rwa [show 548 + i = 544 + (4 + i) by omega])
  have j5 : ∀ {c : Nat}, WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) 4 0 → WordAt st6.data.dmem (pool + BitVec.ofNat 64 (c + 4)) 1 0 →
      WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) 5 0 := fun h1 h2 ↦
    WordAt.zero_append h1 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h2)
  have hclosed : WordAt st6.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 (entryClosed + j) := hwait.1.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact R.words _ (by unfold poolEntry; omega) (by unfold poolEntry; omega)
  have hidle : PoolIdle pool wp T st6.data.dmem :=
    ⟨j5 R.lock (hw6 (by decide) (by decide) h.poison), j5 R.mutex hmut, R.payload, ⟨_, Nat.le_add_right _ _, hclosed⟩,
      hw6 (by decide) (by decide) h.workers, hw6 (by decide) (by decide) h.len⟩
  -- The workers' array.
  have harr0 : ∀ q, InRange wp workerBytes q → st6.data.dmem.get? q = o.data.dmem.get? q := fun q hq ↦ by
    have ha : InRange wp (workerBytes * T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at this
      omega
    have np : ¬ InRange pool poolBytes q := fun hin ↦ hap q hin ha
    obtain ⟨b1, b2, b3, b4⟩ := hpb q (hal ha)
    have b5 := (PF.shared q (by rw [ed]; exact hal ha) (by rw [ed]; exact b1)).2.2
    rw [hR q np, hD q (fun hx ↦ b2 ((hsc q).2 (by have := hsm q hx; omega))) (by
        rintro (hq | hq | hq)
        · exact np (pin (by decide) hq)
        · exact np (pin (by decide) hq)
        · exact np (pin (by decide) hq)) ?_ (nrt q b5 b4), ite_eq_right (nb q b1 b3)]
    · exact hkeep q np fun hx ↦ b2 ((hsc q).2 (by omega))
    · rintro (hl | ⟨i, h0, hi, hl⟩)
      · exact (hlo q (lateMem_same L.threads hl)).2.1 ha
      · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq hl
        unfold workerBytes at h1
        bv_omega
  have hwkn : Woken T wp σ'.thr o.data.dmem st6.data.dmem :=
    ((Woken.of_kept fun q hq ↦ hkeep q (fun hin ↦ hap q hin hq) fun hx ↦ (hpb q (hal hq)).2.1 ((hsc q).2 (by omega))).trans hwoken).trans
      (Woken.of_kept fun q hq ↦ hR q fun hin ↦ hap q hin hq)
  have hwords : ∀ i < 8, st6.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      o.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hw : poolWorkers = 576 := rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (R.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hkZ : KeptOff (RtMem σ' T sc.lines o.data.dmem) o.data.dmem st6.data.dmem := fun q h1 h2 ↦ R.kept q (hsM q h2 h1)
  -- The workers' numbers: through the view (off the pool and the stack), the drain (`DrainEnd.ids`) and the release.
  have hwpm : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8 wp.toNat := by
    rw [hrdi]
    refine h.workers.of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (pool + BitVec.ofNat 64 (poolWorkers + i)).toNat = pool.toNat + (poolWorkers + i) :=
      toNat_add_ofNat _ _ (by unfold poolWorkers; omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 (poolWorkers + i)) :=
      inRange_ofLt (by unfold poolWorkers poolBytes; omega)
    refine hW _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact (hpb _ (hpl hin)).2.1 ((hsc _).2 (by have := hrow hq; omega))
    · rw [Sym.inRange_iff (by omega), e] at hq; unfold poolWorkers at hq; omega
    · rw [in_iff (by omega) (by decide), e] at hq; unfold poolWorkers at hq; omega
  have etb : ∀ i < T, σ'.tls i = sc.tbs i := fun i hi ↦ by rw [L.threads.1]; exact (ht0 i hi).2.2.2.2.1
  have hidB : ∀ q, IdMem T sc.tbs q → ¬ InRange pool poolBytes q ∧ ¬ scratchRet mE (S + 2880) q :=
    fun q ⟨i, h0, hi, hx⟩ ↦ ⟨(hlo q (Or.inr ⟨i, h0, hi, hx⟩)).1, (hpb q (.inr (.inl ⟨i, hi, .inr hx⟩))).2.1⟩
  have hids6 : WorkerIdsSet T wp σ'.tls o.data.dmem → WorkerIdsSet T wp σ'.tls st6.data.dmem := fun h0 ↦
    have hm : WorkerIdsSet T wp sc.tbs m.dmem := (h0.congr_tbs etb).of_same
      (fun _ q hq ↦ hkeep q (fun hin ↦ hap q hin hq) fun hx ↦ (hpb q (hal hq)).2.1 ((hsc q).2 (by omega)))
      fun q hq ↦ hkeep q (hidB q hq).1 fun hx ↦ (hidB q hq).2 ((hsc q).2 (by omega))
    ((hend.ids wp hwpm hm).of_same (fun _ q hq ↦ hR q fun hin ↦ hap q hin hq) fun q hq ↦ hR q (hidB q hq).1).congr_tbs
      fun i hi ↦ (etb i hi).symm
  have lz : ∀ {rs : List (BitVec 64 × Nat)}, CallSince T pool wp rs σ' sc.lines o.data.dmem σ1 lines1 st6.data.dmem :=
    ⟨fun q hn hm ↦ hkZ q (fun hx ↦ hn (.inl hx)) hm, fun q hq ↦ .inl ((hrm q).1 (hown2 q hq)), fun w hw q hq ↦ .inl ((hrm q).1 (hnl2 w hw q hq)), hthr2,
      wordOf_congr hwords, fun i hi ho ↦ hwkn.started harr0 hi ho, hids6⟩
  have L6 : CallSince T pool wp a.taken σ sc.lines mE.dmem σ1 lines1 st6.data.dmem := L.trans lz
  have hlv6 : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ1.live := fun b hb hne hn ↦ hlv2 b (h.live b hb hne hn) hne
  have hpo : ∀ q, InRange pool poolBytes q → OffRt σ' T sc.tbs sc.off sc.lines q ∧ (o.data.dmem.get? q).isSome := fun q hin ↦ by
    obtain ⟨b1, -, -, b4⟩ := hpb q (hpl hin)
    exact ⟨b4, (PF.shared q (by rw [ed]; exact hpl hin) (by rw [ed]; exact b1)).2.2⟩
  have hrt6 : RtAt rt σ1 st6.data.dmem := RtAt.of_same hrt2 R.kept (W := InRange pool poolBytes) (fun q hq ↦ hR q hq)
    (fun q hq ho ↦ nrt q (hpo q hq).2 (hpo q hq).1 ((hrm q).1 (hown2 q ho)))
    fun l hl i hi hq ↦ (hpo _ hq).1.2.1 l hl i hi (BarFix.self _)
  have htls6 : TlsScratch σ1 T sc.tbs sc.off lines1 st6.data.dmem :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside htls2 R.kept (R := InRange pool poolBytes) (fun q hq ↦ hR q hq)
      fun i hi q hq hin ↦ (hpo q hin).1.2.2 i hi (.inl hq)
  have hready : PoolReady σ1 T pool wp cell { sc with lines := lines1 } st6.data.dmem :=
    poolReady_of_since E (fun _ ↦ L6) L6.threads hlv6 htls6 (fun _ ↦ hidle) fun q hq _ ↦ by
      have hq' : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q := by
        rcases hq with hq | hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inl hq))
        · exact .inl (.inr (.inr hq))
        · exact .inr hq
      rw [ed, hR q (hst2 q hq').2]
      exact (hst2 q hq').1
  have hblk : ∀ {i : Nat}, i < T → lineBlock (sc.lines i) ∈ sc.blocks T := fun hi ↦ List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩
  have hsR : ∀ q, ¬ (scratch m (Sd + drainFrame) q ∨ InRange pool poolBytes q ∨ LateFree σ' wp T sc.tbs q ∨ RtMem σ' T sc.lines o.data.dmem q) →
      _ := fun q hn ↦ (hR q fun hx ↦ hn (.inr (.inl hx))).trans (hD q (fun hx ↦ hn (.inl hx)) (by
        rintro (hq | hq | hq)
        · exact hn (.inr (.inl (pin (by decide) hq)))
        · exact hn (.inr (.inl (pin (by decide) hq)))
        · exact hn (.inr (.inl (pin (by decide) hq)))) (fun hx ↦ hn (.inr (.inr (.inl hx)))) fun hx ↦ hn (.inr (.inr (.inr hx))))
  have hbn : ∀ q, InRange base (8 * n) q → ¬ (scratch m (Sd + drainFrame) q ∨ InRange pool poolBytes q ∨ LateFree σ' wp T sc.tbs q ∨
      RtMem σ' T sc.lines o.data.dmem q) := by
    rintro q hq (hx | hx | hx | hx)
    · have := hstk0 q ((hsc q).2 (by have := hsm q hx; omega))
      exact nb q this.1 this.2 hq
    · have := hpb q (hpl hx)
      exact nb q this.1 this.2.2.1 hq
    · have := hpb q (lateB q hx).1
      exact nb q this.1 this.2.2.1 hq
    · exact nrt q (hbuf q hq).2.1 (hbuf q hq).2.2 hx
  have haway : ∀ q, (m0.dmem.get? q).isSome → ¬ Loose σ T sc.lines a.taken m0.dmem q → ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q →
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) S q → st6.data.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 h4 ↦ by
    have hst : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) := fun hx ↦ h4 (by
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat hSF]; omega), Fragment.sub_toNat hSF]
      omega)
    rw [hsR q (by
      rintro (hx | hx | hx | hx)
      · exact hst (hsm q hx)
      · exact h3 (hpl hx)
      · exact h3 (lateB q hx).1
      · exact h2 (by rw [← ed]; exact L.loose (.inl hx))), ite_eq_right (nb q h1 fun ho ↦ h2 (.inl (.inl ho)))]
    exact hkeep q (fun hx ↦ h3 (hpl hx)) fun hx ↦ hst (by omega)
  refine ⟨σ1, lines1, R.pc, R.rsp, R.df, R.r13, R.r15, ?_, R.rbp, ⟨hrt6, fun b hb hnl _ ↦ hlv2 b hb fun i hi he ↦ hnl (he ▸ hblk hi), hready,
    fun q hq ↦ poolMem_thr (m := o.data) (rs := []) hT lz hq, fun i hi q hq ↦ .inl ((hrm q).1 (hnl2 i hi q hq)),
    fun b hb hn q hq ↦ .inl ((hrm q).1 (hnb2 b hb hn q hq)), fun q hq ↦ ?_, hthr2⟩, fun q hh hu ↦ ?_, hkZ, fun q hq ↦ ?_, fun j hj ↦ ?_, ?_,
    by rw [← ed]; exact L6, hlv6, fun i hi ↦ ?_, haway⟩
  · rw [R.r14, hr14]
    refine congrArg _ (wordOf_congr fun i hi ↦ hkeep _ (fun hin ↦ ?_) fun hx ↦ ?_)
    · have e : (rspOf m0 + BitVec.ofNat 64 192 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + 192 + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      exact (hpb _ (hpl hin)).2.1 ((hsc _).2 (by omega))
    · have e : (rspOf m0 + BitVec.ofNat 64 192 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + 192 + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · rcases (hrm q).1 (hown2 q hq) with hx | hx | ⟨i, hi, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (hblk hi), hx⟩)
  · have hu' : (m.dmem.get? q).isNone := by rw [← Option.not_isSome, hvm, Option.not_isSome]; exact hu
    rw [hR q fun hin ↦ ?_]
    · exact hend.hole q hh hu'
    · rw [← Option.not_isSome, (hpo q hin).2] at hu
      cases hu
  · have hnb : ¬ InRange base (8 * n) q := fun hx ↦ hq (.inr hx)
    have hn : ¬ (scratch m (Sd + drainFrame) q ∨ InRange pool poolBytes q ∨ LateFree σ' wp T sc.tbs q ∨ RtMem σ' T sc.lines o.data.dmem q) := by
      rintro (hx | hx | hx | hx) <;> refine hq (.inl ?_)
      · refine .inl ?_
        have e : (rspOf o.data - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by rw [h.rsp, Fragment.sub_toNat hSF]
        have := hsm q hx
        unfold scratch
        rw [Sym.inRange_iff (by rw [e]; omega), e]
        omega
      · exact .inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩))))
      · rcases hx with hx | ⟨i, -, hi, hx⟩
        · exact .inr (.inr (.inr (.inl (.inr ⟨hT, hx⟩))))
        · refine .inr (.inr (.inr (.inl (.inl ⟨hT, .inr (.inl ?_)⟩))))
          have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
          unfold NoWrap workerBytes at hanw
          unfold InRange workerBytes at hx ⊢
          unfold workerBytes at h1
          bv_omega
      · rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
    rw [hsR q hn, ite_eq_right hnb]
    refine hkeep q (fun hx ↦ hn (.inr (.inl hx))) fun hx ↦ hq (.inl (.inl ?_))
    have e : (rspOf o.data - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by rw [h.rsp, Fragment.sub_toNat hSF]
    unfold scratch
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  · refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hk : (base + BitVec.ofNat 64 (8 * j + i) - base).toNat = 8 * j + i := toNat_add_ofNat_sub _ (by omega)
    have hin : InRange base (8 * n) (base + BitVec.ofNat 64 (8 * j + i)) := by unfold InRange; rw [hk]; omega
    rw [hsR _ (hbn _ hin), ite_eq_left hin, gByte, hk]
    congr 2
    · congr 1; omega
    · omega
  · rcases h.buf with h0 | hf
    · exact .inl h0
    · refine .inr ⟨hlv2 _ hf.1 fun i hi ↦ h.buf_ne ht0 hf hi, hf.2.1, fun i hi ↦ ?_, hf.2.2.2.1, hf.2.2.2.2⟩
      have hin : InRange base (8 * n) (base + BitVec.ofNat 64 i) := inRange_ofNat hi (by omega)
      exact hkZ _ (nrt _ (hbuf _ hin).2.1 (hbuf _ hin).2.2) (hbuf _ hin).2.1
  · -- A line is what its cell says, and the dispatch writes no cell.
    obtain ⟨t1, -, t3, t4, -⟩ := h.tls i hi
    obtain ⟨u1, -⟩ := htls6 i hi
    have hsame : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → st6.data.dmem.get? q = o.data.dmem.get? q := fun q hq ↦ by
      have hreg : InRegions (sc.regions T) q :=
        ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
      have npb : ∀ hb : PoolBytes σ T pool wp cell sc.tbs m0.dmem q, False := fun hb ↦ by
        rw [← ed] at hb
        obtain ⟨r, hr, hin⟩ := hreg
        exact (E.shared.2.2.2.1 q hb).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
      have nst : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) := fun hx ↦ E.scr q hreg ((hsc q).2 (by omega))
      rw [hsR q (by
        rintro (hx | hx | hx | hx | hx | ⟨w, hw, hx⟩)
        · exact nst (hsm q hx)
        · exact npb (hpl hx)
        · exact npb (lateB q hx).1
        · exact (t4 q hq).1 hx
        · rw [← Option.not_isSome, BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq] at hx; cases hx
        · by_cases hiw : i = w
          · exact (t4 q hq).2 (hiw ▸ hx)
          · exact t3 w hw hiw q (.inl hq) (.inr hx)), ite_eq_right fun hx ↦ (hbuf q hx).2.2.2.2 i hi (.inl hq)]
      exact hkeep q (fun hx ↦ npb (hpl hx)) fun hx ↦ nst (by omega)
    have word : ∀ {c x y : Nat}, c + 8 ≤ scratchCellBytes → WordAt st6.data.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 x →
        WordAt o.data.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 y → x = y := fun hc hx hy ↦
      hx.2.symm.trans ((hy.of_agree fun j hj ↦ hsame _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_ofLt (by omega))).2)
    exact Prod.ext (BitVec.eq_of_toNat_eq (word (c := 16) (by decide) u1.2.2.1 t1.2.2.1)) (word (c := 8) (by decide) u1.2.1 t1.2.1)

/-- `GLOBAL_PANIC_COUNT`'s word does not wrap around. -/
theorem gpc_noWrap (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) :
    NoWrap (addrOf globalPanicCountLabel) 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := hpre
  exact hp.1.1

/-- **`g_powers`' dispatch, whole**: from the store that opens it (259) to the end of the locks' release (339). -/
theorem d1_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ T) (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 lines1, AtDone k rt S σ T pool wp cell sc a m0 σ' base n o st σ1 lines1) o := by
  refine Eventually.bind (d1_dispatch hp hpT hpre hd h40 hSd hbud hT h) fun st hq ↦ ?_
  have E := hpre.entryOk (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
  have ed := entryM_dmem m0
  have hsc : ∀ q, _ := fun q ↦ entry_scratch hpre (q := q)
  generalize entryM m0 = mE at E ed hsc
  have h1 := hpre.rtPre.1.1
  have h2 := hpre.frame.2.1
  have h3 := gpc_noWrap hpre
  clear hpre
  exact rel_core hp hSd hT E ed h1 h2 hsc h3 h hq

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D1.d1_run

end ProverAsm.Layout.X64.Build.D1
