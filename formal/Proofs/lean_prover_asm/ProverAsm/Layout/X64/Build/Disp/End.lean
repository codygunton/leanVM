module

public import ProverAsm.Layout.X64.Build.Disp.Site
public import ProverX64V3Clmul.Runtime.HoleDispatch

/-!
# A dispatch of the build, whatever its job: the whole site (x86-64)

`rel_core`: from the end of the wait (`WaitEnd`) the locks' release (`rel_run`) reaches the site's end, and `PastL`
holds there, at the lines that
the claims left. `site_run`: the whole site, from the test of `POOL` to its end (`SiteEnd`), or to a stop of the job's
claims.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout (WordsHole)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Runtime

@[expose] public section

/-- The value of a register at the site's end, from the state `s` before the publication, the frame at `F`. -/
def RV.val (slots : List Nat) (s : MachineData) (F : BitVec 64) (r : Reg64) : RV → BitVec 64
  | .kept => reg s r
  | .wait j => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 (slots.getD j 0)) 8)
  | .rel o => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 o) 8)

/-- **The site's end**, from the state `s` before the publication. -/
structure SiteEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat))
    (Ex : BitVec 64 → Prop)
    (σ : RtState) (Sd : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 →
    Prop) (s : MachineData)
    (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  regs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.val C.slots s (rspOf m0) p.1
  past : PastL rt S σ0 T pool wp cell sc a it m0 l1 fr Ex σ1 st.data
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live
  lines : (∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ Wr q) → ∀ i < T, l1 i = l i
  same : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ Wr q → ¬ FrW C (rspOf m0) q → st.data.dmem.get? q =
      s.dmem.get? q
  mapped : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → (st.data.dmem.get? q).isSome
  ends : ∃ m m', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ1 l1 ∧
      (∀ q, J q → m.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, J q → ¬ WordsHole Sd T σ l (LateFree σ wp T sc.tbs) m q) ∧ ∀ q, J q → st.data.dmem.get? q = m'.dmem.get? q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l l' : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}

/-- `PastL` reads the lines of the `T` workers only. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.congr_lines (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (he : ∀ i < T, l' i = l i) :
    PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr Ex σ d := by
  refine .of_parts h P.sub P.tab P.rt.1 P.live P.own (fun i hi q hq ↦ P.lines i hi q (by rwa [he i hi] at hq)) P.new
      P.threads P.hole P.kept
    (fun hT ↦ ?_) (fun i hi ↦ ?_) P.idle (fun q hq hm ↦ P.same q ?_) P.same
  · have L := P.since hT
    exact ⟨L.kept, L.own, fun i hi q hq ↦ L.lines i hi q (by rwa [he i hi] at hq), L.threads, L.workers, L.started⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.tls i hi
    rw [he i hi]
    refine ⟨t1, t2, fun j hj hne ↦ ?_, t4, t5, t6, t7⟩
    rw [he j hj]
    exact t3 j hj hne
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hf := pool_firm h hb hm
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)

/-- **No line now is a live block of the start** that is none of its lines and that the fragment has not given back. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.live_ne (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    {it : BitVec 64}
    (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live)
    (h1 : b ∉ sc.blocks T) (h2 : b ∉ fr) {i : Nat}
    (hi : i < T) : b ≠ lineBlock (l i) := fun he ↦ by
  obtain ⟨hla, hld, hlm⟩ := h.rtPre.2.2.1
  have hbm := hlm b hb
  have h0 : InRange b.1 b.2 b.1 := by
    unfold InRange
    rw [BitVec.sub_self]
    exact hbm.2.2.2.2.1
  rcases P.lines i hi b.1 (he ▸ h0) with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
  · have := hla b hb _ h0
    rw [BarFix.at_off] at this
    exact this hx
  · exact unm_none hx (BarFix.mapped hbm.1 h0)
  · exact live_not_both ⟨hla, hld, hlm⟩ hb ((lines0 h j hj).2.1 (line_pos hx)) (fun hbe ↦
      h1 (List.mem_map.2 ⟨j, List.mem_range.2 hj, hbe.symm⟩)) h0 hx
  · exact live_not_both ⟨hla, hld, hlm⟩ hb (taken_live h (P.sub r hr)) (fun hbe ↦ h2 (hbe ▸ hr)) h0 hx

end

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {s : MachineData}
  {o st : MachineState}

/-- **From the wait's end to the site's end.** -/
theorem rel_core (hC : C.Ok) (hp : Placed code k) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    (O : AtOpen C k rt S σ0 T pool wp cell sc a m0 l σ s o) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ S)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s)
    {m : MachineData}
    (hq : WaitEnd C k rt T pool wp sc (rspOf m0) l σ Sd job J eff s o.data.dmem m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J
      eff Wr s σ1 l1 st') st := by
  obtain ⟨σ1, l1, hend⟩ := hq.ends
  obtain ⟨j, hwait⟩ := hq.waited
  obtain ⟨mE, E, ed, hsc⟩ := entry_at h hv
  have hSF := h.rtPre.1.1
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have stc := fun {q} hq ↦ P.statics h (by omega) hT hv (q := q) hq
  have npo := fun {q} hq ↦ pool_off h (by omega) hT hv (q := q) hq
  have L : CallSince T pool wp a.taken σ0 sc.lines mE.dmem σ l o.data.dmem := by rw [ed]; exact O.since
  have hd128 : drainFrame = 128 := rfl
  have hlv := P.liveT
  have PF := since_facts hT E L hlv
  have PP := E.ready.1.2.1 hT
  have hlo := E.ready.2.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  obtain ⟨hstk, hpb⟩ := base_facts hT E ed O.since hlv
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnb2, hthr2⟩ := id hend.step
  have up : ∀ {q}, LooseF σ0 T sc fr m0 q → LooseA σ0 T sc a m0 q := loose_mono P.sub
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inl hq⟩)
  have hal : ∀ {q}, InRange wp (workerBytes * T) q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inr (.inl hq)⟩)
  have hap : ∀ q, InRange pool poolBytes q → ¬ InRange wp (workerBytes * T) q := fun q h1 h2 ↦
    Fragment.not_apart (show NoWrap pool poolBytes from hpnw) hanw h1 h2 PP.workers
  have pin : ∀ {c w : Nat} {q : BitVec 64}, c + w ≤ poolBytes → InRange (pool + BitVec.ofNat 64 c) w q →
      InRange pool poolBytes q :=
    fun h1 hq ↦ BarFix.sub hq h1 (by decide)
  -- No claim writes the pool or the frame.
  have wrP : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ Wr q := fun {q} hb hw ↦ (hJ.wr q hw).elim
    (fun hx ↦ (pool_firm h hb (pool_mapped h hT hb)).1 (up hx)) fun ⟨i, hi, hx⟩ ↦
      (pool_byte h hb).2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩
  have wrF : ∀ {q}, Fragment.InFrag m0 2888 q → ¬ Wr q := fun {q} hf hw ↦ (hJ.wr q hw).elim
    (fun hx ↦ (frame_firm h (by omega) (.inl hf)).2 (up hx)) fun ⟨i, hi, hx⟩ ↦ (cell_byte h hi hx).2.2.1 hf
  -- What the view changes; what `drain` leaves.
  have hrm : ∀ q, RtMem σ T l m.dmem q ↔ RtMem σ T l o.data.dmem q := fun q ↦ by
    unfold RtMem
    rw [← Option.not_isSome, ← Option.not_isSome, hq.map]
  have hF8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hrow : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q → (rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
      fun {q} hq ↦ by
    rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
    omega
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ ((rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ hq.view q fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact h2 (hrow hq)
    · exact h1 (Nat.lt_of_lt_of_le hq (by decide))
    · exact h1 (pin (by decide) hq)
  have hsm : ∀ q, scratch m (Sd + drainFrame) q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
      fun q hs ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = (rspOf m0).toNat - 8 - (Sd + 128) := by
      rw [hq.rspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hs
    omega
  have nrt : ∀ q, (o.data.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off l q → ¬ RtMem σ T l o.data.dmem q := by
    rintro q h1 h2 (h3 | h3 | ⟨i, hi, h3⟩)
    · exact h2.1 h3
    · rw [← Option.not_isSome, h1] at h3; cases h3
    · exact h2.2.2 i hi (.inr h3)
  have lateB : ∀ q, LateFree σ wp T sc.tbs q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRange pool poolBytes q
      ∧
      (InRange wp (workerBytes * T) q ∨ LateMem σ0 T sc.tbs q) := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · have hq := lateMem_same L.threads hq
      exact ⟨lateMem_bytes hT hq, (hlo q hq).1, .inr hq⟩
    · have ha : InRange wp (workerBytes * T) q := by
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at h1
        bv_omega
      exact ⟨hal ha, fun hin ↦ hap q hin ha, .inl ha⟩
  -- The same bytes as a job sees them.
  have hpn : ∀ {q}, InRange pool poolBytes q → BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl ⟨hT, .inl hq⟩
  have lateN : ∀ q, LateFree σ wp T sc.tbs q → BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q := fun q hq ↦ by
    rcases (lateB q hq).2.2 with h | h | ⟨i, -, hi, h⟩
    · exact .inl ⟨hT, .inr (.inl h)⟩
    · exact .inr (.inr (.inr ⟨hT, h⟩))
    · exact .inr (.inr (.inl ⟨i, hi, .inr h⟩))
  have hD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange pool poolBytes q ∨
      ¬ (InRange (pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts pool q) →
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
      q.toNat < (rspOf m0).toNat) →
      ¬ RtMem σ T l o.data.dmem q → ¬ Wr q → st.data.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    (hD q (fun hx ↦ h3 (hsm q hx)) (.inl h1) h2 h4 h5).trans (hkeep q h1 fun hx ↦ h3 (by omega))
  have hfrs : ∀ {q}, InRange (rspOf m0) 2888 q → scratchRet mE (S + 2880) q ∧ Fragment.InFrag m0 2888 q := fun {q} hq ↦
      by
    have := (frame_iff h).1 hq
    exact ⟨(hsc q).2 (by omega), h.frame.inFrag_iff.2 (by omega)⟩
  have hfr : ∀ q, InRange (rspOf m0) 2888 q → st.data.dmem.get? q = o.data.dmem.get? q ∧ (st.data.dmem.get? q).isSome :=
      fun q hq ↦ by
    obtain ⟨hs, hf⟩ := hfrs hq
    have hn := hstk q hs
    have hx := (frame_iff h).1 hq
    exact ⟨hfix q (fun hx ↦ (hpb q (hpl hx)).1 hs) (fun hx ↦ (hpb q (lateB q hx).1).1 hs) (by omega) (nrt q hn.1 hn.2)
        (wrF hf),
      hsM q hn.1 (nrt q hn.1 hn.2)⟩
  -- The statics that a dispatch reads.
  have hst2 : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q =
      m0.dmem.get? q ∧
      ¬ InRange pool poolBytes q := fun q hq ↦ by
    have hro : ReadOnly cell C.vt q := hq.imp_right fun hq ↦ .inr (.inr hq)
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
  have hnp0 : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := h.2.2.2.2.1.1.2.2.2.2.2.2.2.2
  have hgw : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 := hnp0.of_agree fun i hi ↦
      (hst2 _ (.inr (inRange_ofLt hi))).1
  have fw : ∀ {c n i : Nat}, c + n ≤ 2888 → i < n → InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 c +
      BitVec.ofNat 64 i) := fun h1 h2 ↦ by
    rw [add_ofNat_add]
    exact inR _ (by omega)
  refine (rel_run hC hp hq.pc hq.rsp hq.pR hq.lk hq.df (fun i hi ↦ (hfr _ (inR _ hi)).2) hF hpM hpnw
    (lab_ok h (by omega) (q := (globalPanicCountLabel, 82, 8)) (by decide)).1
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hpb q (hpl h2)).1 (hfrs h1).1) (by decide))
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hpb q (.inl (.inr (.inr (.inr (.inr h2)))))).1 (hfrs h1).1) (by
    decide))
    (apart (by decide) (by decide) (fun q h1 h2 ↦ (hst2 q (.inr h2)).2 h1) (by decide))
    (fun c hc ↦ (O.pub.guard c hc).of_agree fun i hi ↦ (hfr _ (fw (hC.lslot c hc) hi)).1)
    ⟨hP2w (by decide) (by decide) O.pub.lock, hP2w (by decide) (by decide) O.mutex, hP2w (by decide) (by decide)
        O.payload, hgw⟩).mono fun st6 Z ↦ ?_
  -- At the end.
  have hR : ∀ q, ¬ InRange pool poolBytes q → st6.data.dmem.get? q = st.data.dmem.get? q := Z.off
  have hw6 : ∀ {c w v : Nat}, 392 ≤ c → c + w ≤ 536 ∨ 540 ≤ c ∧ c + w ≤ 544 ∨ 548 ≤ c ∧ c + w ≤ 552 ∨ 560 ≤ c ∧
      c + w ≤ 640 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v → WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) w v :=
          fun {c w v} h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (Z.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hmut : WordAt st6.data.dmem (pool + BitVec.ofNat 64 548) 1 0 :=
      hw6 (by decide) (by decide) (wordAt_zero_iff.mpr fun i hi ↦ by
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
    ((Woken.of_kept fun q hq ↦ hkeep q (fun hin ↦ hap q hin hq) fun hx ↦ (hpb q (hal hq)).1
    ((hsc q).2 (by omega))).trans hq.woken).trans
      (Woken.of_kept fun q hq ↦ hR q fun hin ↦ hap q hin hq)
  have hwords : ∀ i < 8, st6.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      o.data.dmem.get? (pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hw : poolWorkers = 576 := rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (Z.words _ (by omega) (by omega)).trans (hP2 _ (by omega) (by omega))
  have hkZ : KeptOff (RtMem σ T l o.data.dmem) o.data.dmem st6.data.dmem := fun q h1 h2 ↦ Z.kept q (hsM q h2 h1)
  have lz : ∀ {rs : List (BitVec 64 × Nat)}, CallSince T pool wp rs σ l o.data.dmem σ1 l1 st6.data.dmem :=
    ⟨fun q hn hm ↦ hkZ q (fun hx ↦ hn (.inl hx)) hm, fun q hq ↦ .inl ((hrm q).1 (hown2 q hq)), fun w hw q hq ↦
        .inl ((hrm q).1 (hnl2 w hw q hq)), hthr2,
      wordOf_congr hwords, fun i hi ho ↦ hwkn.started harr0 hi ho⟩
  have hpo : ∀ q, InRange pool poolBytes q → OffRt σ T sc.tbs sc.off l q ∧ (o.data.dmem.get? q).isSome := fun q hin ↦
      (hpb q (hpl hin)).2
  have hrt6 : RtAt rt σ1 st6.data.dmem := RtAt.of_same hrt2 Z.kept (W := InRange pool poolBytes) (fun q hq ↦ hR q hq)
    (fun q hq ho ↦ nrt q (hpo q hq).2 (hpo q hq).1 ((hrm q).1 (hown2 q ho)))
    fun x hx i hi hq ↦ (hpo _ hq).1.2.1 x hx i hi (BarFix.self _)
  have htls6 : TlsScratch σ1 T sc.tbs sc.off l1 st6.data.dmem :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside htls2 Z.kept (R := InRange pool poolBytes) (fun q hq ↦
        hR q hq)
      fun i hi q hq hin ↦ (hpo q hin).1.2.2 i hi (.inl hq)
  -- What the runtime had at the opening is loose.
  have rl : ∀ {q}, RtMem σ T l m.dmem q → LooseF σ0 T sc fr m0 q := fun {q} hx ↦ by
    rcases (hrm q).1 hx with hx | hx | ⟨i, hi, hx⟩
    · exact P.own q hx
    · refine P.none ?_
      cases hc : s.dmem.get? q with
      | none => rfl
      | some v =>
        have := O.pub.kept q (by rw [hc]; rfl)
        rw [← Option.not_isSome, this] at hx
        cases hx
    · exact P.lines i hi q hx
  have rl' : ∀ {q}, ¬ LooseF σ0 T sc fr m0 q → ¬ RtMem σ T l o.data.dmem q := fun hn hx ↦ hn (rl ((hrm _).2 hx))
  have hFrW : ∀ {q}, FrW C (rspOf m0) q → InRange (rspOf m0) 2888 q := fun hq ↦ frW_frame hC hq
  -- A byte that a job can use, but no claim writes.
  have hsame : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ Wr q → ¬ FrW C (rspOf m0) q → st6.data.dmem.get? q =
      s.dmem.get? q := fun q hb h1 h2 ↦ by
    have np : ¬ InRange pool poolBytes q := fun hx ↦ hb.pool (hpn hx)
    exact ((hR q np).trans (hfix q np (fun hx ↦ hb.pool (lateN q hx)) hb.stack (nrt q (O.pub.kept q hb.mapped) hb.off)
        h1)).trans (O.keep q np h2)
  have past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l1 fr Ex σ1 st6.data := by
    refine .of_parts h P.sub P.tab hrt6 (fun b hb h1 h2 ↦ hlv2 b (P.live b hb h1 h2) fun i hi ↦ P.live_ne h hb h1 h2 hi)
        (fun q hq ↦ rl (hown2 q hq))
      (fun i hi q hq ↦ rl (hnl2 i hi q hq)) (fun b hb hn q hq ↦ ?_) ⟨hthr2.1.trans P.threads.1, hthr2.2.trans
          P.threads.2⟩ (fun q hh hu ↦ ?_)
      (fun q hn hm ↦ hkZ q (rl' hn) (O.pub.kept q (P.kept q hn hm))) (fun _ ↦ O.since.trans lz) htls6 (fun _ ↦ hidle)
          (fun q hq hm ↦ ?_) fun q hn ↦ ?_
    · by_cases hb1 : b ∈ σ.live
      · exact P.new b hb1 hn q hq
      · exact rl (hnb2 b hb hb1 q hq)
    · have h1 := P.hole q hh hu
      have np : ¬ InRange pool poolBytes q := fun hx ↦
          by rw [← Option.not_isSome, pool_mapped h hT (hpl hx)] at hu; cases hu
      have h2 : (o.data.dmem.get? q).isNone := by
        rw [O.keep q np fun hx ↦ ?_]
        · exact h1
        · have := (frame_firm h (by omega) (.inl (hfrs (hFrW hx)).2)).1
          rw [← Option.not_isSome, this] at hu
          cases hu
      rw [hR q np]
      exact hend.hole q hh (by rw [← Option.not_isSome, hq.map, Option.not_isSome]; exact h2)
    · have hq' : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q := by
        rcases hq with hq | hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inl hq))
        · exact .inl (.inr (.inr hq))
        · exact .inr hq
      rw [hR q (hst2 q hq').2]
      exact (hst2 q hq').1
    · have np : ¬ InRange pool poolBytes q := fun hx ↦ hn (.inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩))))))
      have nl : ¬ LooseF σ0 T sc fr m0 q := by
        rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
        · exact hn (.inl (.inr (.inl hx)))
        · exact hn (.inl (.inr (.inr (.inl hx))))
        · exact hn (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
        · exact hn (.inr (.inr (.inr (.inl hx))))
      refine ((hR q np).trans (hfix q np (fun hx ↦ ?_) (fun hx ↦ hn (.inl (.inl ?_))) (rl' nl) fun hw ↦ ?_)).trans
        ((O.keep q np fun hx ↦ hn (.inr (.inl (hfrs (hFrW hx)).2))).trans (P.same q hn))
      · rcases (lateB q hx).2.2 with hx | hx
        · exact hn (.inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inr (.inl hx)⟩))))))
        · exact hn (.inl (.inr (.inr (.inr (.inl (.inr ⟨hT, hx⟩))))))
      · unfold scratch
        rw [Sym.inRange_iff (by rw [Fragment.sub_toNat hSF]; omega), Fragment.sub_toNat hSF]
        omega
      · rcases hJ.wr q hw with hx | ⟨i, hi, hx⟩
        · exact nl hx
        · exact hn (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))))
  have wfr : ∀ {c : Nat}, c + 8 ≤ 2888 → (∀ x ∈ C.frW, x.1 + x.2 ≤ c ∨ c + 8 ≤ x.1) → ∀ i < 8,
      o.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) = s.dmem.get? (rspOf m0 + BitVec.ofNat 64 c +
          BitVec.ofNat 64 i) := fun {c} h1 h2 i hi ↦ by
    have hin := fw (i := i) h1 hi
    refine O.keep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin).1) fun ⟨x, hx, hy⟩ ↦ ?_
    have h3 := h2 x hx
    have h4 := (hC.frW x hx).1
    have h5 : 0 < x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hy
      exact absurd hy (Nat.not_lt_zero _)
    have e : (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + (c + i) := by
      rw [add_ofNat_add]; exact toNat_add_ofNat _ _ (by omega)
    have e' : (rspOf m0 + BitVec.ofNat 64 x.1).toNat = (rspOf m0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [Sym.inRange_iff (by rw [e']; omega), e, e'] at hy
    omega
  refine ⟨σ1, l1, {
    pc := Z.pc
    rsp := Z.rsp
    df := Z.df
    regs := fun p hp' ↦ ?_
    past := past
    live := hlv2
    lines := fun hnw i hi ↦ ?_
    same := hsame
    mapped := fun q hb ↦ hkZ q (nrt q (O.pub.kept q hb.mapped) hb.off) (O.pub.kept q hb.mapped)
    ends := ⟨m, _, hend, hq.jview, fun q hj ↦ ?_, fun q hj ↦ hR q fun hx ↦ (hJ.byte q hj).1.pool (hpn hx)⟩ }⟩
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
      have hx := (frame_iff h).1 hin
      rw [hkeep _ (fun hx ↦ (hpb _ (hpl hx)).1 (hfrs hin).1) (by omega)]
      exact wfr (hC.slots _ hc) (fun x hx ↦ (hC.frW x hx).2 _ hc) i hi
    | rel c =>
      obtain ⟨h1, h2⟩ := hC.relW _ hp' c List.mem_cons_self
      refine hz.trans ?_
      show BitVec.ofNat 64 _ = BitVec.ofNat 64 _
      refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
      exact (hfr _ (fw h1 hi)).1.trans (wfr h1 h2 i hi)
  · -- A line is what its cell says, and the dispatch writes no cell.
    obtain ⟨t1, -, t3, t4, -⟩ := O.tls i hi
    obtain ⟨u1, -⟩ := htls6 i hi
    have hs6 : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → st6.data.dmem.get? q = o.data.dmem.get?
        q := fun q hq ↦ by
      have hreg : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
      have npb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hb ↦ (pool_byte h hb).2.2.2.2.2.1 hreg
      have np : ¬ InRange pool poolBytes q := fun hx ↦ npb (hpl hx)
      refine (hR q np).trans (hfix q np (fun hx ↦ npb (lateB q hx).1) (fun hx ↦ E.scr q hreg ((hsc q).2 (by omega))) ?_
          (hnw i hi q hq))
      rintro (hx | hx | ⟨w, hw, hx⟩)
      · exact (t4 q hq).1 hx
      · rw [← Option.not_isSome, BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq] at hx; cases hx
      · by_cases hiw : i = w
        · exact (t4 q hq).2 (hiw ▸ hx)
        · exact t3 w hw hiw q (.inl hq) (.inr hx)
    have word : ∀ {c x y : Nat}, c + 8 ≤ scratchCellBytes → WordAt st6.data.dmem (scratchCell (sc.tbs i) sc.off +
        BitVec.ofNat 64 c) 8 x →
        WordAt o.data.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 y → x = y := fun hc hx hy ↦
      hx.2.symm.trans ((hy.of_agree fun j hj ↦ hs6 _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_ofLt (by omega))).2)
    exact Prod.ext (BitVec.eq_of_toNat_eq (word (c := 16) (by decide) u1.2.2.1 t1.2.2.1)) (word (c := 8) (by decide)
        u1.2.1 t1.2.1)
  · have hb := (hJ.byte q hj).1
    rintro (hx | hx | hx | hx)
    · exact hb.stack (hsm q hx)
    · rw [hq.rdim] at hx
      refine hb.pool (hpn ?_)
      rcases hx with hx | hx | hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
      · exact pin (by decide) hx
    · exact hb.pool (lateN q hx)
    · exact nrt q (O.pub.kept q hb.mapped) hb.off ((hrm q).1 hx)

/-- **A whole site**, from the test of `POOL` to its end, or to a stop of the job's claims. -/
theorem site_run (hC : C.Ok) (hp : Placed code k) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      Sd job J eff Wr s.data σ1 l1 st) s :=
  Eventually.bind (at_open hC hp h (by omega) hT hv P hpc hrsp hdf) fun _ O ↦
    Eventually.bind (disp_run hC hp h hT hv P O hSd hbud hst hent hJ) fun _ hq ↦ hq.elim (fun hs ↦ .done _ (.inl hs))
        fun ⟨_, hq⟩ ↦
      (rel_core hC hp h hT hv P O hSd hJ hq).mono fun _ hx ↦ .inr hx

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site_run

end ProverAsm.Layout.X64.Build.Disp
