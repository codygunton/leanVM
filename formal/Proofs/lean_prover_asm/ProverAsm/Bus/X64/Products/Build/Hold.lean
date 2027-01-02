module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Want
import ProverAsm.Bus.X64.Products.Kit.WalkRo
public import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A stretch whose code uses R13, and that leaves the caller's regions alone

`Hold`: what a stretch of the levels' loop keeps since the memory `d0`: the cut's facts with the blocks `own`; RBP; the frame but for the ranges `L`; the bytes of the blocks `hold`; the bytes of the regions that the body may write.
It is `Path` without R13 and without the transcript, which the last of these gives at the end (`Hold.transcript`).

- `Hold.walk`: a walk by its wants. `Hold.malloc`, `Hold.free`, `Hold.pure`: a call.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **What a stretch keeps since `d0`.** -/
structure Hold [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw W : List (BitVec 64 × Nat)) (m0 : MachineData)
    (L : List (Nat × Nat)) (hold : List (BitVec 64 × Nat)) (d0 : DataMem) (lines : Nat → BitVec 64 × Nat) (f : Nat) (own : List (BitVec 64 × Nat)) (σ' : RtState) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m
  rbp : reg m .rbp = rspOf m0 - 8#64
  frame : FrSame m0 L d0 m.dmem
  sub : ∀ b ∈ hold, b ∈ own
  same : OwnSame hold d0 m.dmem
  written : ∀ q, InRegions rw q → m.dmem.get? q = d0.get? q

/-- The leaves that the proof goes on from leave RBP alone and write the ranges `L` of the frame. -/
def staysB (L : List (Nat × Nat)) (ws : List Want) : Bool := ws.all fun w ↦ w.dead || ((w.regs.any fun p ↦ decide (p.1 = .rbp) && decide (p.2 = .reg .rbp)) && within w.wr L)

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {d0 : DataMem} {lines : Nat → BitVec 64 × Nat} {f n : Nat} {own own' : List (BitVec 64 × Nat)}
  {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc blocks rw W m0 L
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- The stretch starts. -/
theorem Hold.start {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (hb : reg m .rbp = rspOf m0 - 8#64) (hs : ∀ b ∈ hold, b ∈ own) : Hold' hold m.dmem lines f own σ' m :=
  ⟨hk, hb, fun _ _ _ ↦ rfl, hs, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The blocks in another order. -/
theorem Hold.perm {m : MachineData} (P : Hold' hold d0 lines f own σ' m) (h : own'.Perm own) : Hold' hold d0 lines f own' σ' m :=
  ⟨P.kept.perm h, P.rbp, P.frame, fun b hb ↦ h.mem_iff.mpr (P.sub b hb), P.same, P.written⟩

/-- **The transcript at the end of a stretch** that held the proof's block. -/
theorem Hold.transcript (H : Home') {ps : BitVec 64} {t : PsArgs} (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) {m : MachineData} (P : Hold' hold d0 lines f own σ' m) {σ1 : RtState} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
    (hT : TranscriptIn σ1 d0 ps t sp bytes pv) (hp : ∀ b ∈ pv.block 1, b ∈ hold) : TranscriptIn σ' m.dmem ps t sp bytes pv := by
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep hT (fun q ⟨r, hr, hq⟩ ↦ ?_) fun c hc ↦ (ps_split hc).elim (fun hc ↦ P.kept.own.live c (P.sub c (hp c hc))) fun hc ↦ open_live H hps hop P.kept c hc
  rcases ps_blocks hps hr with hr | hr
  · exact P.written q ⟨r, hr, hq⟩
  · exact P.same r (hp r hr) q hq

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1000000 in
/-- **A walk of the stretch, by its wants**, from a well-formed environment: the registers `xs` besides RSP, the frame's words `fs`, the other words `ms`, the vectors. It may write the block `c`, which the stretch does not hold. -/
theorem Hold.walk_wf (P : Hold' hold d0 lines (depth m0) own σ' st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true ∧ staysB L ws = true) {xs : List (Reg64 × Sym)} {fs : List (Nat × Sym)} {ms : List Write} {bs : List (Nat × Nat)} {bd : List (Sym × Nat)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: xs ∧ A.words = (fs.map fun x ↦ fw x.1 x.2) ++ ms ∧ A.bounds = frameBounds bs ++ bd ∧ boundsOk bs = true) (hrs : A.regions g = frameReg m0 :: rs)
    (hwf : (A.envAt k g st.data).WFRo) (hpc : st.pc = Host.addrOf (k + A.i))
    (hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) xs) (hf : AllOf (fun x : Nat × Sym ↦ WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k g st.data)).toNat) fs)
    (hm : ∀ w ∈ ms, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hl : AllOf (fun p : Label × Nat ↦ (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ bd, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    {c : BitVec 64 × Nat} (hc : (ws.all fun w ↦ w.wrR.isEmpty) = true ∨ c ∈ own ∧ c ∉ hold)
    (hown : ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ∀ q, InRange b n q → InRange c.1 c.2 q) (hs : Reaches s0 st)
    (cont : AllOf (fun w ↦ ∀ st', Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines own A g k st.data w st' → Reaches s0 st' →
      (w.dead = false → Hold' hold d0 lines (if w.call then depth m0 + 8 else depth m0) own σ' st'.data ∧
        ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') ws) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have hc' : ∀ w ∈ ws, w.wrR ≠ [] → c ∈ own ∧ c ∉ hold := fun w hw' hne ↦ hc.resolve_left fun h ↦ hne (List.isEmpty_iff.mp (List.all_eq_true.mp h w hw'))
  refine want_walk_wf H P.kept hpl hw.1 hrs hwf hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ mem_of_allOf hl hp') (fun p hp' ↦ mem_of_allOf hal hp') hv (fun p hp' ↦ ?_)
    (fun w hw' p hp' b n hb q hq ↦ .inr ⟨c, (hc' w hw' (List.ne_nil_of_mem hp')).1, hown w hw' p hp' b n hb q hq⟩) hs (allOf_of_forall fun w hw' st' G hs' ↦ mem_of_allOf cont hw' st' G hs' fun hd ↦ ?_)
  · rw [a1] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact mem_of_allOf hx hp'
  · rw [a2] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hw'
      exact frame_in H hrs (.of (mem_of_allOf hf hx') rfl)
    · exact hm _ hw'
  · rw [a3] at hp'
    exact (List.mem_append.mp hp').elim (bounds_ok H hrs a4 p) (hbd p)
  obtain ⟨k1, f1, q1, r1, -, -⟩ := G.live hd
  have h1 := List.all_eq_true.mp hw.2 w hw'
  rw [hd, Bool.false_or, Bool.and_eq_true] at h1
  have kr : reg st'.data .rbp = reg st.data .rbp := by
    obtain ⟨p, hp', e⟩ := List.any_eq_true.mp h1.1
    obtain ⟨e1, e2⟩ := Bool.and_eq_true _ _ ▸ e
    have := mem_of_allOf r1 hp'
    rw [of_decide_eq_true e1, of_decide_eq_true e2] at this
    exact this
  have s1 : ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h2 h3 ↦ q1 q h2 fun p hp' b n hb' hx ↦ by
    have hfit := walkOk_fits hw.1 w hw' p hp' b n hb'
    have hnw : NoWrap b n := hwf.noWrap _ _ _ hb'
    exact h3 (List.ne_nil_of_mem hp') (hown w hw' p hp' b n hb' q ((inRange_iff hnw).mpr (by omega)))
  refine ⟨⟨k1, kr.trans P.rbp, P.frame.into f1 h1.2, P.sub, P.same.trans fun b hb q hq ↦ s1 q (P.kept.own_stk H (P.sub b hb) hq) fun hne hx ↦ (hc' w hw' hne).2 (own_eq P.kept (P.sub b hb) (hc' w hw' hne).1 hq hx ▸ hb),
    fun q hq ↦ (s1 q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hne hx ↦ P.kept.own_rw H (hc' w hw' hne).1 hx hq).trans (P.written q hq)⟩, s1⟩

/-- `Hold.walk_wf` where the regions are apart. -/
theorem Hold.walk (P : Hold' hold d0 lines (depth m0) own σ' st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true ∧ staysB L ws = true) {xs : List (Reg64 × Sym)} {fs : List (Nat × Sym)} {ms : List Write} {bs : List (Nat × Nat)} {bd : List (Sym × Nat)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: xs ∧ A.words = (fs.map fun x ↦ fw x.1 x.2) ++ ms ∧ A.bounds = frameBounds bs ++ bd ∧ boundsOk bs = true) (hrs : A.regions g = frameReg m0 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) xs) (hf : AllOf (fun x : Nat × Sym ↦ WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k g st.data)).toNat) fs)
    (hm : ∀ w ∈ ms, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hl : AllOf (fun p : Label × Nat ↦ (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ bd, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    {c : BitVec 64 × Nat} (hc : (ws.all fun w ↦ w.wrR.isEmpty) = true ∨ c ∈ own ∧ c ∉ hold)
    (hown : ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ∀ q, InRange b n q → InRange c.1 c.2 q) (hs : Reaches s0 st)
    (cont : AllOf (fun w ↦ ∀ st', Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines own A g k st.data w st' → Reaches s0 st' →
      (w.dead = false → Hold' hold d0 lines (if w.call then depth m0 + 8 else depth m0) own σ' st'.data ∧
        ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') ws) :
    Eventually (step1 Host.exe) R st :=
  P.walk_wf H hpl hw hA hrs (tmpl_wf H P.kept hrs hr hp) hpc hx hf hm hl hal hv hbd hc hown hs cont

omit H in
/-- **A call of the stretch.** -/
theorem Hold.after {σ'' : RtState} {lines' : Nat → BitVec 64 × Nat} {st1 st2 : MachineState} {l : Label} {L1 : List (Nat × Nat)} {kp : List (BitVec 64 × Nat)} (P : Hold' hold d0 lines f own σ' st1.data)
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' st2.data) (ha : After m0 rw s0 st1 l L1 kp st2) (hL : within L1 L = true) (h2 : ∀ b ∈ hold, b ∈ kp) (h3 : ∀ b ∈ hold, b ∈ own') :
    Hold' hold d0 lines' (depth m0) own' σ'' st2.data :=
  ⟨hk, (ha.regs .rbp rfl).trans P.rbp, P.frame.into ha.frame hL, h3, P.same.trans (ha.blocks.sub h2), fun q hq ↦ (ha.written q hq id).trans (P.written q hq)⟩

/-- **`malloc(n)`**: a refusal, or a block more. -/
theorem Hold.malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data) (hpc : st.pc = Kraken.label! "malloc") (hdi : (reg st.data .rdi).toNat = n) (hn : 0 < n) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ MallocAligned n (reg st'.data .rax) ∧ own' = (reg st'.data .rax, n) :: own) → Hold' hold d0 lines (depth m0) own' σ'' st'.data →
      After m0 rw s0 st "malloc" [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine malloc_step H hmal hSr P.kept hpc hdi hn hs fun st' σ'' own' hc hk ha ↦ cont st' σ'' own' hc (P.after hk ha (by unfold within; rfl) P.sub fun b hb ↦ ?_) ha
  rcases hc with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
  · exact P.sub b hb
  · exact List.mem_cons_of_mem _ (P.sub b hb)

/-- **`free`** of the first block. -/
theorem Hold.free (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {c : BitVec 64 × Nat} (P : Hold' hold d0 lines (depth m0 + 8) (c :: own) σ' st.data) (hc : c ∉ hold) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = c.1)
    (hs : Reaches s0 st) (cont : ∀ st' σ'', Hold' hold d0 lines (depth m0) own σ'' st'.data → After m0 rw s0 st "free" [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hnd := List.nodup_cons.mp (own_nodup P.kept)
  refine free_step H hfree hSr P.kept (b := c) List.mem_cons_self hpc hdi hs fun st' σ'' k2 ha ↦ ?_
  have hsub : ∀ x ∈ own, x ∈ (c :: own).filter (· ∉ [c]) := fun x hx ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hx, decide_eq_true fun hx' ↦ hnd.1 (List.mem_singleton.mp hx' ▸ hx)⟩
  have hh : ∀ b ∈ hold, b ∈ own := fun b hb ↦ (List.mem_cons.mp (P.sub b hb)).resolve_left fun e ↦ hc (e ▸ hb)
  have ha' : After m0 rw s0 st "free" [] own st' := { ha with blocks := ha.blocks.sub hsub }
  exact cont st' σ'' (P.after (k2.sub hsub hnd.2) ha' (by unfold within; rfl) hh hh) ha'

/-- **A function that does not use the runtime**, which writes the block `c` alone. -/
theorem Hold.pure {l : Label} {P0 : MachineData → Prop} {Q0 : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P0 Q0) (hSr : Sr + 3184 ≤ S) (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data)
    (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P0 st.data) (hs : Reaches s0 st) {X : BitVec 64 → Prop} {c : BitVec 64 × Nat} (hc : c ∈ own) (hn : c ∉ hold) (hX : ∀ q, X q → InRange c.1 c.2 q)
    (hQ : ∀ m', Q0 st.data m' → Saved st.data m' ∧ SameOutside st.data.dmem m'.dmem (fun q ↦ scratch st.data Sr q ∨ X q) ∧ m'.df = false)
    (cont : ∀ st', Q0 st.data st'.data → Hold' hold d0 lines (depth m0) own σ' st'.data → After m0 rw s0 st l [] (own.filter (· ≠ c)) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine pure_step H hspec hSr P.kept hpc hP hs (X := X) (V := fun _ ↦ False) (kp := own.filter (· ≠ c)) (L := []) (fun b hb ↦ (List.mem_filter.mp hb).1) hQ (fun q hq ↦ .inr (.inr ⟨c, hc, fun h ↦ by simpa using (List.mem_filter.mp h).2, hX q hq⟩)) fun st' hq hk ha _ ↦ ?_
  exact cont st' hq (P.after hk ha (by unfold within; rfl) (fun b hb ↦ List.mem_filter.mpr ⟨P.sub b hb, by simpa using fun e : b = c ↦ hn (e ▸ hb)⟩) P.sub) ha

end

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.walk
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.pure
