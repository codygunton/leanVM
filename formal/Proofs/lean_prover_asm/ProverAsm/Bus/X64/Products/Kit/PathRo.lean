module

public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Defs
import ProverAsm.Bus.X64.Products.Kit.Transcript
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A stretch: a walk by lists of facts, `TOPOLOGY`, `IN_TASK`, and the call of a job's closure

- `Path.walk`: `Path.want` with the registers, the frame's words and the other words each as one list of facts.
- `topo_at`, `task_seen`: the counts of the threads and the byte `IN_TASK`, as regions of a template.
- `task_pre`, `Path.closure`: a closure (`TaskPre`, `TaskPost`) called with its output in the frame.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **What a closure reads**: the blocks `hold`, and the pieces `F` of the frame, each with its length. -/
def TaskIn (m0 : MachineData) (hold : List (BitVec 64 × Nat)) (F : List (Nat × Nat)) (q : BitVec 64) : Prop := InRegions hold q ∨ ∃ r ∈ F, InRange (gf m0 r.1) r.2 q

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k f : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs own : List (BitVec 64 × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- **A walk of the stretch, from lists of facts**: the registers `xs` besides RSP, the frame's words `fs`, the other words `ms`. -/
theorem Path.walk (H : Home') (hps : PsIn rw ps t) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true ∧ stays L ws = true) {xs : List (Reg64 × Sym)} {fs : List (Nat × Sym)} {ms : List Write} {bs : List (Nat × Nat)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: xs ∧ A.words = (fs.map fun x ↦ fw x.1 x.2) ++ ms ∧ A.vregs = [] ∧ A.bounds = frameBounds bs ∧ boundsOk bs = true) (hrs : A.regions g = frameReg m0 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) xs) (hf : AllOf (fun x : Nat × Sym ↦ WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k g st.data)).toNat) fs)
    (hm : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data))) ms)
    (hl : AllOf (fun p : Label × Nat ↦ (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    {c : BitVec 64 × Nat} (hc : (ws.all fun w ↦ w.wrR.isEmpty) = true ∨ c ∈ l1 ++ l2 ∧ c ∉ hold)
    (hown : ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ∀ q, InRange b n q → InRange c.1 c.2 q) (hs : Reaches s0 st)
    (cont : AllOf (fun w ↦ ∀ st', Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) A g k st.data w st' → Reaches s0 st' →
      (w.dead = false → Path' L hold h0 lines (if w.call then depth m0 + 8 else depth m0) l1 l2 σ' pv sp bytes st'.data ∧
        ∀ q, ¬ scratchRet m0 S q → (w.wrR ≠ [] → ¬ InRange c.1 c.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') ws) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  refine P.want H hps hpl hw.1 hw.2 hrs hr hp hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ mem_of_allOf hl hp') (fun p hp' ↦ mem_of_allOf hal hp') (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) hc hown hs cont
  · rw [a1] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact mem_of_allOf hx hp'
  · rw [a2] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hw'
      exact frame_in H hrs (.of (mem_of_allOf hf hx') rfl)
    · exact mem_of_allOf hm hw'
  · rw [a3] at hp'; cases hp'
  · rw [a4] at hp'
    exact bounds_ok H hrs a5 p hp'

omit [Host] in
/-- A walk that writes the frame alone asks nothing of another block. -/
theorem no_block {ws : List Want} (h : (ws.all fun w ↦ w.wrR.isEmpty) = true) {P : Want → Nat × Nat × Nat → Prop} : ∀ w ∈ ws, ∀ p ∈ w.wrR, P w p := fun w hw p hp ↦ by
  rw [List.isEmpty_iff.mp (List.all_eq_true.mp h w hw)] at hp
  cases hp

/-- **The counts of the threads**, `p` and `e`, and the word of the setup, which is done. -/
theorem topo_at (H : Home') (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) : ∃ p e, T = p + e ∧ 1 ≤ T ∧ Seen S m0 m.dmem (addrOf topologyLabel, 20) ∧
    WordAt m.dmem (addrOf topologyLabel) 8 p ∧ WordAt m.dmem (addrOf topologyLabel + 8#64) 8 e ∧ WordAt m.dmem (addrOf topologyLabel + 16#64) 4 0 := by
  obtain ⟨p, e, w0, w1, w2, hT, h1⟩ := h.ready.1.1
  have hw : NoWrap (addrOf topologyLabel) 20 := H.wraps.1
  refine ⟨p, e, hT, h1, ⟨Nat.zero_lt_succ 19, hw, fun i hi ↦ ?_, fun q hq ↦ (H.shared q (.inl (.inr (.inl hq)))).1⟩, w0, w1, w2⟩
  by_cases a : i < 8
  · exact w0.1 i a
  by_cases b : i < 16
  · have := w1.1 (i - 8) (by omega)
    rwa [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 (i - 8) = addrOf topologyLabel + BitVec.ofNat 64 i by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
  · have := w2.1 (i - 16) (by simp only at hi; omega)
    rwa [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 (i - 16) = addrOf topologyLabel + BitVec.ofNat 64 i by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this

/-- **The byte `IN_TASK`.** -/
theorem task_seen (H : Home') (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) : Seen S m0 m.dmem (tb + addrOf inTaskDtpoffLabel, 1) := by
  have one : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q hq ↦ by
    unfold InRange at hq
    have : q - (tb + addrOf inTaskDtpoffLabel) = 0 := by apply BitVec.eq_of_toNat_eq; simpa using hq
    rw [← BitVec.sub_add_cancel q (tb + addrOf inTaskDtpoffLabel), this]
    exact BitVec.zero_add _
  exact ⟨Nat.one_pos, by unfold NoWrap; omega, h.inTask.1, fun q hq hs ↦ H.taskOff.1 (one q hq ▸ hs)⟩

/-- `TOPOLOGY` is apart from a region that is none of what a dispatch reads. -/
theorem topo_apart (H : Home') {r : BitVec 64 × Nat} (h : Seen S m0 m.dmem r) (hr : ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf topologyLabel) 20 q) : Apart r.1 r.2 (addrOf topologyLabel) 20 :=
  Fragment.apart_of_disjoint h.pos (by decide) h.noWrap H.wraps.1 hr

omit [Host] in
theorem topo_got [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
    (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {l : Label} (hl : l ∈ runtimeSyms) (hn : NoWrap (gotAddr l) 8) : Apart (addrOf topologyLabel) 20 (gotAddr l) 8 :=
  Fragment.apart_of_disjoint (by decide) (by decide) H.wraps.1 hn fun q hq hq' ↦ by
    have := H.got q (.inl (.inr (.inl hq))) l hl _ hq'
    rw [eq_add_off] at this
    exact this (by simp [InRange])

/-! ## The call of a closure -/

/-- **The entry of a closure** that has its output, `n` bytes, at `o` in the frame and reads `TaskIn`. -/
theorem task_pre (H : Home') (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own m) (hSr : Sr + 3184 ≤ S) (Rt : RoAt S σ T pool wp tb cell sc blocks rw m0 (tableRegions productsRodata))
    (hT : TablesAt m0 S productsRodata) {F : List (Nat × Nat)} {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 3072) (hhold : ∀ b ∈ hold, b ∈ own) (hF : ∀ r ∈ F, r.1 + r.2 ≤ 3072 ∧ (r.1 + r.2 ≤ o ∨ o + n ≤ r.1))
    {Pr : DataMem → Prop} (hP : Reads (TaskIn m0 hold F) Pr m.dmem) (hrt : RtPre rt Sr σ' m) (hcr : CallRule m) :
    TaskPre Sr (TaskIn m0 hold F) Pr [(gf m0 o, n)] m ∧ TaskData rt Sr [(gf m0 o, n)] m := by
  have w2 : NoWrap (gf m0 o) n := gf_wrap H ho
  have hst := stack_wrap H h.rsp hSr
  have hd := H.depth
  have i1 : ∀ {o n}, o + n ≤ 3072 → ∀ q, InRange (gf m0 o) n q → scratchRet m0 S q ∧ ¬ scratchRet m Sr q := fun {o n} ho q hq ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hq ho
    exact ⟨gf_slot H hi, gf_ret H h.rsp hSr hi⟩
  have out : ∀ q, InRegions [(gf m0 o, n)] q → InRange (gf m0 o) n q := fun q ⟨r, hr, hq⟩ ↦ by rwa [List.mem_singleton.mp hr] at hq
  have up : ∀ q, scratchRet m Sr q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
  have sym : ["memcpy", "memset"].Sublist runtimeSyms := by decide +kernel
  refine ⟨⟨hcr.2, hrt.1, hcr.1, ⟨Rt.tablesAt H h (by omega) (by omega) hT, fun q hq hq' ↦ (Rt.now H h hq).2.2.2.2.2 (i1 ho q (out q hq')).1⟩, (hrt.gotAt sym fun x hx ↦ ?_).1, hP, fun r hr ↦ ?_, List.pairwise_singleton _ _,
    fun q hq ↦ ?_⟩, hcr, Runtime.DataOk.of_inv hrt.2.1 fun q hq hx ↦ ?_⟩
  · rw [List.mem_singleton.mp hx]
    exact ⟨w2, hn, fun l hl i hi hx ↦ H.rt.2.2.2.2.2 l hl i hi (i1 ho _ hx).1⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨fun i hi ↦ h.stk_map H (i1 ho _ (inRange_lt' hi)).1, w2, Fragment.apart_of_disjoint hn (by omega) w2 hst fun q h1 h2 ↦ (i1 ho q h1).2 h2⟩
  · rcases hq with ⟨b, hb, hq⟩ | ⟨r, hr, hq⟩
    · have hx := h.own_stk H (hhold b hb) hq
      exact ⟨fun hy ↦ hx (up q hy), fun hy ↦ hx (i1 ho q (out q hy)).1⟩
    · obtain ⟨a1, a2⟩ := hF r hr
      refine ⟨(i1 a1 q hq).2, fun hy ↦ ?_⟩
      obtain ⟨i, hi, e1, h3, h4⟩ := gf_in hq a1
      obtain ⟨j, hj, e2, h5, h6⟩ := gf_in (out q hy) ho
      have b1 := H.gf_nat (o := i) (by omega)
      have b2 := H.gf_nat (o := j) (by omega)
      rw [← e1] at b1
      rw [← e2] at b2
      omega
  · exact hq.elim (fun hq ↦ hrt.2.2.2.1 q hq hx) fun hq ↦ h.stk_rt H (i1 ho q (out q hq)).1 (.inl hx)

/-- **A closure is called** with its output, `n` bytes, at `o` in the frame: the stretch goes on, and the output has what the contract says. -/
theorem Path.closure (H : Home') (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hSr : Sr + 3184 ≤ S)
    {l : Label} {P0 : MachineData → Prop} {Q0 : MachineData → DataMem → Prop} {o n : Nat} (hspec : Spec (Kraken.label! l) P0 fun m m' ↦ TaskPost Sr [(reg m .rdi, n)] (Q0 m) m m') (hpc : st.pc = Kraken.label! l)
    (hdi : reg st.data .rdi = gf m0 o) (ho : o + n ≤ 3072) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P0 st.data) (hL : within [(o, o + n)] L = true) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [(o, o + n)] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem → Q0 st.data st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have out : ∀ q, InRegions [(gf m0 o, n)] q → InRange (gf m0 o) n q := fun q ⟨r, hr, hq⟩ ↦ by rwa [List.mem_singleton.mp hr] at hq
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  refine pure_step H hspec hSr P.kept hpc hP hs (kp := l1 ++ pv.block 1 ++ l2) (X := InRange (gf m0 o) n) (V := fun _ ↦ False) (L := [(o, o + n)]) (fun _ h ↦ h) (fun m' hq ↦ ?_) (fun q hq ↦ ?_) fun st' hq hk ha _ ↦ ?_
  · obtain ⟨h1, h2, h3, -⟩ := hq
    rw [hdi] at h3
    exact ⟨h2, fun q hq ↦ h3 q fun hx ↦ hq (hx.symm.imp_right (out q)), h1⟩
  · obtain ⟨i, hi, e, h3, h4⟩ := gf_in hq ho
    exact .inl ⟨i, hi, e, _, List.mem_singleton_self _, h3, h4⟩
  · exact cont st' ha.pc (P.after hk ha hL (fun _ h ↦ h) (fun b hb ↦ P.mem hb) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin b hb, pin b hb⟩)) ha.frame ha.regs ha.blocks hq.2.2.2 ha.reach

end

#guard_axioms Path.closure
#guard_axioms Path.walk
#guard_axioms topo_at

end ProverAsm.Bus.X64.Products.Kit
