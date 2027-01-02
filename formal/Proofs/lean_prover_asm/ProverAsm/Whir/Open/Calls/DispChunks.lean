module

public import ProverAsm.Whir.Open.Calls.Disp
public import ProverX64V3Clmul.Whir.FnDisp.Chunk
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A job that fills a buffer chunk by chunk, inside a call that keeps `CallKept` (x86-64)

- `ChunkBody`: such a job (`ChunkJob`) at a site of the body: its bytes are in the frame, in held blocks and in read-only data, its buffer in a held block.
- `ChunkLeft`: what the job leaves, on the pool or by the body itself: each element is made, and all else is as `CallKept` asks once `IN_TASK` is `0` again.
- `chunks_pool`: **the job on the pool**, by the dispatch that the compiler inlined; `chunks_pool_got`: the same for a trampoline that reads the GOT slots of the C library's memory functions (`GotRun`). `chunks_lone`: **the job by the body itself**, which calls the trampoline on all tasks; `chunks_lone_at`: the same, from what the
  trampoline does at this one entry (`AloneAt`).
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)
open ProverX64V3Clmul.Whir.FnDisp (tasks run_all elt lo_zero lo_tasks tasks_pos)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A chunk job of the body** at the site `C`, whose frame is `F` bytes below the entry's RSP, from the state `s`. `ts`: the read-only data that it reads. -/
structure ChunkBody [Kraken.Labels] (C : SiteC) (m0 : MachineData) (F : Nat) (own ts : List (BitVec 64 × Nat)) (J : ChunkJob) (s : MachineData) : Prop where
  data : J.data = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 C.env
  bytes : ∀ q, J.Bytes q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q
  out : ∀ q, J.Out q → InRegions own q
  ok : J.Ok
  inv : J.ChunkInv s.dmem
  pos : 0 < J.n
  small : tasks J < 2 ^ 62

/-- **The contract of a trampoline of the family whose claims may read the GOT slots of `CallGot` too**, as one that calls `memset` does (`ChunkJob.ChunksRun` with that wider read set; `gotRun_of`). -/
def GotRun [Host] (J : ChunkJob) (rt : Runtime) (S T : Nat) (vt cell : BitVec 64) (entry : Int64) (Stp : MachineState → Prop) : Prop :=
  ClaimRunIn rt S T (J.job vt entry) cell J.ChunkInv J.Bytes J.eff J.W (fun _ q ↦ J.Reads q ∨ CallGot q) Stp

/-- **The trampoline called on all tasks at the entry state `m`**: `ChunkJob.Alone` at one state. -/
def AloneAt [Host] (J : ChunkJob) (S1 : Nat) (entry : Int64) (m : MachineData) : Prop :=
  reg m .rdi = J.data → (reg m .rsi).toNat = 0 → (reg m .rdx).toNat = tasks J → StackOk m S1 → CallRule m → (∀ p, scratchRet m S1 p → ¬ J.Bytes p) → J.ChunkInv m.dmem →
    Eventually (step1 Host.exe) (RetOf (fun m m' ↦ SameOutside (J.eff ⟨0, tasks J, 0⟩ m.dmem) m'.dmem (scratch m S1) ∧ Saved m m' ∧ m'.df = false) m) ⟨m, entry⟩

/-- **What the job leaves**, from the state `s`; `L` are the ranges of the frame that may have changed. -/
structure ChunkLeft [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (own : List (BitVec 64 × Nat)) (F n : Nat) (L : List (Nat × Nat)) (J : ChunkJob) (s e : MachineData) : Prop where
  rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 F
  df : e.df = false
  kept : ∃ σ2 l2, ∀ e' : MachineData, rspOf e' = rspOf e → e'.df = false → Kept e.dmem e'.dmem → (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 →
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own e'
  frame : FrSame m0 F (F + 8 + n) L s.dmem e.dmem
  held : ∀ q, InRegions own q → ¬ J.Out q → e.dmem.get? q = s.dmem.get? q
  state : ∀ q, InRange ps proverStateBytes q → e.dmem.get? q = s.dmem.get? q
  map : (e.dmem.get? (itAt tb)).isSome
  new : ∀ j < J.n, ∀ i < J.sz, e.dmem.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new s.dmem j i)

end

public section

/-- A run with a wider read set. -/
theorem run_wider [Host] {rt : Runtime} {Rd Rd' Wr : BitVec 64 → Prop} (hR : ∀ q, Rd q → Rd' q) {P : MachineState → Prop} {st : MachineState} (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) :
    Eventually (RunStepIn Host.exe rt Rd' Wr) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (runStepIn_mono hR (fun _ h ↦ h) h) ih

/-- The functions of `CallGot` are of the runtime's. -/
theorem callGot_sym {l : Label} (hl : l ∈ ["memcpy", "memmove", "memset", "bcmp"]) : l ∈ runtimeSyms := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]

theorem gotRun_of [Host] {J : ChunkJob} {rt : Runtime} {S T : Nat} {vt cell : BitVec 64} {entry : Int64} {Stp : MachineState → Prop} (h : J.ChunksRun rt S T vt cell entry Stp) : GotRun J rt S T vt cell entry Stp :=
  fun c hc m hp hg ↦ run_wider (fun _ hq ↦ hq.imp_left .inl) (h c hc m hp hg)

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F n k : Nat} {C : SiteC} {st : MachineState} {J : ChunkJob} {entry : Int64}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1)
include H h

/-- **A chunk job on the pool**, from the test of `POOL` to the end of the dispatch, for a trampoline that may read the GOT slots of `CallGot`. -/
theorem chunks_pool_got (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok) (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry)
    (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off)
    (B : ChunkBody C m0 F own ts J st.data) (htk : (C.tkVal st.data (rspOf m0 - BitVec.ofNat 64 F)).toNat = tasks J) (hrun : GotRun J rt Sd T (addrOf C.vt) cell entry fun _ ↦ False) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      ChunkLeft rt S σ T pool wp tb cell sc blocks ps m0 own F n (C.frW.map fun x ↦ (x.1, x.1 + x.2)) J st.data e.data) st := by
  have hi := B.inv
  have hf := hi.fits
  refine (disp_to (job := J.job (addrOf C.vt) entry) (J := J.Bytes) (R := fun _ q ↦ J.Reads q ∨ CallGot q) (W := J.W) (Wr := J.Out)
    (End := fun m d σ1 l1 ↦ DrainEnd Sd T (J.job (addrOf C.vt) entry) 0 J.eff (LateFree σ' wp T sc.tbs) rt σ' sc.tbs sc.off lines' m { m with dmem := d } σ1 l1) H h hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud B.out (fun mE hE ↦ ?_)
    hpc).mono fun e ⟨a, b, D⟩ ↦ ⟨a, b, D.rsp, D.df, D.kept, D.frame, D.held, D.state, ?_, fun j hj i hi' ↦ ?_⟩
  · obtain ⟨g1, g2, g3⟩ := lead_bytes H h Ro L hF48 hS hT hfw hro B.bytes B.out hE
    have hcell : ∀ i < 8, ¬ J.Bytes (cell + BitVec.ofNat 64 i) := fun i hi hq ↦ (g2 _ hq).2 (.inl (.inr (.inr (.inr (.inl (inRange_lt' hi))))))
    have hcg : ∀ i < 8, ¬ CallGot (cell + BitVec.ofNat 64 i) := fun i hi ⟨l, hl, hx⟩ ↦ by
      obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
      exact H.got _ (.inl (.inr (.inr (.inr (.inl (inRange_lt' hi)))))) l (callGot_sym hl) j hj (by rw [e]; unfold InRange; simp)
    have hgo : ∀ q, J.Out q → ¬ CallGot q := fun q hq ⟨l, hl, hx⟩ ↦ by
      obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
      exact (h.mine H (by omega) (.inr (.inr (B.out q hq)))).2.2.1 l (callGot_sym hl) j hj e
    have hconf : Confined J.eff J.W (fun _ q ↦ J.Reads q ∨ CallGot q) cell := by
      obtain ⟨c1, c2, c3⟩ := ChunkJob.confined B.ok hf hcell
      exact ⟨c1, fun c d d' h ↦ c2 c d d' fun p hp ↦ h p (hp.imp_left .inl), fun c i hi ↦ ⟨(c3 c i hi).1, fun hr ↦ hr.elim (c3 c i hi).2 (hcg i hi)⟩⟩
    have Jb : JobAt C rt (S - 16) σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' (J.job (addrOf C.vt) entry) J.Bytes (fun _ q ↦ J.Reads q ∨ CallGot q) J.W J.eff J.Out (fun _ ↦ False) st.data :=
      { data := B.data
        vtable := rfl
        entry := g1
        tasks := htk.symm
        small := B.small
        byte := g2
        reads := fun c q _ hq ↦ hq.imp_left .inl
        writes := fun c q _ hq ↦ ⟨.inr hq.out, hq.out⟩
        wr := g3
        run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ClaimRunIn.dispatch hd hA hrun hconf (fun c c' _ _ hap q hw ↦ ⟨(ChunkJob.apart hi hap hw).1, fun hr ↦ hr.elim (ChunkJob.apart hi hap hw).2 (hgo q hw.out)⟩) hJ fun c d _ hag hmj ↦
          hi.of_agree B.ok (fun q hq ↦ (hag q (.inl (.inl hq))).trans (hm q (.inl hq))) fun q hq ↦ hmj q (.inr hq)
        loc := fun {m m' σ1 l1} D hm q h3 h4 ↦ by
          obtain ⟨cs, -, hs⟩ := D.run
          rw [hs q fun hx ↦ h3 (hx.imp_right (Or.imp_right (Or.imp_right And.left)))]
          exact runClaims_out hconf.1 (fun c hw ↦ h4 hw.out) cs _ }
    exact { Jb with run := fun {_ m _ _ _ _} hD h1 h2 h3 ↦ (Jb.run hD h1 h2 h3).mono fun st hx ↦ hx.imp_right fun ⟨a, b, c, ⟨σ1, l1, h⟩, w⟩ ↦
      ⟨a, b, c, ⟨σ1, l1, h.step, h.hole, h.saved.2, Jb.loc (m' := { m with dmem := st.data.dmem }) h h1, h⟩, w, h.ids wp hD.there.array.1⟩ }
  · refine D.map _ (L.kept _ ?_) H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    have := h.inTask.1 0 (by decide)
    rwa [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this
  · obtain ⟨m', d, σ1, l1, D', d1, d2, d3⟩ := D.run
    obtain ⟨cs, ht, hs⟩ := D'.run
    obtain ⟨o1, o2, o3⟩ := elt B.ok hf hj hi'
    have hinv : J.ChunkInv m'.dmem := hi.of_agree B.ok (fun q hq ↦ d1 q (.inl hq)) fun q hq ↦ by
      rw [d1 q (.inr hq)]
      have := hi.mapped (q - J.base).toNat hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    refine ((d3 _ (.inr o1)).trans (hs _ fun hx ↦ d2 _ (.inr o1) (hx.imp_right (Or.imp_right (Or.imp_right And.left))))).trans ?_
    rw [(run_all B.ok hinv (show Tiles T 0 (tasks J) cs from ht) _).1 o1, o2, o3]
    exact congrArg some (ProverX64V3Clmul.Whir.FnDisp.new_agree B.ok d1 hf hj hi')

/-- **A chunk job on the pool**, from the test of `POOL` to the end of the dispatch. -/
theorem chunks_pool (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok) (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry)
    (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off)
    (B : ChunkBody C m0 F own ts J st.data) (htk : (C.tkVal st.data (rspOf m0 - BitVec.ofNat 64 F)).toNat = tasks J) (hrun : J.ChunksRun rt Sd T (addrOf C.vt) cell entry fun _ ↦ False) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      ChunkLeft rt S σ T pool wp tb cell sc blocks ps m0 own F n (C.frW.map fun x ↦ (x.1, x.1 + x.2)) J st.data e.data) st :=
  chunks_pool_got H h hAr hC hp Ro hro L hF48 h16 hS hT hN hfw hkn hbud hd B htk (gotRun_of hrun) hpc

/-- **A chunk job by the body itself**, from the trampoline's entry `c`, whose return address is pushed below the frame, to its return. `hL`: what the writes since the cut have changed. -/
theorem chunks_lone_at {c : MachineState} (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 (F + 8) tb m1 { c.data with regs := m1.regs })
    (hT : 0 < T) (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + 8 + F ≤ S) (B : ChunkBody C m0 F own ts J c.data) (hrun : AloneAt J Sd entry c.data)
    (hsp : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hdf : c.data.df = false) (rdi : reg c.data .rdi = J.data) (rsi : (reg c.data .rsi).toNat = 0) (rdx : (reg c.data .rdx).toNat = tasks J) (hpc : c.pc = entry) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      ChunkLeft rt S σ T pool wp tb cell sc blocks ps m0 own F n [] J c.data e.data) c := by
  have h1 := H.rsp
  have h3 := H.sub (n := F + 8) (by omega)
  have hS48 : 48 ≤ S := by omega
  have hi := B.inv
  have hf := hi.fits
  let m2 : MachineData := { c.data with dmem := m1.dmem }
  have hk2 : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m2 := h.walk H hS48 hsp (hdf.trans h.df.symm) (fun _ h ↦ h) (W := fun _ ↦ False) (fun _ _ ↦ rfl) fun _ h ↦ h.elim
  have hrule : CallRule m2 := hk2.rule H (by omega) (by omega)
  have hsub : (rspOf c.data - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (F + 8) - Sd := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsp, h3]; omega), hsp, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : ∀ q, scratchRet c.data Sd q → (rspOf m0).toNat - (F + 8) - Sd ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F := fun q hq ↦ by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
    omega
  have hst0 : ∀ q, scratchRet c.data Sd q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := hst q hq; omega)
  have hsc : ∀ q, scratch c.data Sd q → scratchRet c.data Sd q := fun q hq ↦ by unfold scratch scratchRet InRange at *; omega
  have hstk : StackOk c.data Sd := ⟨by rw [hsp, h3]; omega, by rw [hsp, h3]; omega, fun i hi ↦ L.kept _ (h.stk_map H (hst0 _ (inRange_lt' (by omega))))⟩
  have hoff : ∀ q, scratchRet c.data Sd q → ¬ J.Bytes q := fun q hq hb ↦ by
    rcases B.bytes q hb with ⟨hy, -⟩ | ⟨b, hb, hy⟩ | hy
    · have := hst q hq
      unfold FrLow at hy
      omega
    · exact h.own_stk H hb hy (hst0 q hq)
    · obtain ⟨-, -, -, -, -, a6⟩ := hro.now H h hy
      exact a6 (hst0 q hq)
  have hal := hrun rdi rsi rdx hstk hrule hoff hi
  rw [← hpc] at hal
  refine hal.mono fun e ⟨e1, e2, e3, ⟨e4, e5⟩, e6⟩ ↦ ?_
  have htl : Tiles T 0 (tasks J) [⟨0, tasks J, 0⟩] := ⟨rfl, tasks_pos hi.width B.pos, Nat.le_refl _, hT, Nat.le_refl _⟩
  have hr := run_all B.ok hi htl
  have off : ∀ q, ¬ scratch c.data Sd q → ¬ J.Out q → e.data.dmem.get? q = c.data.dmem.get? q := fun q a1 a2 ↦ (e3 q a1).trans ((hr q).2 a2)
  have hrsp : rspOf e.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [e2, hsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have hitS : ¬ scratch c.data Sd (itAt tb) := fun hx ↦ H.taskOff.1 (hst0 _ (hsc _ hx))
  have mt : (c.data.dmem.get? (itAt tb)).isSome := L.kept _ (by
    have := h.inTask.1 0 (by decide)
    rwa [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this)
  have z0 : m1.dmem.get? (itAt tb) = some 0 := by
    have := h.inTask.byte (i := 0) (by decide)
    rwa [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this
  refine ⟨e1, e4, hrsp, e6, ⟨σ', lines', fun e' r1 r2 r3 r4 r5 ↦ ?_⟩, fun i hi' _ ↦ ?_, fun q hq hn ↦ ?_, fun q hq ↦ ?_, e5 _ mt, fun j hj i hi' ↦ ?_⟩
  · refine h.walk H hS48 (r1.trans hrsp) (r2.trans h.df.symm) (fun q hm ↦ r3 q (e5 q (L.kept q hm))) (W := fun q ↦ Mine S ps own m0 q) (fun q hq ↦ ?_) fun _ h ↦ h
    by_cases hx : q = itAt tb
    · rw [hx, r5, z0]
    · refine (r4 q hx).trans ((off q (fun hs ↦ hq ?_) fun ho ↦ hq (.inr (.inr (B.out q ho)))).trans (L.same q fun hy ↦ hy.elim (fun hy ↦ hq (hy.mine H (by omega) hS48)) hx))
      have := hst q (hsc q hs)
      exact FrLow.mine (F := F + 8 + Sd) H (by unfold FrLow; omega) (by omega) hS48
  · have e2 : (slot m0 F i).toNat = (rspOf m0).toNat - F + i := H.slot_nat hAr.wrap (by omega) hi'
    refine off _ (fun hx ↦ by have := hst _ (hsc _ hx); omega) fun hx ↦ ?_
    obtain ⟨b, hb, hy⟩ := B.out _ hx
    have hsl := slot_cases H hAr (F := F) (by omega) hi'
    exact (h.own_src hb hy).elim hsl.1.1 fun ⟨r, hr, hin⟩ ↦ hsl.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  · obtain ⟨b, hb, hy⟩ := hq
    exact off q (fun hx ↦ h.own_stk H hb hy (hst0 _ (hsc _ hx))) hn
  · refine off q (fun hx ↦ H.stk_blocks (hst0 _ (hsc _ hx)) ⟨_, List.mem_cons_self, hq⟩) fun hx ↦ ?_
    obtain ⟨b, hb, hy⟩ := B.out _ hx
    exact h.own_ps H hb hy hq
  · obtain ⟨o1, o2, o3⟩ := elt B.ok hf hj hi'
    refine (e3 _ fun hx ↦ hoff _ (hsc _ hx) (.inr o1)).trans (((hr _).1 o1).trans ?_)
    rw [o2, o3]

/-- The same, for a trampoline that does so at each entry. -/
theorem chunks_lone {c : MachineState} (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 (F + 8) tb m1 { c.data with regs := m1.regs })
    (hT : 0 < T) (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + 8 + F ≤ S) (B : ChunkBody C m0 F own ts J c.data) (hrun : J.Alone Sd entry)
    (hsp : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hdf : c.data.df = false) (rdi : reg c.data .rdi = J.data) (rsi : (reg c.data .rsi).toNat = 0) (rdx : (reg c.data .rdx).toNat = tasks J) (hpc : c.pc = entry) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      ChunkLeft rt S σ T pool wp tb cell sc blocks ps m0 own F n [] J c.data e.data) c :=
  chunks_lone_at H h hAr hro L hT hF48 h16 hS B (hrun c.data) hsp hdf rdi rsi rdx hpc

end

#guard_axioms chunks_pool_got
#guard_axioms chunks_pool
#guard_axioms chunks_lone_at
#guard_axioms chunks_lone

end

end ProverAsm.Whir.Open
