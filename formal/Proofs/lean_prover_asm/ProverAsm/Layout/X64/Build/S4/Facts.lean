module

public import ProverAsm.Layout.X64.Build.S4.Tables
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The tables' fills (S4) (x86-64): the facts of its cuts

- `SG t`: the state after the fills of tables `0` to `t - 1`: `split_stack`'s and `place`'s results in the model, the
runtime along the build with the
  blocks `fr` given back, no block of the witness a worker's line, the model's buffers in memory.
- `SG.next`: `SG` at a later state that keeps the witness's blocks. `SG.walk`: across a walk that writes the frame and
`IN_TASK`.
- `SG.free`: `free` of a live block that is none of the witness's.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- **The model up to `place`**: `split_stack`'s windows `wins`, `place`'s buffers `bP`. -/
structure LinkP (a : BuildArgs) (qLen : Nat) (wins : Array Win) (bP : Bufs) : Prop where
  ex : ∃ b0, splitStack (bufs0 qLen (stepsOf a)) a.stackLayout.placements = some (b0, wins) ∧
    place b0 ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * stepsOf a⟩ a.blocks
        a.trace.keccak.size = some bP
  size : wins.size = nCols
  states : qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len

/-- **The state after the fills of tables `0` to `t - 1`.** -/
structure SG [Host] (cold : Option Nat) (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (t : Nat) (fr : List (BitVec 64 × Nat)) (wins : Array Win) (bP : Bufs) (l : Nat →
    BitVec 64 × Nat) (ba : BufAddrs) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d
  /-- The stack's length and address are those of `Q`, so the buffer is the one of 1856. -/
  sbuf : (g 94, g 95) = Q
  rows : g 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  states : g 204 = g 95 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off)
  link : LinkP a (g 94).toNat wins bP
  past : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d
  line : ∀ x ∈ blocksE g ba bP, ∀ i < T, x ≠ lineBlock (l i)
  bufs : BufMem σ0 m0 a g ba (fillsTo bP (winsB a wins) a.fill t) (winsB a wins) σ d

/-- A block of S4's own, none of the witness's: live, no worker's line, of bytes that the runtime could give by then
(`fr` given back). It can be a block of the start only if that was a worker's line or is in `fr`. -/
structure OwnB [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (fr : List (BitVec 64 × Nat)) (l : Nat → BitVec 64 × Nat) (ba : BufAddrs) (bP : Bufs) (σ : RtState)
    (g : Nat → BitVec 64) (y : BitVec 64 × Nat) : Prop where
  live : y ∈ σ.live
  new : y ∈ σ0.live → y ∉ sc.blocks T → y ∈ fr
  bytes : ∀ q, InRange y.1 y.2 q → LooseF σ0 T sc fr m0 q
  line : ∀ i < T, y ≠ lineBlock (l i)
  off : y ∉ blocksE g ba bP

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {T : Nat}
    {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd t : Nat}
  {m0 d d' : MachineData} {l : Nat → BitVec 64 × Nat} {fr fr' : List (BitVec 64 × Nat)} {wins : Array Win} {bP : Bufs}
      {ba : BufAddrs}
  {g g' : Nat → BitVec 64} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState}
      {q : BitVec 64}

omit [Host] in
/-- The witness's blocks are the same after each fill. -/
theorem blocks_fills (g : Nat → BitVec 64) (ba : BufAddrs) (bP : Bufs) (W : Array Win) (fill : Nat → Nat → Array K)
    (t : Nat) :
    blocksE g ba (fillsTo bP W fill t) = blocksE g ba bP := blocksE_same (fillsTo_same bP W fill t) g ba

omit [Host] in
theorem blocks_ghosts (he : ∀ j < 200, g' j = g j) (b : Bufs) : blocksE g' ba b = blocksE g ba b := by
  unfold blocksE gbOf
  rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]

/-- **A byte of the witness's blocks.** -/
theorem SG.byte (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) {x : BitVec 64 × Nat}
    (hx : x ∈ blocksE g ba bP)
    (hq : InRange x.1 x.2 q) : x ∈ σ.live ∧ (σ0.own q ∨ Unm m0 q) ∧ (d.dmem.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨h1, h2, h3⟩ := H.bufs.byte (by rw [blocks_fills]; exact hx) hq
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  exact ⟨h1, h2, h3, H.past.rt.1.2.1.1 x h1 i hi⟩

/-- **`SG` at a later state**, the witness's blocks live and their bytes kept. -/
theorem SG.next (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) (he : ∀ j < 216, g' j = g
    j)
    (hdf : d'.df = d.df)
    (P2 : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr' (fun _ ↦ False) σ' d')
    (hk : ∀ x ∈ blocksE g ba bP, 0 < x.2 → x ∈ σ'.live ∧ ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q) :
    SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr' wins bP l ba σ' g' d' := by
  have he2 : ∀ j < 200, g' j = g j := fun j hj ↦ he j (by omega)
  have hs : ∀ x ∈ blocksE g ba (fillsTo bP (winsB a wins) a.fill t), ∀ q, InRange x.1 x.2 q →
      d'.dmem.get? q = d.dmem.get? q := fun x hx q hq ↦ by
    rw [blocks_fills] at hx
    exact (hk x hx (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _))).2 q hq
  refine ⟨H.base.keep he2 hdf fun q hq ↦ hs (gbOf g) (by simp [blocksE]) q hq,
    by rw [he 94 (by omega), he 95 (by omega)]; exact H.sbuf, (he 214 (by omega)).trans H.rows, ?_, by
      rw [he 94 (by omega)]; exact H.link,
    P2, fun x hx ↦ H.line x (by rw [blocks_ghosts he2] at hx; exact hx), H.bufs.keep he2 (fun x hx h0 ↦ ?_)
        (fun x hx _ ↦ hs x hx)
      (winsAt_of_eq H.bufs.wins fun q hq ↦ hs (g 173, 16 * nCols) (by simp [blocksE]) q hq)⟩
  · rw [he 204 (by omega), he 95 (by omega)]
    exact H.states
  · have hx' : x ∈ blocksE g ba bP := by rw [blocks_fills] at hx; exact hx
    exact ⟨(hk x hx' h0).1, (P2.rt.1.2.1.2.2 x (hk x hx' h0).1).1⟩

/-- What a walk of S4 writes. -/
theorem SG.lim (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (H : SG cold Q rt S σ0 T pool wp
    cell
    sc a cd
    tb
    m0 t fr wins bP l ba σ g st.data)
    (hA : AtT cd m0 A P g st) (hrs : A.rs = rsE) (hq : InLim (A.envAt cd g st.data) limF q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q :=
  inLimF h hA (by rw [hrs]; rfl) (by rw [hrs]; rfl) H.base.base.2.2.2.1 hq

/-- **`SG` across a walk** that writes the frame and `IN_TASK`; each byte that the runtime could give at the start
stays. -/
theorem SG.walk (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data) (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE) {lS : SState}
    (hm : Match (A.envAt cd g st.data) lS st1.data) (hw : writesWithin lS limF = true) (he : ∀ j < 216, g' j = g j) :
    SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g' st1.data ∧
      ∀ q, σ0.own q ∨ Unm m0 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hl : ∀ q, σ0.own q ∨ Unm m0 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)
    exact (H.lim h hA hrs hx).elim hlo.1 hlo.2.1
  refine ⟨H.next he hm.df (H.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso fun q hq ↦
      (H.lim h hA hrs hq).imp_right .inl) fun x hx h0 ↦
    ⟨(H.byte hx (q := x.1) (by simp [InRange, h0])).1, fun q hq ↦ hl q (H.byte hx hq).2.1⟩, hl⟩

/-- **A byte of the cut's regions** is of the start's regions or of a block of the witness's. -/
theorem SG.regs (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data)
    (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE)
    (hAl : A.labels = labs1) {r : Nat} {b : BitVec 64} {n : Nat} (hr : (A.envAt cd g st.data).regions[r]? = some (b, n))
    {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∨ ∃ x ∈ blocksE g ba bP,
        InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  refine (reg_cls hA hrs hAl H.base hr hi).imp_right fun ⟨x, hx, hin⟩ ↦ ⟨x, ?_, hin⟩
  simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [blocksE]

/-- **`free` of the block `y`**, none of the witness's, from a leaf of a walk of S4. -/
theorem SG.free (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data) (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE) (hAl : A.labels = labs1)
    {lf : Leaf} (hstop : lf.stop = .call "free" B.i ∨ lf.stop = .callAt (.label "free") B.i)
    (hok : callT A limF { e := { B := B, call := some "free" } } lf.S = true) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hpB : B.rs.length ≤ pB (σB { B := B, call := some "free" } lf.S) [] A B) {n : Nat} (hn : 216 ≤ n)
    (ho : ∀ p ∈ σB { B := B, call := some "free" } lf.S, n ≤ p.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st1) {y : BitVec 64 × Nat} (hrdi : reg st1.data .rdi = y.1)
    (hy : y ∈ σ.live)
    (hyl : ∀ q, InRange y.1 y.2 q → LooseF σ0 T sc fr' m0 q) (hsub : ∀ b ∈ fr', b ∈ a.taken) (hfr : ∀ b ∈ fr, b ∈ fr')
    (hy0 : y ∈ σ0.live → y ∉ sc.blocks T → y ∈ fr')
    (hline : ∀ i < T, y ≠ lineBlock (l i)) (hne : y ∉ blocksE g ba bP) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 B (fun g' d ↦ ∃ σ2, SG cold Q rt S σ0 T pool wp cell sc a cd
        tb m0
        t
        fr' wins bP l ba σ2 g' d ∧
      ∀ j < n, g' j = g j) g' st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  have hla := H.past.rt.1.2.1
  have he : ∀ j < n, gOf (σB { B := B, call := some "free" } lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦
      gOf_low ho _ hj
  have offS : ∀ {q}, σ0.own q ∨ Unm m0 q → ¬ scratch m0 S q := fun hq hs ↦
    (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)).2.2
      (ProverX64V3Clmul.Trace.scratchRet_of_scratch hs)
  refine free_call (fr2 := fr') h hSr hfree hA (by rw [hrs]; rfl) H.base.base.1 (lim := limF) (fun q hq ↦
      H.lim h hA hrs hq) hstop hok hrsp hpB hl H.past hrdi hy hyl
    hsub hfr hy0 hline (fun r b n hr i hi ↦ ?_) fun σ2 st2 P2 hlive hdf same ↦ ?_
  · refine (H.regs hA hrs hAl hr hi).imp_right fun ⟨x, hx, hin⟩ ↦ ?_
    obtain ⟨b1, b2, -, -⟩ := H.byte hx hin
    exact ⟨offS b2, x, b1, hin, fun e ↦ hne (by rw [← e]; exact hx)⟩
  · refine ⟨σ2, H.next (fun j hj ↦ he j (by omega)) (hdf.trans H.base.base.1.symm) P2 fun x hx h0 ↦ ⟨?_, fun q hq ↦ ?_⟩,
      he⟩
    · rw [hlive]
      exact (List.mem_erase_of_ne fun e ↦ hne (by rw [← e]; exact hx)).2 (H.byte hx (q := x.1) (by
          simp [InRange, h0])).1
    · obtain ⟨b1, b2, b3, b4⟩ := H.byte hx hq
      have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) b2)
      exact same q b3 b4 (offS b2) (fun hx ↦ (H.lim h hA hrs hx).elim hlo.1 hlo.2.1) fun hy' ↦
          live_not_both hla b1 hy (fun e ↦ hne (by rw [← e]; exact hx)) hq hy'

end

end

#guard_axioms SG.walk
#guard_axioms SG.free

end ProverAsm.Layout.X64.Build.S4
