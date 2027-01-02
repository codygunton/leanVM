module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Copy
public import ProverX64V3Clmul.Trace.Append.Body.Resize
public import ProverX64V3Clmul.Trace.Append.Body.Ren
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac
import ProverAsm.Runtime.X64.AllocStop

/-!
# The copy of a table's chunks' pointers (x86-64)

After the resize, a table's dispatch collects its chunks' pointers into `dst`
(`chunks.iter_mut().map(|c| c.as_mut_ptr()).collect()`): `malloc(8 · C)`, then chunk `c`'s pointer (the word at `24 c + 8` of the
chunks' buffer) to `dst[c]`, by a vector loop of 16, one of 4, one at a time, and 4 at a time. The `XOR`, `MUL`, `SET`, `DEREF`
and `JUMP` tables run the same code at other directives (`CopyCuts`). `CopyOk T cc` says that the walks of table `T`'s copy give
the `SET` table's leaves at the directives `cc`; the proof takes only that.

**`copy_spec`**: from the resize's end (`CStart`), under `malloc`'s contract, the machine reaches the job with `dst` a live block
of `8 C` bytes, chunk `c`'s pointer at `8 c` (`CDone`), or a stop. **`copy_spec_r12`** also keeps R12: its value at the start
(`CDoneW`). **`copy_specR`** is both, the registers read through a renaming `ρ` (`Ren.lean`), from the walks read so (`CopyAs`):
the `KECCAK` table's copy is the others' with its registers renamed.

WHAT THE COPY READS. Its walks' regions are the frame, `malloc`'s GOT slot, the pointers' words of the buffer that `AState` names
(the NEW one, `copy_wf`), and `dst`. R12 is not read; its value at the start stays (`copy_spec_r12`).

The labels in the docstrings (`.LBB507_…`) are the `SET` table's; each table has its own at the directives `CopyCuts`.

These are the forms for all six tables. `Trace.Append.CState`, `copy_spec` and their lemmas, of the same names, are the `SET`
table's and keep less of the runtime.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The walks' leaves at a table's directives -/

/-- A stop's directive moved by `f`. -/
def stopTo (f : Nat → Nat) : Stop → Stop
  | .at i => .at (f i)
  | .call l i => .call l (f i)
  | .callAt t i => .callAt t (f i)
  | s => s

/-- A leaf with its stop's directive moved by `f`. -/
def leafAt (f : Nat → Nat) (lf : Leaf) : Leaf := { lf with stop := stopTo f lf.stop }

theorem leafAt_S (f : Nat → Nat) (lf : Leaf) : (leafAt f lf).S = lf.S := rfl

/-- **A copy's directives** in the table's segment: `dst`'s allocation and its return, the loops of 16 and of 4, the remainder, the
loops of 1 and of 4 unrolled, the job. -/
structure CopyCuts where
  dst : Nat
  ret : Nat
  v16 : Nat
  v4 : Nat
  rem : Nat
  s1 : Nat
  s4 : Nat
  job : Nat

/-- The `SET` table's directives as these. -/
def CopyCuts.map (cc : CopyCuts) (i : Nat) : Nat :=
  if i = 55 then cc.dst else if i = 60 then cc.ret else if i = 113 then cc.v16 else if i = 152 then cc.v4 else
  if i = 162 then cc.rem else if i = 175 then cc.s1 else if i = 190 then cc.s4 else if i = 203 then cc.job else i

/-- The copy's cuts: its loops' heads, the remainder, the job. -/
def CopyCuts.cuts (cc : CopyCuts) : List Nat := [cc.v16, cc.v4, cc.rem, cc.s1, cc.s4, cc.job]

/-- **A table's walks of the copy**: the `SET` table's leaves at the directives `cc`, but for the label of `dst`'s failed
allocation. -/
structure CopyOk (T : Tab) (cc : CopyCuts) : Prop where
  dst : run T.seg (jumpTable T.seg) cc.cuts cc.dst dstS = some (dstB.map (leafAt cc.map))
  dstPost : run T.seg (jumpTable T.seg) cc.cuts cc.ret frS =
    some (dstPostB.L0.withStop (.out T.lFail2) :: [dstPostB.L1, dstPostB.L2, dstPostB.L3, dstPostB.L4].map (leafAt cc.map))
  v16 : run T.seg (jumpTable T.seg) cc.cuts cc.v16 v16S = some (v16B.map (leafAt cc.map))
  v4 : run T.seg (jumpTable T.seg) cc.cuts cc.v4 v4S = some (v4B.map (leafAt cc.map))
  rem : run T.seg (jumpTable T.seg) cc.cuts cc.rem frS = some (remB.map (leafAt cc.map))
  s1 : run T.seg (jumpTable T.seg) cc.cuts cc.s1 s1S = some (s1B.map (leafAt cc.map))
  s4 : run T.seg (jumpTable T.seg) cc.cuts cc.s4 s4S = some (s4B.map (leafAt cc.map))
  fail2 : run T.fail2 (jumpTable T.fail2) [] 0 frS = some fail2B
  lFail2 : T.fail2[0]? = some (.label T.lFail2)

/-- **A table's walks of the copy, its registers read through `ρ`** (`WalkAs`): what the proof takes. `CopyOk.as` gives it from the
walks themselves, for no renaming; the `KECCAK` table's copy is the others' with its registers renamed. -/
structure CopyAs [Host] (ρ : RegRen) (T : Tab) (cc : CopyCuts) : Prop where
  abi : ρ.Abi
  dst : WalkAs ρ ρ T.seg cc.dst dstS (dstB.map (leafAt cc.map))
  dstPost : WalkAs ρ ρ T.seg cc.ret frS
    (dstPostB.L0.withStop (.out T.lFail2) :: [dstPostB.L1, dstPostB.L2, dstPostB.L3, dstPostB.L4].map (leafAt cc.map))
  v16 : WalkAs ρ ρ T.seg cc.v16 v16S (v16B.map (leafAt cc.map))
  v4 : WalkAs ρ ρ T.seg cc.v4 v4S (v4B.map (leafAt cc.map))
  rem : WalkAs ρ ρ T.seg cc.rem frS (remB.map (leafAt cc.map))
  s1 : WalkAs ρ ρ T.seg cc.s1 s1S (s1B.map (leafAt cc.map))
  s4 : WalkAs ρ ρ T.seg cc.s4 s4S (s4B.map (leafAt cc.map))
  fail2 : ∃ L, run T.fail2 (jumpTable T.fail2) [] 0 frS = some [L] ∧
    L.stop = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4 ∧ ∃ v, L.S.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0
  lFail2 : T.fail2[0]? = some (.label T.lFail2)

theorem CopyOk.as [Host] {T : Tab} {cc : CopyCuts} (h : CopyOk T cc) : CopyAs .id T cc :=
  ⟨RegRen.id_abi, WalkAs.of_run h.dst, WalkAs.of_run h.dstPost, WalkAs.of_run h.v16, WalkAs.of_run h.v4, WalkAs.of_run h.rem,
    WalkAs.of_run h.s1, WalkAs.of_run h.s4, ⟨_, h.fail2, rfl, _, rfl, by decide⟩, h.lFail2⟩

/-! ## The states -/

section
variable [Host]

/-- **The copy's state**, `i` pointers copied: the resize done (`C` chunks of pointers `cp`), `dst` a
live block of `8 C` bytes at `p`, none of them the buffer's, a chunk's or, but the old buffer's, a
block of the start's; `dst[c] = cp c` for `c < i`. -/
structure CState (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (p : BitVec 64) (i : Nat) (d : DataMem) :
    Prop where
  ast : AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) d
  dst : (p, 8 * chunksOf X.E) ∈ σ.live
  dstOk : ∀ q, InRange p (8 * chunksOf X.E) q → ¬ InRegions (hc.block 24) q ∧
    ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)
  dstNew : ∀ q, InRange p (8 * chunksOf X.E) q → ∀ c < chunksOf X.E, ¬ InRange (cp c) X.cb q
  copied : ∀ c < i, WordAt d (p + BitVec.ofNat 64 (8 * c)) 8 (cp c).toNat

end

section
variable [Host]

/-- The resize's end with a chunk, where the copy starts: `end`'s chunks, RBP the buffer, R13 the chunks' count. -/
def CStart (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + cc.dst) ∧ 0 < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg (ρ.view st.data) .rsp = X.F ∧
    st.data.df = false ∧ reg (ρ.view st.data) .rbp = hc.ptr ∧ reg (ρ.view st.data) .r13 = BitVec.ofNat 64 (chunksOf X.E)

/-- At directive `j` of the copy, `i` pointers copied: the copy's state; RSP the frame, RAX `dst`, R13
the chunks, RBP the buffer; `R` the rest. -/
def CHead (ρ : RegRen) (k j : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (R : BitVec 64 → MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ ∃ σ hc cp, CState rt S m0 K X σ hc cp p i st.data.dmem ∧
    reg (ρ.view st.data) .rsp = X.F ∧ st.data.df = false ∧ reg (ρ.view st.data) .rax = p ∧
    reg (ρ.view st.data) .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg (ρ.view st.data) .rbp = hc.ptr ∧
    R hc.ptr (ρ.view st.data)

/-- The loop of 16 at `i`. -/
def CV16 (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i % 16 = 0 ∧ i + 16 ≤ stopAt 16 (chunksOf X.E) ∧ CHead ρ k cc.v16 rt S m0 K X p i (fun buf d ↦ reg d .r12 = w ∧
    reg d .rdi = BitVec.ofNat 64 i ∧ reg d .rsi = centry buf i + BitVec.ofNat 64 296 ∧
    reg d .rcx = BitVec.ofNat 64 (stopAt 16 (chunksOf X.E)) ∧
    reg d .rdx = BitVec.ofNat 64 (lastBlk 16 (chunksOf X.E))) st

/-- The loop of 4 at `i`. -/
def CV4 (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i % 4 = 0 ∧ i + 4 ≤ stopAt 4 (chunksOf X.E) ∧ CHead ρ k cc.v4 rt S m0 K X p i (fun buf d ↦ reg d .r12 = w ∧
    reg d .rdx = BitVec.ofNat 64 i ∧ reg d .rsi = centry buf i + 8#64 ∧
    reg d .rcx = BitVec.ofNat 64 (stopAt 4 (chunksOf X.E))) st

/-- `.LBB507_248` at `i`. -/
def CRem (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i < chunksOf X.E ∧ CHead ρ k cc.rem rt S m0 K X p i (fun _ d ↦ reg d .r12 = w ∧ reg d .rcx = BitVec.ofNat 64 i) st

/-- The loop of 1 from `i0`, `t` done. -/
def CS1 (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (i0 t : Nat) (st : MachineState) : Prop :=
  i0 < chunksOf X.E ∧ t < (chunksOf X.E - i0) % 4 ∧ CHead ρ k cc.s1 rt S m0 K X p (i0 + t) (fun buf d ↦ reg d .r12 = w ∧
    reg d .rsi = centry buf i0 + 8#64 ∧ reg d .r8 = BitVec.ofNat 64 (3 * t) ∧
    reg d .rdi = BitVec.ofNat 64 (3 * ((chunksOf X.E - i0) % 4)) ∧
    reg d .rdx = BitVec.ofNat 64 (i0 + t) ∧ reg d .rcx = BitVec.ofNat 64 i0) st

/-- The unrolled loop of 4 at `i`. -/
def CS4 (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i < chunksOf X.E ∧ (chunksOf X.E - i) % 4 = 0 ∧ CHead ρ k cc.s4 rt S m0 K X p i (fun buf d ↦ reg d .r12 = w ∧
    reg d .rdx = BitVec.ofNat 64 i ∧ reg d .rcx = centry buf i + BitVec.ofNat 64 80) st

/-- **The pointers copied**, at the job (`.LBB507_254`). -/
def CDone (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (st : MachineState) : Prop :=
  CHead ρ k cc.job rt S m0 K X p (chunksOf X.E) (fun _ _ ↦ True) st

/-- **The pointers copied, R12 kept**: `CDone` with R12 `w`, its value at the copy's start (`copy_spec_r12`). -/
def CDoneW (ρ : RegRen) (cc : CopyCuts) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p w : BitVec 64) (st : MachineState) : Prop :=
  CHead ρ k cc.job rt S m0 K X p (chunksOf X.E) (fun _ d ↦ reg d .r12 = w) st

/-- `CDoneW` forgets R12. -/
theorem CDoneW.done {ρ : RegRen} {cc : CopyCuts} {k : Nat} {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {p w : BitVec 64} {st : MachineState} (h : CDoneW ρ cc k rt S m0 K X p w st) : CDone ρ cc k rt S m0 K X p st := by
  obtain ⟨hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, -⟩ := h
  exact ⟨hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, trivial⟩

end

end

public section

/-- A check of a leaf's writes: back to the `SET` table's leaf, then `decide`. -/
local macro "copy_decide" : tactic =>
  `(tactic| ((try simp only [plain_writesIn, plain_mem, plain_reg, leafAt_S, Leaf.withStop_S]); decide))

/-! ## What the copy keeps -/

section
variable [Host]

/-- **The resize's state survives** a change of memory in bytes `D` of live blocks, none the
buffer's or, but the old buffer's, a block of the start's. -/
theorem AState.of_live {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d d' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) (hy : RHyp S X.F K X.hb) (hk : Kept d d')
    {D : BitVec 64 → Prop} (hag : ∀ q, ¬ D q → d'.get? q = d.get? q)
    (hD : ∀ q, D q → InLive σ q ∧ ¬ InRegions (hc.block 24) q ∧
      ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)) :
    AState rt S m0 K X σ hc cp j len d' := by
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hlow : ∀ q, low X.F S q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hs.rs.lowOk q hq).2.2 (hD q h).1
  have hhd : ∀ q, hdr X.hb q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hs.rs.hdrOk q hq).2.2 (hD q h).1
  have hbuf : ∀ q, InRegions (hc.block 24) q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hD q h).2.1 hq
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt d a 8 v → WordAt d' a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hbuf _ (ha i hi)
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hhd _ (ha i hi)
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by copy_decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hs.rs.of_agree hy hk fun q h1 h2 h3 ↦ hag q fun h ↦ h3 (hD q h).1,
    fun q hq ↦ (hlow q (low_of_frame hy.frame (frame_of_inRange hy.frame hq))).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_, hs.new, hs.blk, hs.ownR, hs.growR,
    fun q hq ↦ (hag q fun h ↦ hq (.inr (.inr (hs.new_w (hD q h).1 (hD q h).2.2)))).trans (hs.same q hq),
    hs.sep, fun c h1 h2 i hi ↦ (hbuf _ (centry_inBlock (by omega) hi hcap)).trans (hs.ents c h1 h2 i hi),
    fun q hn hm ↦ hk q (hs.kept q hn hm), hs.threads, hs.bufAl, hs.newAl⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hag q fun h ↦ (hD q h).2.2 ⟨h1, h2⟩).trans h5⟩

theorem CState.noWrap {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i : Nat} {d : DataMem}
    (h : CState rt S m0 K X σ hc cp p i d) :
    Mapped d p (8 * chunksOf X.E) ∧ NoWrap p (8 * chunksOf X.E) ∧ p ≠ 0 :=
  let h' := h.ast.rs.rt.2.1.2.2 _ h.dst
  ⟨h'.1, h'.2.1, h'.2.2.1⟩

/-- **`dst`'s bytes are `Fresh`**: the runtime's at the resize's start, unmapped there, or the
old buffer's (a block live at the start holds only the old buffer's bytes of `dst`, by `dstOk`). -/
theorem CState.dstFresh {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i : Nat} {d : DataMem}
    (h : CState rt S m0 K X σ hc cp p i d) {q : BitVec 64} (hq : InRange p (8 * chunksOf X.E) q) :
    X.Fresh q := by
  by_cases hb : (p, 8 * chunksOf X.E) ∈ X.σ0.live
  · exact .inr (.inr (Classical.byContradiction fun hn ↦ (h.dstOk q hq).2 ⟨⟨_, hb, hq⟩, hn⟩))
  · exact h.ast.growR _ h.dst hb q hq

/-- **A copying walk's environment is well formed.** -/
theorem copy_wf {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) :
    ({ Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] } : Env).WFRo := by
  have hF := hy.frame
  have hs := h.ast
  have hcap := hs.cap63
  have hcC := hs.capC
  set C := chunksOf X.E
  have hcne : hc.cap ≠ 0 := cap_ne (show 0 < hc.cap.toNat by omega)
  obtain ⟨hbl, hbm, hbnw⟩ := buf_live hs.live hcne
  obtain ⟨hdm, hdnw, -⟩ := h.noWrap
  unfold NoWrap at hbnw hdnw
  have hsrc : (centry hc.ptr i + 8#64).toNat = hc.ptr.toNat + 24 * i + 8 := by
    unfold centry
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat,
      toNat_add_ofNat _ _ (by omega), Nat.add_assoc]
  have hdst : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  -- The source's bytes are the buffer's, the destination's `dst`'s.
  have hsb : ∀ t < 24 * n - 16, InRegions (hc.block 24) (centry hc.ptr i + 8#64 + BitVec.ofNat 64 t) :=
    fun t ht ↦ ⟨(hc.ptr, 24 * hc.cap.toNat), by simp only [VecHdr.block, hcne, ↓reduceIte,
      List.mem_singleton], by
        unfold InRange
        unfold centry
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
          toNat_add_ofNat_sub _ (by omega)]
        omega⟩
  have hdb : ∀ t < 8 * n, InRange p (8 * C) (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) := fun t ht ↦ by
    unfold InRange
    rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
    omega
  have hdl : ∀ t < 8 * n, InLive σ (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) := fun t ht ↦
    ⟨_, h.dst, hdb t ht⟩
  refine Env.wf_of_ro ⟨⟨fun t ht ↦ (hs.rs.lowOk _ (frame_low hF ht)).1, hF.noWrap⟩,
    ⟨fun t ht ↦ (inLive_of_block hs.live (hsb t ht)).mapped hs.rs.rt.2.1, by
      unfold NoWrap; rw [hsrc]; omega⟩,
    ⟨fun t ht ↦ (hdl t ht).mapped hs.rs.rt.2.1, by unfold NoWrap; rw [hdst]; omega⟩, trivial⟩ ?_
  intro r r' b b' m m' hr hne h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hr02 : r = 0 ∨ r = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hfd : Apart (X.F - 8#64) 176 (p + BitVec.ofNat 64 (8 * i)) (8 * n) :=
    frame_apart hF (by omega) fun t ht hl ↦ (hs.rs.lowOk _ hl).2.2 (hdl t ht)
  have hfs : Apart (X.F - 8#64) 176 (centry hc.ptr i + 8#64) (24 * n - 16) :=
    frame_apart hF (by omega) fun t ht hl ↦ (hs.rs.lowOk _ hl).2.2
      (inLive_of_block hs.live (hsb t ht))
  have hds : Apart (p + BitVec.ofNat 64 (8 * i)) (8 * n) (centry hc.ptr i + 8#64) (24 * n - 16) :=
    apart_of_not_inRange (by omega) (by omega) fun t ht hin ↦ by
      have hq := hsb t ht
      rw [addr_of_sub (p + BitVec.ofNat 64 (8 * i)) (centry hc.ptr i + 8#64 + BitVec.ofNat 64 t)] at hq
      exact (h.dstOk _ (hdb _ hin)).1 hq
  rcases hr02 with rfl | rfl <;> cases h1
  · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact hfs
    · exact hfd
  · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
    · exact apart_symm hfd
    · exact hds

/-- **A copying walk's step**: after a walk from the copy's state at `i` whose stores, region 2's only,
are the `n` source words (`copyOk n 0`), the state at `i + n`. -/
theorem CState.step {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d d' : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) {S' : SState}
    (hm : Match { Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] } S' d')
    (hwi : writesIn [2] S' = true) (hok : copyOk n 0 S'.mem = true) :
    CState rt S m0 K X σ hc cp p (i + n) d'.dmem := by
  have hwf := copy_wf hy h hn hin
  set env : Env := { Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] }
  have hs := h.ast
  have hcap := hs.cap63
  have hcC := hs.capC
  set C := chunksOf X.E
  obtain ⟨hdm, hdnw, -⟩ := h.noWrap
  unfold NoWrap at hdnw
  have hdst : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hag : ∀ q, ¬ InRange (p + BitVec.ofNat 64 (8 * i)) (8 * n) q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin'
  have hsub : ∀ q, InRange (p + BitVec.ofNat 64 (8 * i)) (8 * n) q → InRange p (8 * C) q := fun q hq ↦ by
    rw [inRange_iff (by omega), hdst] at hq
    rw [inRange_iff (by omega)]
    omega
  refine ⟨hs.of_live hy (hm.kept_ro hwf) hag fun q hq ↦ ⟨⟨_, h.dst, hsub q hq⟩, h.dstOk q (hsub q hq)⟩,
    h.dst, h.dstOk, h.dstNew, fun c hc' ↦ ?_⟩
  by_cases hci : c < i
  · refine (h.copied c hci).of_agree fun t ht ↦ hag _ fun hin' ↦ ?_
    rw [inRange_iff (by omega), hdst, add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)] at hin'
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, c = i + j := ⟨c - i, by omega⟩
    have hw := copy_words hm hok (b2 := p + BitVec.ofNat 64 (8 * i)) rfl (Nat.le_refl _) (j := j) (by omega)
    rw [add_ofNat_add_ofNat, ← Nat.mul_add, Nat.add_zero] at hw
    have hsrc := hs.ptrs (i + j) (by omega)
    rwa [eval_load (v := (cp (i + j)).toNat) (by
      show WordAt d.dmem (centry hc.ptr i + 8#64 + BitVec.ofNat 64 (24 * j)) 8 _
      have e : centry hc.ptr i + 8#64 + BitVec.ofNat 64 (24 * j) = centry hc.ptr (i + j) + 8#64 := by
        unfold centry
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
          add_ofNat_add_ofNat]
        congr 2
        omega
      rw [e]
      exact hsrc), ofNat_toNat'] at hw

/-- The common part of a copying walk's leaf: the state at `i + n`, the registers kept. -/
theorem copy_leaf {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d d' : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) (hdf : d.df = false) {S' : SState}
    (hm : Match (copyEnv d X.F hc.ptr p i n) S' d') (hwi : writesIn [2] S' = true)
    (hok : copyOk n 0 S'.mem = true) (hsp : S'.reg .rsp = some (.ptr 0 8))
    (hk : ∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) :
    CState rt S m0 K X σ hc cp p (i + n) d'.dmem ∧ reg d' .rsp = X.F ∧ d'.df = false ∧
      ∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], reg d' r = reg d r :=
  ⟨h.step hy hn hin hm hwi hok, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
    fun r hr ↦ hm.regs r _ (hk r hr)⟩

theorem lt64_of_cs {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i : Nat} {d : DataMem}
    (h : CState rt S m0 K X σ hc cp p i d) : chunksOf X.E < 2 ^ 62 := by
  have := h.ast.capC; have := h.ast.cap63; omega

end

/-! ## The walks' steps -/

section
variable [Host] {ρ : RegRen} {T : Tab} {cc : CopyCuts}

/-- **The loop of 16**: to its next step, or past it to `.LBB507_248` or the loop of 4. -/
theorem v16_spec {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i : Nat}
    {st : MachineState} (h : CV16 ρ cc k rt S m0 K X p w i st) :
    Eventually (step1 Host.exe) (fun st' ↦ CV16 ρ cc k rt S m0 K X p w (i + 16) st' ∨
      CRem ρ cc k rt S m0 K X p w (stopAt 16 (chunksOf X.E)) st' ∨
      CV4 ρ cc k rt S m0 K X p w (stopAt 16 (chunksOf X.E)) st') st := by
  obtain ⟨hi16, hle, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdi, hrsi, hrcx, hrdx⟩ := h
  change CState rt S m0 K X σ hc cp p _ (ρ.view st.data).dmem at hcs
  have hC62 := lt64_of_cs hcs
  have hlb := lastBlk_le (k := 16) (C := chunksOf X.E) (by omega)
  have hlb0 := lastBlk_pos (k := 16) (C := chunksOf X.E) (by omega)
  have hsm := stopAt_mod (k := 16) (C := chunksOf X.E)
  have hsC : stopAt 16 (chunksOf X.E) + lastBlk 16 (chunksOf X.E) = (chunksOf X.E) := by
    have := hle; unfold stopAt at this ⊢; omega
  have hwf := copy_wf (n := 16) hy hcs (by omega) (by omega)
  set env := copyEnv (ρ.view st.data) X.F hc.ptr p i 16
  have hb0 := match_ofMachine_ro (m := ρ.view st.data) (regions := copyRegions X.F hc.ptr p i 16) (ro := [1])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [176, 368, 128]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.reg .rsi, 1, 288), (dstA .rdi, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
    trivial trivial
    ⟨by show reg (ρ.view st.data) .rsi = centry hc.ptr i + 8#64 + BitVec.ofInt 64 288
        rw [hrsi, centry_add _ _ _ _ rfl]; rfl,
      dstA_eval hrax hrdi, trivial⟩
  have hm0 : Match env v16S (ρ.view st.data) := { hb0 with vregs := zmm0_ok }
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 16) (.reg .rdi)))).eval env =
      !decide (stopAt 16 (chunksOf X.E) = i + 16) := by
    show (!CmpOp.apply .eq .W64 (reg (ρ.view st.data) .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (reg (ρ.view st.data) .rdi))) = _
    rw [hrcx, hrdi, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 16]
  have hcB : (SBool.cmp .ult .W32 (.reg .rdx) (.lit 5)).eval env = decide (lastBlk 16 (chunksOf X.E) < 5) := by
    show CmpOp.apply .ult .W32 (reg (ρ.view st.data) .rdx) (BitVec.ofNat 64 5) = _
    rw [hrdx, ult32_apply (by omega) (by copy_decide)]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 16 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 16) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = w := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) (by omega) hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine hC.v16 hp hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : stopAt 16 (chunksOf X.E) ≠ i + 16 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx⟩)
    · refine (hm'.regs .rdi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg (ρ.view st.data) .rdi) = _
      rw [hrdi, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 16)) (reg (ρ.view st.data) .rsi) = _
      rw [hrsi, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have he : stopAt 16 (chunksOf X.E) = i + 16 := by simpa using hc2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inr (.inl ⟨by omega, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rcx _ rfl).trans hrcx⟩))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hb5 : ¬ lastBlk 16 (chunksOf X.E) < 5 := by simpa using hc1
    have he : stopAt 16 (chunksOf X.E) = i + 16 := by simpa using hc2
    have h4m := stopAt_mod (k := 4) (C := chunksOf X.E)
    have h4b := lastBlk_le (k := 4) (C := chunksOf X.E) (by omega)
    have h4c : stopAt 4 (chunksOf X.E) + lastBlk 4 (chunksOf X.E) = (chunksOf X.E) := by unfold stopAt; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inr (.inr ⟨by omega, by omega, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      ?_, ?_, ?_⟩))
    · exact (hm'.regs .rdx _ rfl).trans hrcx
    · exact (hm'.regs .rsi _ rfl).trans (centry_sym 8 hrbp hrcx)
    · exact (hm'.regs .rcx _ rfl).trans (stopAt_eval (j := 2) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 2) (C := chunksOf X.E) (by omega); omega) hr13)

/-- **The loop of 4**: to its next step, or past it to `.LBB507_248`. -/
theorem v4_spec {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i : Nat}
    {st : MachineState} (h : CV4 ρ cc k rt S m0 K X p w i st) :
    Eventually (step1 Host.exe) (fun st' ↦ CV4 ρ cc k rt S m0 K X p w (i + 4) st' ∨
      CRem ρ cc k rt S m0 K X p w (stopAt 4 (chunksOf X.E)) st') st := by
  obtain ⟨hi4, hle, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdx, hrsi, hrcx⟩ := h
  change CState rt S m0 K X σ hc cp p _ (ρ.view st.data).dmem at hcs
  have hC62 := lt64_of_cs hcs
  have hsm := stopAt_mod (k := 4) (C := chunksOf X.E)
  have hsC : stopAt 4 (chunksOf X.E) < chunksOf X.E := by
    have := lastBlk_pos (k := 4) (C := chunksOf X.E) (by omega)
    have := hle; unfold stopAt at this ⊢; omega
  have hwf := copy_wf (n := 4) hy hcs (by omega) (by omega)
  set env := copyEnv (ρ.view st.data) X.F hc.ptr p i 4
  have hb0 := match_ofMachine_ro (m := ρ.view st.data) (regions := copyRegions X.F hc.ptr p i 4) (ro := [1])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [176, 80, 32]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
    (bounds := []) (aliases := [(.reg .rsi, 1, 0), (dstA .rdx, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
    trivial trivial
    ⟨by show reg (ρ.view st.data) .rsi = centry hc.ptr i + 8#64 + BitVec.ofInt 64 0
        rw [hrsi, add_ofInt_zero],
      dstA_eval hrax hrdx, trivial⟩
  have hm0 : Match env v4S (ρ.view st.data) := { hb0 with vregs := zmm0_ok }
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .rdx)))).eval env =
      !decide (stopAt 4 (chunksOf X.E) = i + 4) := by
    show (!CmpOp.apply .eq .W64 (reg (ρ.view st.data) .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg (ρ.view st.data) .rdx))) = _
    rw [hrcx, hrdx, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 4]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 4 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 4) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = w := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) (by omega) hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine hC.v4 hp hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : stopAt 4 (chunksOf X.E) ≠ i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_,
      (hm'.regs .rcx _ rfl).trans hrcx⟩)
    · refine (hm'.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg (ρ.view st.data) .rdx) = _
      rw [hrdx, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 4)) (reg (ρ.view st.data) .rsi) = _
      rw [hrsi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have he : stopAt 4 (chunksOf X.E) = i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inr ⟨hsC, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rcx _ rfl).trans hrcx⟩)

/-- **The unrolled loop of 4**: to its next step, or past the last to the job. -/
theorem s4_spec {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i : Nat}
    {st : MachineState} (h : CS4 ρ cc k rt S m0 K X p w i st) :
    Eventually (step1 Host.exe) (fun st' ↦ CS4 ρ cc k rt S m0 K X p w (i + 4) st' ∨
      CDoneW ρ cc k rt S m0 K X p w st') st := by
  obtain ⟨hiC, h4, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdx, hrcx⟩ := h
  change CState rt S m0 K X σ hc cp p _ (ρ.view st.data).dmem at hcs
  have hC62 := lt64_of_cs hcs
  have hin : i + 4 ≤ chunksOf X.E := by omega
  have hwf := copy_wf (n := 4) hy hcs (by omega) hin
  set env := copyEnv (ρ.view st.data) X.F hc.ptr p i 4
  have hm0 : Match env s4S (ρ.view st.data) :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
      trivial trivial
      ⟨by show reg (ρ.view st.data) .rcx = centry hc.ptr i + 8#64 + BitVec.ofInt 64 72
          rw [hrcx, centry_add _ _ _ _ rfl]; rfl,
        dstA_eval hrax hrdx, trivial⟩
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 4) (.reg .rdx)))).eval env =
      !decide (chunksOf X.E = i + 4) := by
    show (!CmpOp.apply .eq .W64 (reg (ρ.view st.data) .r13) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg (ρ.view st.data) .rdx))) = _
    rw [hr13, hrdx, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 4]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 4 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 4) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = w := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) hin hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine hC.s4 hp hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : chunksOf X.E ≠ i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_⟩)
    · refine (hm'.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg (ρ.view st.data) .rdx) = _
      rw [hrdx, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rcx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 4)) (reg (ρ.view st.data) .rcx) = _
      rw [hrcx, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have he : chunksOf X.E = i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    exact .done _ (.inr ⟨rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7⟩)

/-- **`.LBB507_248`**: the pointers left modulo 4 one at a time, or none, to the unrolled loop. -/
theorem rem_spec {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i : Nat}
    {st : MachineState} (h : CRem ρ cc k rt S m0 K X p w i st) :
    Eventually (step1 Host.exe) (fun st' ↦ CS4 ρ cc k rt S m0 K X p w i st' ∨
      CS1 ρ cc k rt S m0 K X p w i 0 st') st := by
  obtain ⟨hiC, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrcx⟩ := h
  change CState rt S m0 K X σ hc cp p _ (ρ.view st.data).dmem at hcs
  have hC62 := lt64_of_cs hcs
  have hF := hy.frame
  let env : Env := Env.ofMachine (ρ.view st.data) [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun t ht ↦ (hcs.ast.rs.lowOk _ (frame_low hF ht)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env frS (ρ.view st.data) := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hrem : (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (reg (ρ.view st.data) .r13))
      (reg (ρ.view st.data) .rcx)) (BitVec.ofNat 64 3)) = BitVec.ofNat 64 ((chunksOf X.E - i) % 4) := by
    rw [hr13, hrcx, rem4_apply (by omega) (by omega)]
  have hc0 : (SBool.cmp .eq .W32 (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rcx))
      (.lit 3)) (.lit 0)).eval env = decide ((chunksOf X.E - i) % 4 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
      (reg (ρ.view st.data) .r13)) (reg (ρ.view st.data) .rcx)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = _
    rw [hrem, eq32_apply (by omega) (by copy_decide)]
  have hja : ((SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not).eval env =
      decide (chunksOf X.E - i < 4) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg (ρ.view st.data) .rcx) (reg (ρ.view st.data) .r13))
      (BitVec.ofNat 64 18446744073709551612) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg (ρ.view st.data) .rcx) (reg (ρ.view st.data) .r13))
        (BitVec.ofNat 64 18446744073709551612)) = _
    rw [hrcx, hr13, ja4_apply hiC (by omega)]
  have hkeep : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] →
      S'.reg .rsp = some (.ptr 0 8) → (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p i d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧ reg d .rax = p ∧
        reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = w := by
    intro S' d hm hmem hsp hk
    have hdm : d.dmem = st.data.dmem := hm.dmem_eq hwf hmem
    exact ⟨hdm ▸ hcs, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
      (hm.regs _ _ (hk .rax (by simp))).trans hrax, (hm.regs _ _ (hk .r13 (by simp))).trans hr13,
      (hm.regs _ _ (hk .rbp (by simp))).trans hrbp, (hm.regs _ _ (hk .r12 (by simp))).trans hr12⟩
  refine hC.rem hp hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [hja] at hc1
    rw [hc0] at hc2
    simp only [decide_eq_true_eq] at hc1 hc2
    omega
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc0] at hc2
    simp only [decide_eq_true_eq] at hc2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hkeep hm' rfl rfl (by copy_decide)
    exact .done _ (.inl ⟨hiC, hc2, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rdx _ rfl).trans hrcx, (hm'.regs .rcx _ rfl).trans (centry_sym 80 hrbp hrcx)⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc0] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hkeep hm' rfl rfl (by copy_decide)
    refine .done _ (.inr ⟨hiC, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rsi _ rfl).trans (centry_sym 8 hrbp hrcx), (hm'.regs .r8 _ rfl).trans rfl, ?_,
      (hm'.regs .rdx _ rfl).trans hrcx, (hm'.regs .rcx _ rfl).trans hrcx⟩)
    refine (hm'.regs .rdi _ rfl).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
      (reg (ρ.view st.data) .r13)) (reg (ρ.view st.data) .rcx)) (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64
      (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (reg (ρ.view st.data) .r13))
      (reg (ρ.view st.data) .rcx)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
    rw [hrem, mul_apply, add_ofNat_apply]
    congr 1
    omega

/-- **The loop of 1**: to its next step, or past the last to the job or the unrolled loop. -/
theorem s1_spec {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i0 t : Nat}
    {st : MachineState} (h : CS1 ρ cc k rt S m0 K X p w i0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ CS1 ρ cc k rt S m0 K X p w i0 (t + 1) st' ∨
      CDoneW ρ cc k rt S m0 K X p w st' ∨
      CS4 ρ cc k rt S m0 K X p w (i0 + (chunksOf X.E - i0) % 4) st') st := by
  obtain ⟨hiC, ht, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrsi, hr8, hrdi, hrdx, hrcx⟩ := h
  change CState rt S m0 K X σ hc cp p _ (ρ.view st.data).dmem at hcs
  have hC62 := lt64_of_cs hcs
  have hin : i0 + t + 1 ≤ chunksOf X.E := by omega
  have hwf := copy_wf (n := 1) hy hcs (by omega) hin
  set env := copyEnv (ρ.view st.data) X.F hc.ptr p (i0 + t) 1
  have hm0 : Match env s1S (ρ.view st.data) :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
      trivial trivial
      ⟨by
          show BinOp.apply .add .W64 (reg (ρ.view st.data) .rsi) (BinOp.apply .mul .W64 (reg (ρ.view st.data) .r8)
            (BitVec.ofNat 64 8)) = centry hc.ptr (i0 + t) + 8#64 + BitVec.ofInt 64 0
          rw [hrsi, hr8, mul_apply, add_apply, add_ofInt_zero, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            add_ofNat_add_ofNat, show 8 + 3 * t * 8 = 24 * t + 8 by omega, centry_shift],
        dstA_eval hrax hrdx, trivial⟩
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 (.lit 3) (.reg .r8)))).eval env =
      !decide (t + 1 = (chunksOf X.E - i0) % 4) := by
    show (!CmpOp.apply .eq .W64 (reg (ρ.view st.data) .rdi) (BinOp.apply .add .W64 (BitVec.ofNat 64 3)
      (reg (ρ.view st.data) .r8))) = _
    rw [hrdi, hr8, add_ofNat_apply, eq_apply (by omega) (by omega)]
    by_cases h : t + 1 = (chunksOf X.E - i0) % 4 <;> simp [h] <;> omega
  have hja : ((SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not).eval env =
      decide (chunksOf X.E - i0 < 4) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg (ρ.view st.data) .rcx) (reg (ρ.view st.data) .r13))
      (BitVec.ofNat 64 18446744073709551612) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg (ρ.view st.data) .rcx) (reg (ρ.view st.data) .r13))
        (BitVec.ofNat 64 18446744073709551612)) = _
    rw [hrcx, hr13, ja4_apply hiC (by omega)]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 1 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i0 + t + 1) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = w := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) hin hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  have hrdx1 : (Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env = BitVec.ofNat 64 (i0 + t + 1) := by
    show BinOp.apply .add .W64 (reg (ρ.view st.data) .rdx) (BitVec.ofNat 64 1) = _
    rw [hrdx, add_ofNat_apply]
  refine hC.s1 hp hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : t + 1 ≠ (chunksOf X.E - i0) % 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inl ⟨hiC, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rsi _ rfl).trans hrsi, ?_, (hm'.regs .rdi _ rfl).trans hrdi,
      (hm'.regs .rdx _ rfl).trans hrdx1, (hm'.regs .rcx _ rfl).trans hrcx⟩)
    refine (hm'.regs .r8 _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3) (reg (ρ.view st.data) .r8) = _
    rw [hr8, add_ofNat_apply]
    congr 1
    omega
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hja] at hc1
    rw [hcA] at hc2
    simp only [decide_eq_true_eq] at hc1
    have he : t + 1 = (chunksOf X.E - i0) % 4 := by simpa using hc2
    have hall : i0 + t + 1 = chunksOf X.E := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    exact .done _ (.inr (.inl ⟨rfl, σ, hc, cp, hall ▸ g1, g2, g3, g4, g5, g6, g7⟩))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hja] at hc1
    rw [hcA] at hc2
    simp only [decide_eq_false_iff_not] at hc1
    have he : t + 1 = (chunksOf X.E - i0) % 4 := by simpa using hc2
    have hall : i0 + t + 1 = i0 + (chunksOf X.E - i0) % 4 := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by copy_decide) (by copy_decide) rfl (by copy_decide)
    refine .done _ (.inr (.inr ⟨by omega, by omega, rfl, σ, hc, cp, hall ▸ g1, g2, g3, g4, g5, g6, g7,
      ?_, ?_⟩))
    · rw [← hall]; exact (hm'.regs .rdx _ rfl).trans hrdx1
    · rw [← hall]; exact (hm'.regs .rcx _ rfl).trans (centry_symx 80 hrbp hrdx1)

/-- `raw_vec::handle_error`'s block (`.LBB507_698`) reaches the stop, RSP the frame's. -/
theorem fail_stop2 {Stp : MachineState → Prop} [AllocEnds Stp] (hC : CopyAs ρ T cc) {k : Nat} (hp : Placed T.fail2 k) {F : BitVec 64}
    {st : MachineState} (hpc : st.pc = Kraken.label! T.lFail2) (hrsp : reg st.data .rsp = F)
    (hmap : Mapped st.data.dmem (F - 8#64) 176) (hnw : NoWrap (F - 8#64) 176) (href : Host.refuses) :
    Eventually (step1 Host.exe) Stp st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 4)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label hC.lFail2)
  obtain ⟨L, hw, hL, v, hv, h0⟩ := hC.fail2
  refine walk_then hp hw hwf.toWFRo ⟨by show L.stop.RetOk env k; rw [hL]; rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro st' ⟨hm1, -, hst⟩
  rw [hL] at hst
  obtain ⟨hpc', -⟩ := hst
  exact .done _ (AllocEnds.alloc (.of_raw hpc' ((hm1.regs .rdi _ hv).trans_ne h0) href))

/-- **`dst`'s allocation** (`.LBB507_230`): `malloc(8 C)`, then by `C` and the overlap of `dst` with
the buffer to the loop of 16, of 4, or `.LBB507_248`; or, the allocation failing, a stop. -/
theorem dst_spec {Stp : MachineState → Prop} [AllocEnds Stp] {k k3 : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : CStart ρ cc k rt S m0 K X st) {w : BitVec 64}
    (hw : reg (ρ.view st.data) .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ p, CV16 ρ cc k rt S m0 K X p w 0 st' ∨ CV4 ρ cc k rt S m0 K X p w 0 st' ∨
      CRem ρ cc k rt S m0 K X p w 0 st' ∨ Stp st') st := by
  obtain ⟨hpc, hC0, σ, hc, cp, hs, hrsp, hdf, hrbp, hr13⟩ := h
  have hF := hy.frame
  have hC62 : chunksOf X.E < 2 ^ 59 := by have := hs.capC; have := hs.cap63; omega
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine (ρ.view st.data) [(X.F - 8#64, 176), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + cc.ret)).toBitVec with roRegions := [1] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun t ht ↦ (hs.rs.lowOk _ (frame_low hF ht)).1
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    have hr1 : r' = 1 := by omega
    subst hr1
    cases h1
    cases h2
    exact frame_apart hF (by copy_decide) fun t ht ↦ hy.got _ (by simp [runtimeSyms]) t ht
  have hm0 : Match env dstS (ρ.view st.data) := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg (ρ.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine hC.dst hp hwf ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro st1 hl1
  have hm1 := hl1.1
  have hld : env.load 1 0 8 = (Kraken.label! "malloc").toBitVec := by
    rw [eval_load (by rw [show env.base 1 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']
  have hrsp1 : rspOf st1.data = X.F - 8#64 :=
    (ρ.view_rsp _).symm.trans ((hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _))
  have hdf1 : st1.data.df = false := hm1.df.trans hdf
  have hd1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    by_cases hin : InRange (X.F - 8#64) 176 q
    · rcases hq with hq | hq
      · exact absurd (low_of_frame hF hin) hq
      · have hfb := hF.fb
        have hhi := hF.hi
        have hlo := hF.lo
        have hi8 : 8 ≤ (q - (X.F - 8#64)).toNat ∧ (q - (X.F - 8#64)).toNat < 176 := by
          rw [inRange_iff (by omega)] at hq
          have h2 := hin
          rw [inRange_iff (by omega)] at h2
          unfold InRange at hin
          rw [BitVec.toNat_sub] at hin ⊢
          omega
        have := hm1.mem 0 _ 176 rfl _ hi8.2
        unfold memByte at this
        simp only [plain_mem, leafAt_S] at this
        rw [show findWrite 0 (q - (X.F - 8#64)).toNat dstB.S0.mem = none by
          rw [show dstB.S0.mem = [⟨0, 0, 8, .retAddr⟩] from rfl]
          simp only [findWrite]
          split
          · omega
          · rfl, ← addr_of_sub] at this
        exact this
    · refine get?_of_unwritten hm1 hwf (rs := [0]) (by copy_decide) fun r hr b sz hb hin' ↦ ?_
      rw [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hin hin'
  have hs1 : AState rt S m0 K X σ hc cp _ _ st1.data.dmem := hs.of_low hy (hm1.kept_ro hwf) hd1
  have hrdi : (reg st1.data .rdi).toNat = 8 * chunksOf X.E := by
    rw [← hC.abi.view_reg st1.data (r := .rdi) rfl, show reg (ρ.view st1.data) .rdi = _ from hm1.regs .rdi _ rfl]
    show (BinOp.apply .mul .W64 (reg (ρ.view st.data) .r13) (BitVec.ofNat 64 8)).toNat = _
    rw [hr13, mul_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hk1 : ∀ r ∈ [Reg64.rbp, .r13], reg (ρ.view st1.data) r = reg (ρ.view st.data) r := fun r hr ↦
    hm1.regs r (.reg r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl)
  have ht : Int64.ofBitVec ((Sym.load 1 0 8).eval env) = Kraken.label! "malloc" := by
    show Int64.ofBitVec (env.load 1 0 8) = _
    rw [hld]
    rfl
  have hstop : Stop.Ok env k st1 (.callAt (.load 1 0 8) cc.ret) :=
    ⟨hl1.2.2.1, (ρ.view_retOf _).symm.trans hl1.2.2.2⟩
  refine callAt_leaf (env := env) hstop (l := "malloc") ht (hmal σ) ⟨hs1.rs.rtPre hy hrsp1, by rw [hrdi]; omega, (.of_push hy.frame.al hrsp1 hdf1)⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨⟨σ', ha⟩, hdf2⟩ := hq
  have hsv := ha.1.1
  obtain ⟨hs2, hnew⟩ := hs1.malloc hy hrsp1 ha
  rw [hrdi] at hnew
  have hcau : reg st2.data .rax = 0 → Host.refuses := fun h0 ↦ ProverAsm.Runtime.cause_of_null ha.2.1 h0
  rw [← hC.abi.view_reg st2.data (r := .rax) rfl] at hnew hcau
  set p := reg (ρ.view st2.data) .rax with hpdef
  have hrsp2' : reg (ρ.view st2.data) .rsp = X.F := by
    rw [ρ.view_rsp]
    show rspOf st2.data = X.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hk2 : ∀ r ∈ [Reg64.rbp, .r13], reg (ρ.view st2.data) r = reg (ρ.view st.data) r :=
    fun r hr ↦ (hC.abi.view_saved hsv.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl)).trans (hk1 r hr)
  let env2 : Env := Env.ofMachine (ρ.view st2.data) [(X.F - 8#64, 176)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨fun t ht ↦ (hs2.rs.lowOk _ (frame_low hF ht)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env2 frS (ρ.view st2.data) := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (ρ.view st2.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp2', fb_add8]
  have hr13' : reg (ρ.view st2.data) .r13 = BitVec.ofNat 64 (chunksOf X.E) := (hk2 .r13 (by simp)).trans hr13
  have hrbp' : reg (ρ.view st2.data) .rbp = hc.ptr := (hk2 .rbp (by simp)).trans hrbp
  have hr12 : reg (ρ.view st2.data) .r12 = w := (hC.abi.view_saved hsv.1 (r := .r12) rfl).trans ((hm1.regs .r12 (.reg .r12) rfl).trans hw)
  have hA : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = decide (p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = _
    rw [and_self_apply, eq_zero_apply]
  have h17 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.lit 17))).eval env2 = !decide (chunksOf X.E < 17) := by
    show (!CmpOp.apply .ult .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 17)) = _
    rw [hr13', ult_apply (by omega) (by copy_decide)]
  have h5 : (SBool.cmp .ult .W64 (.reg .r13) (.lit 5)).eval env2 = decide (chunksOf X.E < 5) := by
    show CmpOp.apply .ult .W64 (reg (ρ.view st2.data) .r13) (BitVec.ofNat 64 5) = _
    rw [hr13', ult_apply (by omega) (by copy_decide)]
  -- The copy's state, nothing copied.
  have hcs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → S'.mem = [] → p ≠ 0 →
      CState rt S m0 K X σ' hc cp p 0 d.dmem := by
    intro S' d hm hmem hp0
    obtain ⟨hpl, hpn⟩ := hnew hp0
    have hdm : d.dmem = st2.data.dmem := hm.dmem_eq hwf2 hmem
    rw [hdm]
    have hcap := hs1.cap63
    have hcC := hs1.capC
    refine ⟨hs2, hpl, fun q hq ↦ ?_, fun q hq c hc hin ↦ ?_, fun c hc' ↦ absurd hc' (by omega)⟩
    · have hq' := (hpn (q - p).toNat hq).2.2.2
      rw [← addr_of_sub p q] at hq'
      exact ⟨fun hb ↦ hq' (inLive_of_block hs1.live hb), fun ⟨h1, h2⟩ ↦ hq' (hs1.fixed q h1 h2).1⟩
    · have hq' := (hpn (q - p).toNat hq).2.2.2
      rw [← addr_of_sub p q] at hq'
      exact hq' ⟨_, hs1.chunks c hc, hin⟩
  have hregs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) → S'.reg .rsp = some (.ptr 0 8) →
      reg d .rsp = X.F ∧ d.df = false ∧ reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧
        reg d .rbp = hc.ptr ∧ reg d .r12 = w := fun hm hk hsp ↦
    ⟨(hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf2, hm.regs _ _ (hk .rax (by simp)),
      (hm.regs _ _ (hk .r13 (by simp))).trans hr13', (hm.regs _ _ (hk .rbp (by simp))).trans hrbp',
      (hm.regs _ _ (hk .r12 (by simp))).trans hr12⟩
  refine hC.dstPost hp hwf2.toWFRo ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- `malloc` failed.
    rintro st3 ⟨hm3, ⟨hc1, -⟩, hpc3⟩
    rw [hA] at hc1
    have h0 : p = 0 := by simpa using hc1
    exact Eventually.mono (fail_stop2 (Stp := Stp) hC hp3 hpc3 ((ρ.view_rsp _).symm.trans ((hm3.regs .rsp _ rfl).trans (fb_add8 X.F)))
      (fun t ht ↦ hm3.kept hwf2 _ (hwf2.mapped 0 _ _ rfl t ht)) hF.noWrap (hcau h0)) fun st h ↦ ⟨p, .inr (.inr (.inr h))⟩
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨-, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by copy_decide) rfl
    exact .done _ ⟨p, .inr (.inr (.inl ⟨hC0, rfl, σ', hc, cp, hcs (d := ρ.view d) hm3 rfl hp0, g1, g2, g3, g4, g5, g6,
      hm3.regs .rcx (.lit 0) rfl⟩))⟩
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨hc17, -, -, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [h17] at hc17
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    have hge : 17 ≤ chunksOf X.E := by simpa using hc17
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by copy_decide) rfl
    have hsm := stopAt_mod (k := 16) (C := chunksOf X.E)
    have hlb := lastBlk_le (k := 16) (C := chunksOf X.E) (by omega)
    refine .done _ ⟨p, .inl ⟨rfl, by unfold stopAt at hsm ⊢; omega, rfl, σ', hc, cp, hcs (d := ρ.view d) hm3 rfl hp0,
      g1, g2, g3, g4, g5, g6, hm3.regs .rdi (.lit 0) rfl, ?_, ?_, ?_⟩⟩
    · refine (hm3.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg (ρ.view st2.data) .rbp) (BitVec.ofNat 64 296) = _
      rw [hrbp', add_apply]
      unfold centry
      rw [add_ofNat_zero]
    · exact (hm3.regs .rcx _ rfl).trans (stopAt_eval (j := 4) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 4) (C := chunksOf X.E) (by omega); omega) hr13')
    · exact (hm3.regs .rdx _ rfl).trans (lastBlk_eval (j := 4) (by omega) (by omega) (by omega) hr13')
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨hc17, -, hc5, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [h5] at hc5
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    have hge : 5 ≤ chunksOf X.E := by simpa using hc5
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by copy_decide) rfl
    have hsm := stopAt_mod (k := 4) (C := chunksOf X.E)
    have hlb := lastBlk_le (k := 4) (C := chunksOf X.E) (by omega)
    refine .done _ ⟨p, .inr (.inl ⟨rfl, by unfold stopAt at hsm ⊢; omega, rfl, σ', hc, cp, hcs (d := ρ.view d) hm3 rfl hp0,
      g1, g2, g3, g4, g5, g6, hm3.regs .rdx (.lit 0) rfl, ?_, ?_⟩)⟩
    · refine (hm3.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg (ρ.view st2.data) .rbp) (BitVec.ofNat 64 8) = _
      rw [hrbp', add_apply]
      unfold centry
      rw [add_ofNat_zero]
    · exact (hm3.regs .rcx _ rfl).trans (stopAt_eval (j := 2) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 2) (C := chunksOf X.E) (by omega); omega) hr13')
  · rintro ⟨d, pc⟩ ⟨hm3, hcs3, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    have hc0 := hcs3.2.2.1
    dsimp only at hc0
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by copy_decide) rfl
    exact .done _ ⟨p, .inr (.inr (.inl ⟨hC0, rfl, σ', hc, cp, hcs (d := ρ.view d) hm3 rfl hp0, g1, g2, g3, g4, g5, g6,
      hm3.regs .rcx (.lit 0) rfl⟩))⟩

/-! ## The loops -/

/-- The unrolled loop of 4, from `i`: to the job. -/
theorem s4_loop {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} :
    ∀ n i, chunksOf X.E - i = n → ∀ st, CS4 ρ cc k rt S m0 K X p w i st →
      Eventually (step1 Host.exe) (CDoneW ρ cc k rt S m0 K X p w) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (s4_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact ih _ (by have := h.1; have := h1.1; omega) (i + 4) rfl st1 h1
    · exact .done _ h1

/-- The loop of 1, from `i0`, `t` done: to the job or the unrolled loop. -/
theorem s1_loop {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i0 : Nat} :
    ∀ n t, (chunksOf X.E - i0) % 4 - t = n → ∀ st, CS1 ρ cc k rt S m0 K X p w i0 t st →
      Eventually (step1 Host.exe) (fun st' ↦ CDoneW ρ cc k rt S m0 K X p w st' ∨
        CS4 ρ cc k rt S m0 K X p w (i0 + (chunksOf X.E - i0) % 4) st') st := by
  intro n
  induction n with
  | zero => intro t hn st h; exact absurd h.2.1 (by omega)
  | succ n ih =>
    intro t hn st h
    refine Eventually.bind (s1_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih (t + 1) (by omega) st1 h1
    · exact .done _ (.inl h1)
    · exact .done _ (.inr h1)

/-- The loop of 4, from `i`: to `.LBB507_248`. -/
theorem v4_loop {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} :
    ∀ n i, stopAt 4 (chunksOf X.E) - i = n → ∀ st, CV4 ρ cc k rt S m0 K X p w i st →
      Eventually (step1 Host.exe) (CRem ρ cc k rt S m0 K X p w (stopAt 4 (chunksOf X.E))) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (v4_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact ih _ (by have := h.2.1; omega) (i + 4) rfl st1 h1
    · exact .done _ h1

/-- The loop of 16, from `i`: to `.LBB507_248` or the loop of 4. -/
theorem v16_loop {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} :
    ∀ n i, stopAt 16 (chunksOf X.E) - i = n → ∀ st, CV16 ρ cc k rt S m0 K X p w i st →
      Eventually (step1 Host.exe) (fun st' ↦ CRem ρ cc k rt S m0 K X p w (stopAt 16 (chunksOf X.E)) st' ∨
        CV4 ρ cc k rt S m0 K X p w (stopAt 16 (chunksOf X.E)) st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (v16_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by have := h.2.1; omega) (i + 16) rfl st1 h1
    · exact .done _ (.inl h1)
    · exact .done _ (.inr h1)

/-- From `.LBB507_248` at `i`: to the job. -/
theorem rem_done {k : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p w : BitVec 64} {i : Nat}
    {st : MachineState} (h : CRem ρ cc k rt S m0 K X p w i st) :
    Eventually (step1 Host.exe) (CDoneW ρ cc k rt S m0 K X p w) st := by
  refine Eventually.bind (rem_spec hC hp hy h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact s4_loop hC hp hy _ i rfl st1 h1
  · refine Eventually.bind (s1_loop hC hp hy _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ h2
    · exact s4_loop hC hp hy _ _ rfl st2 h2

/-- **The chunks' pointers collected into `dst`, R12 kept** (from `CStart`, R12 `w`): `dst` a live block of `8 C` bytes holding
chunk `c`'s pointer at `8 c`, at the job with R12 `w` (`CDoneW`); or a stop (`dst`'s allocation failing). `malloc` keeps R12
(callee-saved, `Saved`); the copy's walks do not write it. The registers are read through `ρ`. -/
theorem copy_specR {Stp : MachineState → Prop} [AllocEnds Stp] {k k3 : Nat} (hC : CopyAs ρ T cc) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime}
    {S : Nat} (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : CStart ρ cc k rt S m0 K X st) {w : BitVec 64}
    (hw : reg (ρ.view st.data) .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ p, CDoneW ρ cc k rt S m0 K X p w st') ∨ Stp st') st := by
  refine Eventually.bind (dst_spec (Stp := Stp) hC hp hp3 hmal hy h hw) fun st1 ⟨p, h1⟩ ↦ ?_
  have lift : ∀ st', CDoneW ρ cc k rt S m0 K X p w st' → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ p, CDoneW ρ cc k rt S m0 K X p w st') ∨ Stp st') st' := fun st' h' ↦ .done _ (.inl ⟨p, h'⟩)
  rcases h1 with h1 | h1 | h1 | h1
  · refine Eventually.bind (v16_loop hC hp hy _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact Eventually.bind (rem_done hC hp hy h2) lift
    · exact Eventually.bind (v4_loop hC hp hy _ _ rfl st2 h2) fun st3 h3 ↦
        Eventually.bind (rem_done hC hp hy h3) lift
  · exact Eventually.bind (v4_loop hC hp hy _ 0 rfl st1 h1) fun st3 h3 ↦
      Eventually.bind (rem_done hC hp hy h3) lift
  · exact Eventually.bind (rem_done hC hp hy h1) lift
  · exact .done _ (.inr h1)

/-- `copy_specR`, no register renamed. -/
theorem copy_spec_r12 {Stp : MachineState → Prop} [AllocEnds Stp] {k k3 : Nat} (hC : CopyOk T cc) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime}
    {S : Nat} (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : CStart .id cc k rt S m0 K X st) {w : BitVec 64}
    (hw : reg st.data .r12 = w) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ p, CDoneW .id cc k rt S m0 K X p w st') ∨ Stp st') st :=
  copy_specR (Stp := Stp) hC.as hp hp3 hmal hy h hw

/-- **The chunks' pointers collected into `dst`** (from `CStart`): `dst`
a live block of `8 C` bytes holding chunk `c`'s pointer at `8 c`, at the job (`CDone`); or a stop
(`dst`'s allocation failing). `copy_spec_r12` without R12. -/
theorem copy_spec {Stp : MachineState → Prop} [AllocEnds Stp] {k k3 : Nat} (hC : CopyOk T cc) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : CStart .id cc k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ p, CDone .id cc k rt S m0 K X p st') ∨ Stp st') st :=
  (copy_specR (Stp := Stp) hC.as hp hp3 hmal hy h rfl).mono fun _ h' ↦ h'.imp_left fun ⟨p, hd⟩ ↦ ⟨p, hd.done⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body
