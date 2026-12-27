module

public import ProverAsm.Contract.Prove.HoldEntry
public import ProverAsm.Contract.Prove.ImageCommit
import ProverAsm.Heavy

/-!
# The bytes that the commitment reads of the image, held from Prove's entry

`commitHeld` are the read-only bytes that the commitment's `ImageSource` speaks of, and `runHeld` has the dispatcher's
`IN_TASK` byte beside them, which stays as at the entry until the first dispatch.

- `imageOff_of_image`: at the entry, Prove's image has these bytes at their place (`ImageOff`), which
  `entry_held_spec` asks. One premise remains, on addresses: `start`'s static data and the entry's jump table are
  other objects of the linked file.
- `imageSource_of_held`: at the commitment's start, `Held` gives `ImageSource`. It asks less than `RunTo`: it speaks of
  the bytes `commitHeld` only, not of all that the image fixes.
- `Held.step`: a stage whose new memory and writes are in a set `N` holds the bytes outside `N`. So a stage that gives
  a `RunSeg` holds these bytes, with `N` its `HeapByte`s.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches claimOnceSlot)
open ProverAsm.Commit.X64.Keep (ImageAt ImageKept ImageSource RunOff)
open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverX64V3Clmul.Shim (EntryHyp frameSize staticRegions)

@[expose] public section

theorem inRange_offset {a : BitVec 64} {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

section
variable [Kraken.Labels] {F F' : BitVec 64 → Prop} {d₀ d : DataMem} {S : Nat} {σ σ' : RtState} {m m' : MachineData}

omit [Kraken.Labels] in
theorem _root_.ProverAsm.Runtime.Held.mono (h : Held F d₀ σ d) (hs : ∀ q, F' q → F q) : Held F' d₀ σ d :=
  ⟨fun q hq ↦ h.same q (hs q hq), fun q hq ↦ h.mapped q (hs q hq), fun q hq ↦ h.own q (hs q hq),
    fun b hb i hi hf ↦ h.live b hb i hi (hs _ hf)⟩

theorem _root_.ProverAsm.Runtime.HeldAt.mono (h : HeldAt F d₀ S σ m) (hs : ∀ q, F' q → F q) : HeldAt F' d₀ S σ m :=
  { toHeld := h.toHeld.mono hs
    stack := fun q hq ↦ h.stack q (hs q hq)
    got := fun l hl i hi hf ↦ h.got l hl i hi (hs _ hf) }

omit [Kraken.Labels] in
/-- **A stage holds the bytes `F`** if the runtime's memory and the live blocks after it, and the bytes that it writes,
are in a set `N` that has none of `F`. For a `RunSeg`, `N` is `HeapByte` at the stage's start. -/
theorem _root_.ProverAsm.Runtime.Held.step {N : BitVec 64 → Prop} {d' : DataMem} (hF : Held F d₀ σ d)
    (hN : ∀ q, F q → ¬ N q) (hown : ∀ q, σ'.own q → N q) (hlive : ∀ b ∈ σ'.live, ∀ q, InRange b.1 b.2 q → N q)
    (hs : SameOutside d d' N) : Held F d₀ σ' d' :=
  ⟨fun q hq ↦ (hs q (hN q hq)).trans (hF.same q hq), hF.mapped, fun q hq ho ↦ hN q hq (hown q ho),
    fun b hb _ hi hq ↦ hN _ hq (hlive b hb _ (inRange_offset hi))⟩

/-! ## The bytes -/

/-- The regions of the image that `ImageSource` speaks of: `absorb`'s tables but `keccak_f`'s round constants, the GOT
slot of `__errno_location`, `SCRATCH`'s `tls_index`, the jump table of the gathered pass's job, and the `call_mut` slot
of the sink's closure. -/
def commitRegions : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (absorbTables.filter fun t ↦ t.1 != ProverAsm.Statement.Keccak.rcLabel) ++
    [(gotAddr "__errno_location", 8), (addrOf scratchTlsIndexLabel, 16), (addrOf ".LJTI627_0", 16), claimOnceSlot]

/-- **The read-only bytes that the commitment asks of the image.** -/
def commitHeld (q : BitVec 64) : Prop := InRegions commitRegions q

/-- **The bytes held until the first dispatch**: `commitHeld`, and the byte `IN_TASK` of the thread's block at `tb`. -/
def runHeld (tb : BitVec 64) (q : BitVec 64) : Prop := commitHeld q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q

theorem table_region {t : Label × List UInt8} (ht : t ∈ absorbTables) (hl : t.1 ≠ ProverAsm.Statement.Keccak.rcLabel) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ commitRegions :=
  List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr hl⟩, rfl⟩)

theorem errno_region : (gotAddr "__errno_location", 8) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem index_region : (addrOf scratchTlsIndexLabel, 16) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem runJt_region : (addrOf ".LJTI627_0", 16) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem claim_region : claimOnceSlot ∈ commitRegions := List.mem_append_right _ (by simp)

theorem commitRegions_fixed {r : BitVec 64 × Nat} (hr : r ∈ commitRegions) : r ∈ proveImage.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (absorb_mem (List.mem_filter.mp ht).1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact got_fixed errno_mem
    · exact tls_fixed scratch_mem
    · exact jump_fixed runClosure_jump
    · exact slot_fixed claim_mem

theorem commitHeld_fixed {q : BitVec 64} (h : commitHeld q) : InRegions proveImage.fixed q :=
  let ⟨r, hr, hin⟩ := h; ⟨r, commitRegions_fixed hr, hin⟩

/-- **`IN_TASK` is as at the entry** while `runHeld` is held. -/
theorem held_inTask {tb : BitVec 64} (h : Held (runHeld tb) d₀ σ d) {v : Nat}
    (h0 : ProverAsm.Runtime.WordAt d₀ (tb + addrOf inTaskDtpoffLabel) 1 v) :
    ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 v :=
  h0.of_agree fun _ hk ↦ h.same _ (.inr (ProverAsm.Runtime.inRange_add hk))

end

/-! ## At the entry -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input}
  {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}

omit [Host] in
/-- The bytes of a list of words that lie in `R`. -/
theorem words_area {d : DataMem} {a : BitVec 64} {ws : List Nat} (h : ProverAsm.Statement.WordsAt R d a ws) {i : Nat}
    (hi : i < 8 * ws.length) : R (a + BitVec.ofNat 64 i) := by
  have hl : i % 8 < (ProverAsm.Statement.leBytes 8 (ws[i / 8]'(by omega))).length := by
    simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range]
    omega
  have h1 := (h.2 (i / 8) (by omega)).2.2 (i % 8) hl
  rwa [ProverAsm.Statement.at', ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at h1

/-- The hint map's jump table is one of `start`'s statics. -/
theorem hjt_static : (b.hjt, 64) ∈ staticRegions := by
  unfold staticRegions ProverX64V3Clmul.Shim.startRo
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))

/-- **The held bytes at Prove's entry**, from its image. The premise `hst` is on addresses of the linked file: the held
bytes are in no static that `start` reads and not in the entry's jump table. -/
theorem imageOff_of_image (he : EntryHyp b x R)
    (h : CallImage proveImage b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hst : ∀ r ∈ (b.jt, 20) :: staticRegions, ∀ q, runHeld tb q → ¬ InRange r.1 r.2 q) :
    ImageOff b (runHeld tb) R := by
  have hcell : (tb + addrOf inTaskDtpoffLabel, 1) ∈ proveImage.cells tb :=
    List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), by decide +kernel, rfl⟩
  have hrun : ∀ q, runHeld tb q → (b.m0.dmem.get? q).isSome ∧ OffRun b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0 q := by
    rintro q (⟨r, hr, hq⟩ | hq)
    · obtain ⟨h1, h2⟩ := h.held.held r (List.mem_append_left _ (commitRegions_fixed hr))
      exact ⟨BarFix.mapped h1 hq, h2 q hq⟩
    · obtain ⟨h1, h2⟩ := h.held.cells _ hcell
      exact ⟨BarFix.mapped h1 hq, h2 q hq⟩
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ runHeld tb (gotAddr l + BitVec.ofNat 64 i) := by
    rintro l hl i hi (⟨r, hr, hq⟩ | hq)
    · exact h.link.got r (List.mem_append_left _ (commitRegions_fixed hr)) l hl i hi hq
    · exact h.held.cellsGot _ hcell l hl i hi hq
  have hstat : ∀ r ∈ (b.jt, 20) :: staticRegions, ∀ i < r.2, ¬ runHeld tb (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi hq ↦ hst r hr _ hq (inRange_offset hi)
  refine ⟨fun q hq ↦ (hrun q hq).1, fun q hq ↦ (hrun q hq).2.1,
    fun l hl i hi hq ↦ (hrun _ hq).2.2.1 l hl (inRange_offset hi), fun o ho i hi hq ↦ ?_, hgot,
    fun i hi ↦ hstat (b.hjt, 64)
      (List.mem_cons_of_mem _ hjt_static) i hi, fun r hr ↦ hstat r (List.mem_cons_of_mem _ hr),
    fun q hR hq ↦ (hrun q hq).2.2.2 (.inl hR)⟩
  have hc := (hrun _ hq).2.2.2
  simp only [ProverX64V3Clmul.Shim.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · refine hc (.inr (.inr (.inr ?_)))
    rw [scratchRet, show rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S by
  rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub], Nat.add_comm frameSize]
    exact inRange_offset hi
  · obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
    refine hc (.inl (words_area hw ?_))
    have h6 : (ProverAsm.Statement.publicInputWords x.input).length = 6 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil, h6]
    exact hi
  · exact hc (.inr (.inl (inRange_offset hi)))
  · exact hstat (b.jt, 20) List.mem_cons_self i hi hq
  · exact hc (.inr (.inr (.inl (by rw [Nat.one_mul]; exact inRange_offset hi))))

/-- **From Prove's entry to `prove_execution`'s, the bytes that the commitment reads of the image are held, and
`IN_TASK`
is as at the entry**: `entry_execution_held` for the bytes `runHeld`, their place at the entry from Prove's image. -/
theorem entry_image_held {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
    {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {Sc k : Nat} (he : EntryHyp b x R) (h : CallImage proveImage b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hst : ∀ r ∈ (b.jt, 20) :: staticRegions, ∀ q, runHeld tb q → ¬ InRange r.1 r.2 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hp' : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hstart : ProverX64V3Clmul.Shim.StartSpec PR (b.rt.hold (runHeld tb) b.m0.dmem) b.S (fun _ ↦ False))
    (hex : ExecuteWithSpec PR C XR (b.rt.hold (runHeld tb) b.m0.dmem) Sc x)
    (hpe : ProveExecutionHeld (runHeld tb) b.m0.dmem PR C XR b.rt Sc x) (hmc : MemcpySpec Sc)
    (hfree : FreeSpec b.rt Sc) (hS : Sc + 1024 ≤ b.S) (hfree' : FreeSpec b.rt b.S)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec PR b.rt b.S) (hmemcpy : MemcpySpec b.S) :
    Eventually (step1 Host.exe) (ProverX64V3Clmul.Shim.Final C b x) ⟨b.m0, Host.addrOf b.k⟩ :=
  entry_execution_held he (imageOff_of_image he h hst) hp hp' hstart hex hpe hmc hfree hS hfree' hdrop hmemcpy

end

/-! ## At the commitment's start -/

section
variable [Kraken.Labels] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {sc : Scratches}

/-- **What the run gives at the commitment's start `m0`**, with the bytes that the commitment reads of the image held
from the entry `m`:

- `held`: they are as at the entry, none of the runtime's and in no live heap block;
- `stack`: they are not in the commitment's stack and frame;
- `workers`: they are not in a worker's thread-local bytes. -/
structure HeldTo (m : MachineData) (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) : Prop where
  held : Held commitHeld m.dmem σ0 m0.dmem
  stack : ∀ q, commitHeld q → ¬ scratch m0 S q ∧ ¬ Fragment.InFrag m0 2888 q
  workers : ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ commitHeld q

/-- **The clause on the stack**, from `HeldAt` at the entry `mx` of the function whose stack has the commitment's. -/
theorem HeldTo.of_at {σx : RtState} {mx : MachineData} {Sx : Nat} (hx : HeldAt commitHeld m.dmem Sx σx mx)
    (h : Held commitHeld m.dmem σ0 m0.dmem)
    (hs : ∀ q, scratch m0 S q ∨ Fragment.InFrag m0 2888 q → scratchRet mx Sx q)
    (hw : ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ commitHeld q) : HeldTo m S σ0 T sc m0 :=
  ⟨h, fun q hq ↦ ⟨fun hx' ↦ hx.stack q hq (hs q (.inl hx')), fun hx' ↦ hx.stack q hq (hs q (.inr hx'))⟩, hw⟩

/-- **The linked file's part, in memory that keeps the held bytes.** -/
theorem imageAt_held {d d' : DataMem} (h : ImageAt T d) (hs : ∀ q, commitHeld q → d'.get? q = d.get? q) :
    ImageAt T d' := by
  have hidx : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q → d'.get? q = d.get? q :=
    fun q hq ↦ hs q ⟨_, index_region, hq⟩
  exact { h with
    runJt := ⟨h.runJt.1, fun i hi ↦ by
      obtain ⟨v, hw, he⟩ := h.runJt.2 i hi
      have hi' : i < 4 := hi
      refine ⟨v, hw.of_agree fun k hk ↦ ?_, he⟩
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hs _ ⟨_, runJt_region, ProverAsm.Runtime.inRange_add (by omega)⟩⟩
    tab := fun t ht hl ↦ ⟨⟨fun i hi ↦ (hs _ ⟨_, table_region ht hl, ProverAsm.Runtime.inRange_add hi⟩).trans
      ((h.tab t ht hl).1.1 i hi), (h.tab t ht hl).1.2⟩, (h.tab t ht hl).2⟩
    errnoOne := fun hT ↦ ⟨fun i hi ↦ by
      rw [hs _ ⟨_, errno_region, ProverAsm.Runtime.inRange_add hi⟩]
      exact (h.errnoOne hT).1 i hi, (h.errnoOne hT).2⟩
    index := ⟨fun i hi ↦ by
      rw [hidx _ (ProverAsm.Runtime.inRange_add hi)]
      exact h.index.1 i hi, h.index.2.1, h.index.2.2.of_agree fun i hi ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact hidx _ (ProverAsm.Runtime.inRange_add (by omega))⟩ }

/-- **`ImageSource` at the commitment's start**, from Prove's image at the entry `m` and `HeldTo`. -/
theorem imageSource_of_held (h : CallImage proveImage σ tb off n unit R buf cap m) (hR : HeldTo m S σ0 T sc m0)
    (ht : sc.tbs 0 = tb) (hoff : sc.off = off) (hc : cell = tb + addrOf workerIdDtpoffLabel) :
    ImageSource S σ0 T cell sc m0 := by
  have run : ∀ {r : BitVec 64 × Nat}, r ∈ commitRegions → RunOff S σ0 T sc m0 r := fun {r} hr ↦
    { stack := fun q hq ↦ hR.stack q ⟨r, hr, hq⟩
      heap := fun q hq ↦ ⟨hR.held.own q ⟨r, hr, hq⟩, fun b hb ↦ hR.held.not_live hb ⟨r, hr, hq⟩⟩
      tls := fun q hq i hi hx ↦ by
        by_cases h0 : 0 < i
        · exact hR.workers i h0 hi q hx ⟨r, hr, hq⟩
        · obtain rfl : i = 0 := by omega
          obtain ⟨h1, h2⟩ := fixed_cells h.held h.loader.scratch (commitRegions_fixed hr) hq
          rcases hx with hx | hx | hx
          · rw [ht, hoff] at hx; exact h1 hx
          · rw [ht] at hx; exact h2 hx
          · exact absurd hx.1 (Nat.lt_irrefl 0) }
  refine ⟨imageAt_held (imageAt_of h.link h.file h.loader h.held T) hR.held.same, ?_⟩
  exact {
    tab := fun t ht' hl ↦ run (table_region ht' hl)
    slot := run claim_region
    errnoOne := fun _ ↦ run errno_region
    errnoCell := fun _ q hq hx ↦ (fixed_cells h.held h.loader.scratch (got_fixed errno_mem) hq).2 (hc ▸ hx)
    index := run index_region
    runJt := run runJt_region
    dtpoff := by rw [hoff]; exact h.loader.scratch
    inTask := fun n ↦ by rw [ht]; exact h.held.inTaskImage n
    inTaskIndex := by rw [ht]; exact h.held.inTask_index
    inTaskRunJt := by rw [ht]; exact h.held.inTask_runJt
    inTaskRead := by rw [ht]; exact h.held.inTask_read }

end

end

#guard_axioms ProverAsm.Runtime.Held.step
#guard_axioms imageOff_of_image
#guard_axioms entry_image_held
#guard_axioms HeldTo.of_at
#guard_axioms imageSource_of_held

end ProverAsm.Contract.Prove.EntryImage
