module

public import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# The loaded image at the commitment's start

`ImageSource` (`Commit/X64/Keep/ImageSource.lean`) is what the commitment's proofs read of the image at their start
`m0`. `CallImage.imageSource` gives it from Prove's image at the entry `m`, cold or warm, and from what the code between
the two states keeps (`RunTo`).

**Open.** No theorem gives `RunTo`: the contracts of the code before the commitment (`ProveExecutionPre`, `BuildPost`)
do not have its clauses. Each clause speaks of the run only, not of the linked file.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches claimOnceSlot)
open ProverAsm.Commit.X64.Keep (ImageAt ImageKept ImageSource RunOff imageBytes)

@[expose] public section

section
variable [Kraken.Labels] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {sc : Scratches}

/-- **What the code from the entry `m` to the commitment's start `m0` keeps**, the runtime from `σ` to `σ0`:

- `same`: the bytes that the image fixes;
- `own`: the runtime took only memory that was not data memory;
- `live`: a new heap block comes from the runtime's memory or from unmapped memory;
- `stack`: the commitment's frame and stack are in the entry's `n` bytes of stack;
- `workers`: the thread-local bytes of a worker, but the dispatcher's, are none that the image fixes. A worker's block
  that is made after the entry comes from the runtime's memory or from unmapped memory (`fixed_new`). -/
structure RunTo (σ : RtState) (n : Nat) (m : MachineData) (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches)
    (m0 : MachineData) : Prop where
  same : ∀ q, InRegions proveImage.fixed q → m0.dmem.get? q = m.dmem.get? q
  own : ∀ q, σ0.own q → σ.own q ∨ (m.dmem.get? q).isNone
  live : ∀ b ∈ σ0.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone
  stack : ∀ q, scratch m0 S q ∨ Fragment.InFrag m0 2888 q → scratchRet m n q
  workers : ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImage.fixed q

/-- **The runtime's memory and unmapped memory at the entry hold no byte that the image fixes.** -/
theorem fixed_new (h : HeldApart proveImage σ tb n unit R buf cap m) {q : BitVec 64}
    (hq : σ.own q ∨ (m.dmem.get? q).isNone) : ¬ InRegions proveImage.fixed q := fun ⟨r, hr, hin⟩ => by
  obtain ⟨hmap, hoff⟩ := h.held r (List.mem_append_left _ hr)
  rcases hq with hq | hq
  · exact (hoff q hin).1 hq
  · have hm := BarFix.mapped hmap hin
    rw [Option.isNone_iff_eq_none.mp hq] at hm
    cases hm

/-- A region that the image fixes is off the dispatcher's `SCRATCH` and `WORKER_ID`. -/
theorem fixed_cells (h : HeldApart proveImage σ tb n unit R buf cap m) (ho : ScratchDtpoff off)
    {r : BitVec 64 × Nat} (hr : r ∈ proveImage.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRange (scratchCell tb off) scratchCellBytes q ∧ ¬ InRange (tb + addrOf workerIdDtpoffLabel) 8 q := by
  have hs : (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals := by decide +kernel
  have hw : (workerIdDtpoffLabel, 8) ∈ proveImage.locals := by decide +kernel
  refine ⟨fun hx => ?_, h.cellsOff r (List.mem_append_left _ hr) _ (List.mem_map.mpr ⟨_, hw, rfl⟩) q hq⟩
  unfold scratchCell at hx
  rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from ho] at hx
  exact h.cellsOff r (List.mem_append_left _ hr) _ (List.mem_map.mpr ⟨_, hs, rfl⟩) q hq hx

/-- **A region that the image fixes, in the run** (`RunOff`). -/
theorem RunTo.runOff (hR : RunTo σ n m S σ0 T sc m0) (h : HeldApart proveImage σ tb n unit R buf cap m)
    (ho : ScratchDtpoff off) (ht : sc.tbs 0 = tb) (hoff : sc.off = off) {r : BitVec 64 × Nat}
    (hr : r ∈ proveImage.fixed) : RunOff S σ0 T sc m0 r where
  stack q hq := by
    have hc := ((h.held r (List.mem_append_left _ hr)).2 q hq).2.2
    exact ⟨fun hx => hc (.inr (.inr (.inr (hR.stack q (.inl hx))))),
      fun hx => hc (.inr (.inr (.inr (hR.stack q (.inr hx)))))⟩
  heap q hq := by
    have hl := ((h.held r (List.mem_append_left _ hr)).2 q hq).2.1
    refine ⟨fun hx => fixed_new h (hR.own q hx) ⟨r, hr, hq⟩, fun b hb hin => ?_⟩
    exact (hR.live b hb).elim (fun hb => hl b hb hin) fun hn => fixed_new h (hn q hin) ⟨r, hr, hq⟩
  tls q hq i hi hx := by
    by_cases h0 : 0 < i
    · exact hR.workers i h0 hi q hx ⟨r, hr, hq⟩
    · obtain rfl : i = 0 := by omega
      obtain ⟨h1, h2⟩ := fixed_cells h ho hr hq
      rcases hx with hx | hx | hx
      · rw [ht, hoff] at hx; exact h1 hx
      · rw [ht] at hx; exact h2 hx
      · exact absurd hx.1 (Nat.lt_irrefl 0)

/-- The bytes that `ImageAt` states are among those that the image fixes. -/
theorem imageBytes_fixed {r : BitVec 64 × Nat} (hr : r ∈ imageBytes) : r ∈ proveImage.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (absorb_mem ht)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact got_fixed errno_mem
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact tls_fixed scratch_mem
      · obtain rfl := List.mem_singleton.mp hr
        exact jump_fixed runClosure_jump

/-- **`ImageSource` at the commitment's start**, from Prove's image at the entry and `RunTo`. The commitment's scratches
have the entry's thread block `tb` and offset `off`, and `cell` is the dispatcher's `WORKER_ID`, as `PoolReady` says. -/
theorem CallImage.imageSource (h : CallImage proveImage σ tb off n unit R buf cap m)
    (hR : RunTo σ n m S σ0 T sc m0) (ht : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hc : cell = tb + addrOf workerIdDtpoffLabel) : ImageSource S σ0 T cell sc m0 := by
  have run : ∀ {r : BitVec 64 × Nat}, r ∈ proveImage.fixed → RunOff S σ0 T sc m0 r := fun hr =>
    hR.runOff h.held h.loader.scratch ht hoff hr
  refine ⟨(imageAt_of h.link h.file h.loader h.held T).of_same fun r hr q hq =>
    hR.same q ⟨r, imageBytes_fixed hr, hq⟩, ?_⟩
  exact {
    tab := fun t ht' _ => run (table_fixed (absorb_mem ht'))
    slot := run (slot_fixed claim_mem)
    errnoOne := fun _ => run (got_fixed errno_mem)
    errnoCell := fun _ q hq hx => (fixed_cells h.held h.loader.scratch (got_fixed errno_mem) hq).2 (hc ▸ hx)
    index := run (tls_fixed scratch_mem)
    runJt := run (jump_fixed runClosure_jump)
    dtpoff := by rw [hoff]; exact h.loader.scratch
    inTask := by rw [ht]; exact h.held.inTaskImage T
    inTaskIndex := by rw [ht]; exact h.held.inTask_index
    inTaskRunJt := by rw [ht]; exact h.held.inTask_runJt
    inTaskRead := by rw [ht]; exact h.held.inTask_read }

end

end

#guard_axioms fixed_new
#guard_axioms RunTo.runOff
#guard_axioms CallImage.imageSource

end ProverAsm.Contract.Prove.EntryImage
