module

public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Layout.X64.Frag.Spec
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Heavy

/-!
# The image's bytes across `layout_of` and `drop_glue::<Trace>` in `prove_execution`

- `dropTrace_held` (directive 2656): the bytes `F` are held after `drop_glue::<Trace>`, from its contract: it frees live
  blocks only, and adds none.
- `layoutOfFrag_held` (directives 69 to 118): the fragment's contract at `rt`, with the bytes `F` held at its two ends.
  The contract of the fragment says that the blocks live at its start stay live. It does not say where a new live block
  comes from. So this is the fragment's theorem at the runtime `rt.hold F d₀`, and the premise on `layout_of` is its
  contract there. The fragment does not dispatch: the pool's parameters are taken for no worker.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## `drop_glue::<Trace>` -/

theorem mem_of_foldl_erase {b : BitVec 64 × Nat} :
    ∀ (bs l : List (BitVec 64 × Nat)), b ∈ bs.foldl List.erase l → b ∈ l
  | [], _, h => h
  | _ :: bs, _, h => List.mem_of_mem_erase (mem_of_foldl_erase bs _ h)

section
variable [Host] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat}

/-- **`drop_glue::<Trace>` holds the bytes `F`.** -/
theorem dropTrace_held (h : DropTraceSpec rt S) (σ : RtState) :
    SpecOrStop (Kraken.label! dropTraceLabel) (fun m ↦ DropTracePre rt S σ m ∧ HeldAt F d₀ S σ m)
      (fun m m' ↦ ∃ σ', RtPostRel rt S σ σ' (InRegions (traceBlocks m.dmem (reg m .rdi)))
          (InRegions (traceBlocks m.dmem (reg m .rdi))) m m' ∧
        σ'.live = (traceBlocks m.dmem (reg m .rdi)).foldl List.erase σ.live ∧ m'.df = false ∧ Held F d₀ σ' m'.dmem) :=
  fun m ⟨hp, hF⟩ ↦ (h σ m hp).mono fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', h1, h2, h3⟩ ↦
    ⟨a, b, σ', h1, h2, h3.1, RtPostRel.held h1 hF
      (fun _ hq ⟨r, hr, hin⟩ ↦ hF.not_live (hp.2.2.2.2.2 r hr).1 hq hin)
      fun r hr ↦ hF.live r (mem_of_foldl_erase _ _ (h2 ▸ hr))⟩

end

/-! ## `layout_of` -/

section
variable [Kraken.Labels] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat} {σ σ' : RtState}
  {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {loc : LayoutOfLoc} {m m' : MachineData} {W : BitVec 64 → Prop}

/-- The bytes `F` are off the statics that a dispatch reads: `TOPOLOGY`, `POOL`, the dispatcher's `WORKER_ID` and
`GLOBAL_PANIC_COUNT`. -/
def OffStatics (F : BitVec 64 → Prop) (cell : BitVec 64) : Prop :=
  ∀ q, F q → ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q)

/-- **The fragment's entry at the runtime that holds `F`**, with no worker: `F` is off the frame and off the regions. -/
theorem layoutOfFragPre_hold (h : LayoutOfFragPre rt S σ pool wp cell T sc loc m) (hF : HeldAt F d₀ S σ m)
    (hst : OffStatics F cell)
    (hfr : ∀ i < loc.frameBytes + 8, ¬ F (off (rspOf m - BitVec.ofNat 64 8) i))
    (hrg : ∀ r ∈ [(loc.layout m, 208), (loc.rowsArg m, 48), (loc.result m, 16)] ++ loc.reads m, ∀ i < r.2,
      ¬ F (off r.1 i)) :
    LayoutOfFragPre (rt.hold F d₀) S (σ.hold F) pool wp cell 0 sc loc m := by
  obtain ⟨h1, h2, ⟨f1, f2, f3, f4, ⟨-, s2, s3, s4, -, -⟩, f6, -, f8⟩, h4, h5, h6, ⟨h7, h7'⟩, h8, h9, h10, h11⟩ := h
  have hreg : ∀ q, ¬ InRegions (sc.regions 0) q := fun q ⟨r, hr, _⟩ ↦ by
    simp [Scratches.regions] at hr
  have hw : ∀ q, ¬ WorkerMem (σ.hold F) wp 0 sc.tbs m.dmem q := fun q hx ↦ by
    rcases hx with ⟨i, hi, _⟩ | ⟨hx, _⟩ <;> omega
  refine ⟨h1, h2, ⟨f1, f2, f3, fun i hi ↦ ⟨fun ho ↦ ho.elim (f4 i hi).1 (hfr i hi), hreg _⟩,
    ⟨fun q hx ↦ by have := hx.1; omega, s2, s3, fun q hx ↦ ?_, fun hx ↦ by omega, fun hx ↦ by omega⟩, f6,
    fun q _ ↦ hreg q, f8⟩, h4.hold hF, h5, h6,
    ⟨fun r hr ↦ ⟨(h7 r hr).1, fun i hi ho ↦ ho.elim ((h7 r hr).2.1 i hi) (hrg r hr i hi), (h7 r hr).2.2⟩, h7'⟩, h8, h9,
    h10, h11⟩
  have hx0 := (hx.resolve_right (hw q)).resolve_left fun hx ↦ by have := hx.1; omega
  obtain ⟨g1, g2, g3, g4⟩ := s4 q (.inl (.inr hx0))
  refine ⟨g1, fun ho ↦ ho.elim g2 fun hf ↦ hst q hf hx0, g3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact hreg q ⟨r, hr, hin⟩
  · exact g4 ⟨r, List.mem_append_right _ hr, hin⟩

/-- **What a fragment at the runtime that holds `F` leaves, at `rt`**, with `F` held after it. -/
theorem fragRt_unhold (h : FragRt (rt.hold F d₀) S (σ.hold F) σ' W m m') (hF : HeldAt F d₀ S σ m) :
    ∃ r : RtState, σ' = r.hold F ∧ FragRt rt S σ r W m m' ∧ Held F d₀ r m'.dmem := by
  obtain ⟨h0, ⟨⟨r, rfl, h3, hH⟩, ⟨h4, h5, h6⟩, h9, h10, h11⟩, hk, h2, h8, h7⟩ := h
  refine ⟨r, rfl, ⟨h0, ⟨h3, ⟨fun b hb i hi ho ↦ h4 b hb i hi (.inl ho), h5, h6⟩,
    fun l hl ↦ ⟨(h9 l hl).1, (h9 l hl).2.1, fun i hi ho ↦ (h9 l hl).2.2 i hi (.inl ho)⟩, h10, h11⟩, hk,
    fun q hq hm ↦ ?_, fun q ho ↦ ?_, fun q hq ↦ ?_⟩, hH⟩
  · by_cases hf : F q
    · exact hH.isSome hf
    · exact h2 q (fun hx ↦ hq (hx.resolve_right hf)) hm
  · exact (h8 q (.inl ho)).imp_left fun hx ↦ hx.resolve_right fun hf ↦ hH.own q hf ho
  · by_cases hf : F q
    · exact (hH.same q hf).trans (hF.same q hf).symm
    · exact h7 q fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)

omit [Kraken.Labels] in
theorem fresh_unhold {p : BitVec 64} {n : Nat} (h : Fresh S (σ.hold F) (σ'.hold F) m m' p n)
    (hH : Held F d₀ σ' m'.dmem) : Fresh S σ σ' m m' p n :=
  ⟨⟨h.1.1, h.1.2.1, fun i hi ↦ ⟨(h.1.2.2 i hi).1.imp_left fun hx ↦ hx.resolve_right (hH.live _ h.2.1 i hi),
    fun ho ↦ (h.1.2.2 i hi).2.1 (.inl ho), (h.1.2.2 i hi).2.2⟩⟩, h.2⟩

end

section
variable [Host] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S Sl k : Nat}

/-- **The `layout_of` fragment holds the bytes `F`** (`layoutOfFrag_spec` at `rt.hold F d₀`): its `Ok` exit is
`LayoutOfFragOk` at `rt` with `F` held, at the same state of the runtime. The other exit is on the error's path. -/
theorem layoutOfFrag_held (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hS : Sl + 8 ≤ S)
    (hlo : LayoutOfSpec (rt.hold F d₀) Sl) {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {m : MachineData} (h : LayoutOfFragPre rt S σ pool wp cell T sc proveLayoutOfLoc m) (hF : HeldAt F d₀ S σ m)
    (hst : OffStatics F cell) (hfr : ∀ i < 2888 + 8, ¬ F (off (rspOf m - BitVec.ofNat 64 8) i))
    (hrg : ∀ r ∈ [(frameAt m 2432, 208), (frameAt m 480, 48), (reg m .r14, 16)] ++ proveLayoutOfLoc.reads m,
      ∀ i < r.2, ¬ F (off r.1 i)) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ σ' bs,
        FragRt rt S σ σ' (InRegions (proveLayoutOfLoc.frame m)) m st.data ∧ Held F d₀ σ' st.data.dmem ∧
          RegsAt proveLayoutOfLoc.okRegs m st.data ∧ SlotsAt (proveLayoutOfLoc.okSlots m) st.data.dmem ∧
          (∀ b ∈ bs, Fresh S σ σ' m st.data b.1 b.2) ∧
          LayoutIn st.data.dmem (proveLayoutOfLoc.layout m) bs (proveLayoutOfLoc.layoutRs m) ∧
          (proveLayoutOfLoc.layoutRs m).shape.mu ≤ Whir.maxLogStack) ∨
      (st.pc = Host.addrOf (k + 112) ∧ ∃ σ', FragRt rt S σ σ' (fun p ↦ InRegions (proveLayoutOfLoc.frame m) p ∨
        InRange (proveLayoutOfLoc.result m) 16 p) m st.data ∧ Held F d₀ σ' st.data.dmem) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 69)⟩ := by
  refine (ProverAsm.Layout.X64.Frag.layoutOfFrag_spec hp (rt.hold F d₀) S Sl hS hlo (σ.hold F) pool wp cell 0 sc m
    (layoutOfFragPre_hold h hF hst hfr hrg)).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ', bs, h1, h2, h3, -, -, h6, h7, h8⟩ | ⟨hpc, σ', h1, -⟩ | hs
  · obtain ⟨r, rfl, h1, hH⟩ := fragRt_unhold h1 hF
    exact .inl ⟨hpc, r, bs, h1, hH, h2, h3, fun b hb ↦ fresh_unhold (h6 b hb) hH, h7, h8⟩
  · obtain ⟨r, rfl, h1, hH⟩ := fragRt_unhold h1 hF
    exact .inr (.inl ⟨hpc, r, h1, hH⟩)
  · exact .inr (.inr hs)

end

end

#guard_axioms dropTrace_held
#guard_axioms layoutOfFrag_held

end ProverAsm.Contract.Prove
