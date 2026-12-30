module

public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Layout.X64.Frag.Spec
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Heavy

/-!
# The held bytes across `layout_of` and `drop_glue::<Trace>` in `prove_execution`

Both are the stage's theorem at the runtime `rt.hold H`, with its conclusion at `rt` and `H` held at the end.

- `dropTrace_held` (the call before directive 2658): `drop_glue::<Trace>`.
- `layoutOfFrag_held` (directives 69 to 118): `layout_of` and the check of the stack's size, for any stop set `Stp`. The
  premise on `layout_of` is its contract at `rt.hold H` for the one call of this stretch.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Layout.X64.Frag (PowLens LayoutCalled layoutOfFrag_in)

@[expose] public section

/-! ## `drop_glue::<Trace>` -/

private theorem mem_of_foldl_erase {b : BitVec 64 × Nat} :
    ∀ (bs l : List (BitVec 64 × Nat)), b ∈ bs.foldl List.erase l → b ∈ l
  | [], _, h => h
  | _ :: bs, _, h => List.mem_of_mem_erase (mem_of_foldl_erase bs _ h)

theorem mem_foldl_erase {b : BitVec 64 × Nat} :
    ∀ (bs l : List (BitVec 64 × Nat)), b ∈ l → b ∉ bs → b ∈ bs.foldl List.erase l
  | [], _, h, _ => h
  | a :: bs, _, h, hn =>
    mem_foldl_erase bs _ ((List.mem_erase_of_ne (by rintro rfl; exact hn List.mem_cons_self)).mpr h)
      fun hb ↦ hn (List.mem_cons_of_mem _ hb)

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- **`drop_glue::<Trace>` with `H` held**, from its contract at the runtime `rt.hold H` (its proof is for each
runtime).
The trace's 224 bytes have no held byte and its blocks are none of the hidden ones. The live blocks at the return are
those of the call without the trace's. -/
theorem dropTrace_held (h : DropTraceSpecNoStop (rt.hold H) S) (σ : RtState) :
    Spec (Kraken.label! dropTraceLabel) (fun m ↦ DropTracePre rt S σ m ∧ HeldAt H S σ m ∧
        (∀ i < 224, ¬ H.F (reg m .rdi + BitVec.ofNat 64 i)) ∧ ∀ b ∈ traceBlocks m.dmem (reg m .rdi), b ∉ H.L)
      (fun m m' ↦ ∃ σ', RtPostRel rt S σ σ' (InRegions (traceBlocks m.dmem (reg m .rdi)))
          (InRegions (traceBlocks m.dmem (reg m .rdi))) m m' ∧ (∀ b ∈ σ'.live, b ∈ σ.live) ∧
        (∀ b ∈ σ.live, b ∉ traceBlocks m.dmem (reg m .rdi) → b ∈ σ'.live) ∧ m'.df = false ∧ Held H σ' m'.dmem) := by
  intro m ⟨⟨h1, h2, h3, h4, h5, h6⟩, hF, h224, hv⟩
  have hreg : Regions (σ.hold H) m S ((reg m .rdi, 224) :: traceBlocks m.dmem (reg m .rdi)) := by
    refine ⟨fun r hr ↦ ⟨(h5.1 r hr).1, fun i hi ho ↦ ho.elim ((h5.1 r hr).2.1 i hi) fun hf ↦ ?_, (h5.1 r hr).2.2⟩, h5.2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h224 i hi hf
    · exact hF.vis r (h6 r hr).1 (hv r hr) i hi hf
  refine (h (σ.hold H) m ⟨h1.hold hF, h2, h3, h4, hreg,
    fun b hb ↦ ⟨mem_hold.mpr ⟨(h6 b hb).1, hv b hb⟩, (h6 b hb).2⟩⟩).mono
    fun _ ⟨a, b, ⟨σ', p1, p2, p3⟩, _⟩ ↦ ?_
  obtain ⟨r, rfl, hr, hH⟩ := RtPostRel.unhold p1 hF
  refine ⟨a, b, r, hr, fun b hb ↦ ?_, fun b hb hn ↦ ?_, p3, hH⟩
  · by_cases hL : b ∈ H.L
    · exact (hF.hid b hL).1
    · exact (mem_hold.mp (mem_of_foldl_erase _ _ (p2 ▸ mem_hold.mpr ⟨hb, hL⟩))).1
  · by_cases hL : b ∈ H.L
    · exact (hH.hid b hL).1
    · have := mem_foldl_erase _ _ (mem_hold.mpr ⟨hb, hL⟩) hn
      rw [← p2] at this
      exact (mem_hold.mp this).1

end

/-! ## `layout_of` -/

section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {S : Nat} {σ σ' : RtState}
  {loc : LayoutOfLoc} {m m' : MachineData} {W : BitVec 64 → Prop}

/-- **The fragment's entry at the runtime that holds `H`**: the held bytes are off the frame and off the regions. -/
theorem layoutOfFragPre_hold (h : LayoutOfFragPre rt S σ loc m) (hF : HeldAt H S σ m)
    (hfr : ∀ i < loc.frameBytes + 8, ¬ H.F (off (rspOf m - BitVec.ofNat 64 8) i))
    (hrg : ∀ r ∈ [(loc.layout m, 208), (loc.rowsArg m, 48), (loc.result m, 16)] ++ loc.reads m, ∀ i < r.2,
      ¬ H.F (off r.1 i)) :
    LayoutOfFragPre (rt.hold H) S (σ.hold H) loc m := by
  obtain ⟨h1, h2, ⟨f1, f2, f3, f4, f5, f6⟩, h4, h5, h6, ⟨h7, h7'⟩, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, ⟨f1, f2, f3, fun i hi ho ↦ ho.elim (f4 i hi) (hfr i hi), f5, fun b hb ↦ f6 b (mem_hold.mp hb).1⟩,
    h4.hold hF, h5, h6,
    ⟨fun r hr ↦ ⟨(h7 r hr).1, fun i hi ho ↦ ho.elim ((h7 r hr).2.1 i hi) (hrg r hr i hi), (h7 r hr).2.2⟩, h7'⟩, h8, h9,
    h10, h11⟩

/-- A call that gives the runtime that holds `H` nothing gives `rt` nothing. -/
theorem noGift_unhold (h : NoGift (σ.hold H) (σ'.hold H) m) (hF : HeldAt H S σ m) (hH : Held H σ' m'.dmem) :
    NoGift σ σ' m := fun q ho ↦ by
  by_cases hf : H.F q
  · exact .inr (hF.isNone hf (hH.new_hole hf (.inl ho)))
  · exact (h q (.inl ho)).imp_left fun hx ↦ hx.resolve_right hf

/-- **What a fragment at the runtime that holds `F` leaves, at `rt`**, with `F` held after it. -/
theorem fragRt_unhold (h : FragRt (rt.hold H) S (σ.hold H) σ' W m m') (hF : HeldAt H S σ m) :
    ∃ r : RtState, σ' = r.hold H ∧ FragRt rt S σ r W m m' ∧ Held H r m'.dmem := by
  obtain ⟨h0, ⟨⟨r, rfl, h3, hH⟩, h4, h9⟩, hk, h2, h8, h7⟩ := h
  refine ⟨r, rfl, ⟨h0, ⟨h3, liveApart_unhold h4 hH, (gotSlots_unhold h9 hH).1⟩, keepsLive_unhold hk hH,
    fun q hq hm ↦ ?_, fun q ho ↦ ?_, fun q hq ↦ ?_⟩, hH⟩
  · by_cases hf : H.F q
    · rw [(hH.same q hf).trans (hF.same q hf).symm]
      exact hm
    · exact h2 q (fun hx ↦ hq (hx.resolve_right hf)) hm
  · by_cases hf : H.F q
    · exact .inr (.inl (hF.isNone hf (hH.new_hole hf (.inl ho))))
    · exact (h8 q (.inl ho)).imp_left fun hx ↦ hx.resolve_right hf
  · by_cases hf : H.F q
    · exact (hH.same q hf).trans (hF.same q hf).symm
    · exact h7 q fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)

/-- **What `layout_of` leaves at the runtime that holds `H`, at `rt`**: a hidden block was live before. -/
theorem layoutLeft_unhold {a : BitVec 64} {bs : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs}
    (h : LayoutLeft (σ.hold H) (σ'.hold H) m m' a bs L) (hF : HeldAt H S σ m) : LayoutLeft σ σ' m m' a bs L :=
  ⟨h.layout, h.nodup, fun b hb ↦ by
    by_cases hL : b ∈ H.L
    · exact .inl (hF.hid b hL).1
    · exact (h.live b (mem_hold.mpr ⟨hb, hL⟩)).imp_left fun h ↦ (mem_hold.mp h).1, h.hole, h.df⟩

omit [Kraken.Labels] in
theorem fresh_unhold {p : BitVec 64} {n : Nat} (h : Fresh S (σ.hold H) (σ'.hold H) m m' p n)
    (hH : Held H σ' m'.dmem) : Fresh S σ σ' m m' p n :=
  have h1 := mem_hold.mp h.2.1
  ⟨⟨h.1.1, h.1.2.1, fun i hi ↦ ⟨(h.1.2.2 i hi).1.imp_left fun hx ↦ hx.resolve_right (hH.vis _ h1.1 h1.2 i hi),
    fun ho ↦ (h.1.2.2 i hi).2.1 (.inl ho), (h.1.2.2 i hi).2.2⟩⟩, h1.1, fun hl ↦ h.2.2 (mem_hold.mpr ⟨hl, h1.2⟩)⟩

end

section
variable [Kraken.Labels]

/-- `LayoutOfFragOk` for `prove_execution`, its state `σ'` named. -/
def LayoutOfFragOkAt (rt : Runtime) (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  ∃ bs, FragRt rt S σ σ' (InRegions (proveLayoutOfLoc.frame m)) m m' ∧ NoGift σ σ' m ∧ SameThreads σ σ' ∧
    RegsAt proveLayoutOfLoc.okRegs m m' ∧ SlotsAt (proveLayoutOfLoc.okSlots m) m'.dmem ∧
    proveLayoutOfLoc.progLen m = 2 ^ (proveLayoutOfLoc.progLen m).log2 ∧
    proveLayoutOfLoc.memLen m = 2 ^ (proveLayoutOfLoc.memLen m).log2 ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧
    LayoutLeft σ σ' m m' (proveLayoutOfLoc.layout m) bs (proveLayoutOfLoc.layoutRs m) ∧
    (proveLayoutOfLoc.layoutRs m).shape.mu ≤ Whir.maxLogStack

/-- `LayoutOfFragOk` for `prove_execution`, with `H` held. -/
def LayoutOfFragHeldOk (H : HoldSet) (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ', LayoutOfFragOkAt rt S σ σ' m m' ∧ Held H σ' m'.dmem

/-- `LayoutOfFragErr` for `prove_execution`, its state `σ'` named, with `H` held. -/
def LayoutOfFragHeldErr (H : HoldSet) (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ', (∃ bs, FragRt rt S σ σ' (fun p ↦ InRegions (proveLayoutOfLoc.frame m) p ∨
      InRange (proveLayoutOfLoc.result m) 16 p) m m' ∧
    NoGift σ σ' m ∧ SameThreads σ σ' ∧ RegsAt proveLayoutOfLoc.errRegs m m' ∧
    proveLayoutOfLoc.progLen m = 2 ^ (proveLayoutOfLoc.progLen m).log2 ∧
    proveLayoutOfLoc.memLen m = 2 ^ (proveLayoutOfLoc.memLen m).log2 ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧
    LayoutLeft σ σ' m m' (proveLayoutOfLoc.layout m) bs (proveLayoutOfLoc.layoutRs m) ∧
    Whir.maxLogStack < (proveLayoutOfLoc.layoutRs m).shape.mu ∧
    UsizeAt m'.dmem (proveLayoutOfLoc.result m) witnessOutOfRangeTag ∧
    UsizeAt m'.dmem (off (proveLayoutOfLoc.result m) 8) (proveLayoutOfLoc.layoutRs m).shape.mu) ∧ Held H σ' m'.dmem

end

section
variable [Host] {rt : Runtime} {H : HoldSet} {S Sl k : Nat}

/-- **`layoutOfFrag_held` for any step relation** `tr` with the stretch's two walks and its one call. -/
theorem layoutOfFrag_held_leg {tr : MachineState → (MachineState → Prop) → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hS : Sl + 8 ≤ S)
    {Stp : MachineState → Prop} {m : MachineData} (hW : WalksAt tr (Layout.X64.Frag.LengthsIn m) ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (k + 104)) Stp) {σ : RtState}
    (hlo : ∀ m', LayoutOfPre (rt.hold H) Sl (σ.hold H) (proveLayoutOfLoc.progLen m).log2
        (proveLayoutOfLoc.memLen m).log2 (proveLayoutOfLoc.rows m) m' ∧ LayoutCalled k m m' →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧
        LayoutOfPost (rt.hold H) Sl (σ.hold H) (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
          (proveLayoutOfLoc.rows m) m' st.data) ∨ Stp st) ⟨m', Kraken.label! layoutOfLabel⟩)
    (hstop : ¬ PowLens m → ∀ st, Eventually (step1 Host.exe) AtStop st → Eventually tr Stp st)
    (h : LayoutOfFragPre rt S σ proveLayoutOfLoc m) (hF : HeldAt H S σ m)
    (hfr : ∀ i < 2888 + 8, ¬ H.F (off (rspOf m - BitVec.ofNat 64 8) i))
    (hrg : ∀ r ∈ [(frameAt m 2432, 208), (frameAt m 480, 48), (reg m .r14, 16)] ++ proveLayoutOfLoc.reads m,
      ∀ i < r.2, ¬ H.F (off r.1 i)) :
    Eventually tr (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt S σ m st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt S σ m st.data) ∨ Stp st)
      ⟨m, Host.addrOf (k + 69)⟩ := by
  refine Eventually.monoR (Layout.X64.Frag.layoutOfFrag_leg hp hW hW' hcall hS (layoutOfFragPre_hold h hF hfr hrg) hlo hstop) fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ', bs, h1, hng, hth, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨hpc, σ', bs, h1, hng, hth, hr⟩ | hs
  · obtain ⟨r, rfl, h1, hH⟩ := fragRt_unhold h1 hF
    exact .inl ⟨hpc, r, ⟨bs, h1, noGift_unhold hng hF hH, hth, h2, h3, h4, h5, fun b hb ↦ fresh_unhold (h6 b hb) hH,
      layoutLeft_unhold h7 hF,
      h8⟩, hH⟩
  · obtain ⟨r, rfl, h1, hH⟩ := fragRt_unhold h1 hF
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hr
    exact .inr (.inl ⟨hpc, r, ⟨bs, h1, noGift_unhold hng hF hH, hth, h2, h3, h4, fun b hb ↦ fresh_unhold (h5 b hb) hH,
      layoutLeft_unhold h6 hF, h7⟩, hH⟩)
  · exact .inr (.inr hs)

/-- **The `layout_of` fragment holds the bytes `F`** (`layoutOfFrag_in` at `rt.hold H`): its `Ok` exit is
`LayoutOfFragOk` at `rt` with `H` held. So is the exit on the error's path. `hlo`: `layout_of`'s contract at the
fragment's call, with its stops in `Stp`; `hstop`: with a length that is no power of two, each stop is in `Stp`. -/
theorem layoutOfFrag_held (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hS : Sl + 8 ≤ S)
    {Stp : MachineState → Prop} {σ : RtState} {m : MachineData}
    (hlo : ∀ m', LayoutOfPre (rt.hold H) Sl (σ.hold H) (proveLayoutOfLoc.progLen m).log2
        (proveLayoutOfLoc.memLen m).log2 (proveLayoutOfLoc.rows m) m' ∧ LayoutCalled k m m' →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧
        LayoutOfPost (rt.hold H) Sl (σ.hold H) (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
          (proveLayoutOfLoc.rows m) m' st.data) ∨ Stp st) ⟨m', Kraken.label! layoutOfLabel⟩)
    (hstop : ¬ PowLens m → ∀ st, AtStop st → Stp st)
    (h : LayoutOfFragPre rt S σ proveLayoutOfLoc m) (hF : HeldAt H S σ m)
    (hfr : ∀ i < 2888 + 8, ¬ H.F (off (rspOf m - BitVec.ofNat 64 8) i))
    (hrg : ∀ r ∈ [(frameAt m 2432, 208), (frameAt m 480, 48), (reg m .r14, 16)] ++ proveLayoutOfLoc.reads m,
      ∀ i < r.2, ¬ H.F (off r.1 i)) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt S σ m st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt S σ m st.data) ∨ Stp st)
      ⟨m, Host.addrOf (k + 69)⟩ :=
  layoutOfFrag_held_leg hp hS (walks_exe hp) (walks_exe hp) callsIn_exe hlo (fun h _ hs ↦ hs.mono (hstop h)) h hF hfr hrg

end

end

#guard_axioms dropTrace_held
#guard_axioms layoutOfFrag_held

end ProverAsm.Contract.Prove
