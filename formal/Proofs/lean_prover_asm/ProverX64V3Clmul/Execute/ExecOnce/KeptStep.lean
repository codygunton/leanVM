module

public import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
public import ProverAsm.Contract.Prove.LeftCommit
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# `KeptState` over a piece of the prover's run (x86-64)

- `KeptStep`: what a piece of the run from `m` to `m'` keeps, for the kept memory `M` before it and `M'` after it, and the blocks `freed` that it hands back;
- `KeptStep.of_still`: for a piece that does not dispatch; `KeptStep.of_dispatch`: for one that dispatches; `KeptStep.trans`: for two pieces, one after the other;
- `StepBase`: the facts beside `KeptState` that a step needs at its start: the stack and the frame are off the image, the executor's objects and `TABLE`;
- **`KeptState.step`**: `KeptState` after such a piece, from the ready state there. It gives `StepBase` again.

A piece of the run need not say anything of the image, of the executor's objects or of `TABLE`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Shim.StartK (keysCell)
open ProverAsm.Model.Hints (babyTable)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes that a piece from `m` may move**: those of the kept memory `M`, the runtime's, unmapped ones, and those of the blocks that it hands back. -/
def Moved (σ : RtState) (M : BitVec 64 → Prop) (freed : List (BitVec 64 × Nat)) (m : MachineData) (q : BitVec 64) : Prop :=
  M q ∨ σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q

/-- **What a piece of the run keeps**, from `m` with the runtime at `σ` and the kept memory `M` to `m'` with `σ'` and `M'`.

- `same`: it writes only bytes of `Moved`, of the statics that the calls share, and of the stack and the frame;
- `keep`: a live block that it does not hand back, with no byte of `M`, stays live;
- `give`: the kept memory, the runtime's memory, the unmapped bytes and the new live blocks after it are of `Moved`. -/
structure KeptStep (S : Nat) (tb : BitVec 64) (σ : RtState) (M : BitVec 64 → Prop) (freed : List (BitVec 64 × Nat)) (m : MachineData) (σ' : RtState) (M' : BitVec 64 → Prop)
    (m' : MachineData) : Prop where
  rsp : rspOf m' = rspOf m
  live : ∀ b ∈ freed, b ∈ σ.live
  same : SameOutside m.dmem m'.dmem fun q ↦ Moved σ M freed m q ∨ StatByte tb q ∨ CodeByte S m q
  keep : ∀ b ∈ σ.live, b ∉ freed → (∀ q, InRange b.1 b.2 q → ¬ M q) → b ∈ σ'.live
  give : ∀ q, (M' q ∨ σ'.own q ∨ (m'.dmem.get? q).isNone ∨ ∃ b ∈ σ'.live, b ∉ σ.live ∧ InRange b.1 b.2 q) → Moved σ M freed m q

/-- **What a step needs at its start beside `KeptState`**: the live blocks are mapped and apart; the stack and the frame are off the image's fixed bytes, the executor's objects and
`TABLE`; and `TABLE` is data memory, off the runtime, the GOT slots and the statics that the calls share. -/
structure StepBase (S : Nat) (tb : BitVec 64) (t : Option GPowHdr) (σ : RtState) (m : MachineData) : Prop where
  live : LiveApart σ m.dmem
  code : ∀ q, CodeByte S m q → ¬ InRegions (proveImageAll.fixed ++ execOnly.readOnly) q ∧ ¬ TableMem t q
  table : ∀ q, TableMem t q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1
  stat : ∀ q, TableMem t q → ¬ StatByte tb q

end

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' σ1 σ2 : RtState} {M M1 M2 : BitVec 64 → Prop} {tb pool wp cell : BitVec 64} {sc : Scratches}
  {lines : Nat → BitVec 64 × Nat} {freed freed1 freed2 : List (BitVec 64 × Nat)} {m m' m1 m2 : MachineData}

/-- **A piece that does not dispatch** keeps the memory `M`. -/
theorem KeptStep.of_still (h : ProverAsm.Commit.X64.Ood.Entry.Still S σ m freed σ' m') (hr : rspOf m' = rspOf m) (hfl : ∀ b ∈ freed, b ∈ σ.live) :
    KeptStep S tb σ M freed m σ' M m' where
  rsp := hr
  live := hfl
  same := h.same.mono fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr hq)) fun hq ↦ .inr (.inr hq)
  keep b hb hn _ := h.keep b hb hn
  give q := by
    rintro (hq | hq | hq | ⟨b, hb, hn, hq⟩)
    · exact .inl hq
    · exact .inr (h.own q hq)
    · exact .inr (h.gone q hq)
    · exact .inr ((h.newLive b hb).resolve_left hn q hq)

/-- **A piece that dispatches**, with the scratches' new lines. `hs`, `hk`: its two clauses on memory; `hsrc`: the last clause of `ReadyOff.dispatch`. -/
theorem KeptStep.of_dispatch (hla : LiveApart σ m.dmem) (hr : rspOf m' = rspOf m) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines m m')
    (hk : KeptOff (fun q ↦ RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem S σ pool wp T sc m q ∨ InRegions freed q ∨ CodeByte S m q) (hfl : ∀ b ∈ freed, b ∈ σ.live)
    (hsrc : ∀ q, σ'.own q ∨ WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem q →
      WarmMem σ T pool wp sc cell m.dmem q ∨ σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q) :
    KeptStep S (sc.tbs 0) σ (WarmMem σ T pool wp sc cell m.dmem) freed m σ' (WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem) m' := by
  have hrt : ∀ q, RtMem σ T sc.lines m.dmem q ∨ InRegions freed q → Moved σ (WarmMem σ T pool wp sc cell m.dmem) freed m q := by
    rintro q ((hq | hq | ⟨i, hi, hq⟩) | hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inl (.inl (.inr (.inl (line_regions hi hq))))
    · exact .inr (.inr (.inr hq))
  refine ⟨hr, hfl, hs.mono fun q hq ↦ ?_, fun b hb hn hM ↦ hD.2.1 b hb (fun hy ↦ ?_) hn, fun q hq ↦ ?_⟩
  · rcases hq with (hq | hq | hq | (hq | ⟨h2, hq⟩) | ⟨i, hi, hq | hq⟩ | hq | hq) | hq | hq
    · exact .inr (.inr (.inl (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))))
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inl (.inl (.inl hq)))
    · exact (lateMem_iff.mp hq).elim (fun hq ↦ .inl (.inl (.inl (.inr (.inr (.inr ⟨h2, hq⟩)))))) fun hq ↦ .inr (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inl (.inr (.inl (cell_regions hi hq)))))
    · exact .inl (.inl (.inl (.inr (.inl (line_regions hi hq)))))
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inr (.inr (.inr hq)))
    · exact .inr (.inr hq)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hx : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 := ProverAsm.Runtime.inRange_self (hla.2.2 _ hb).2.2.2.2.1
    exact hM _ hx (.inl (.inr (.inl (line_regions (List.mem_range.mp hi) hx))))
  · rcases hq with hq | hq | hq | ⟨b, hb, hn, hq⟩
    · exact hsrc q (.inr hq)
    · exact hsrc q (.inl hq)
    · by_cases hx : RtMem σ T sc.lines m.dmem q ∨ InRegions freed q
      · exact hrt q hx
      · by_cases h : (m.dmem.get? q).isSome
        · exact (isNone_not_some hq (hk q hx h)).elim
        · exact .inr (.inr (.inl (by simpa using h)))
    · exact hrt q (hD.2.2.2.2.2.1 b hb hn q hq)

/-- **Two pieces**, one after the other. `h2`: what the second hands back is of the bytes that the first could move. -/
theorem KeptStep.trans (hla : LiveApart σ m.dmem) (h : KeptStep S tb σ M freed1 m σ1 M1 m1) (h' : KeptStep S tb σ1 M1 freed2 m1 σ2 M2 m2) (h1 : ∀ b ∈ freed1, b ∈ freed)
    (h2 : ∀ q, InRegions freed2 q → Moved σ M freed m q) (hfl : ∀ b ∈ freed, b ∈ σ.live) : KeptStep S tb σ M freed m σ2 M2 m2 := by
  have up : ∀ q, Moved σ M freed1 m q → Moved σ M freed m q := fun q hq ↦
    hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ hq.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, h1 b hb, hq⟩
  have back : ∀ q, Moved σ1 M1 freed2 m1 q → Moved σ M freed m q := by
    rintro q (hq | hq | hq | hq)
    · exact up q (h.give q (.inl hq))
    · exact up q (h.give q (.inr (.inl hq)))
    · exact up q (h.give q (.inr (.inr (.inl hq))))
    · exact h2 q hq
  refine ⟨h'.rsp.trans h.rsp, hfl, fun q hq ↦ ?_, fun b hb hn hM ↦ ?_, fun q hq ↦ ?_⟩
  · refine (h'.same q fun hx ↦ hq ?_).trans (h.same q fun hx ↦ hq (hx.imp_left (up q)))
    rw [codeByte_rsp h.rsp] at hx
    exact hx.imp_left (back q)
  · -- no byte of the block is moved
    have hno : ∀ q, InRange b.1 b.2 q → ¬ Moved σ M freed m q := by
      rintro q hq (hx | hx | hx | ⟨c, hc, hx⟩)
      · exact hM q hq hx
      · obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact hla.1 b hb i hi hx
      · exact isNone_not_some hx (live_isSome hla hb hq)
      · exact hn (live_eq hla hb (hfl c hc) hq hx ▸ hc)
    exact h'.keep b (h.keep b hb (fun hx ↦ hn (h1 b hx)) hM)
      (fun hx ↦ hno b.1 (ProverAsm.Runtime.inRange_self (hla.2.2 b hb).2.2.2.2.1) (h2 b.1 ⟨b, hx, ProverAsm.Runtime.inRange_self (hla.2.2 b hb).2.2.2.2.1⟩))
      fun q hq hx ↦ hno q hq (up q (h.give q (.inl hx)))
  · rcases hq with hq | hq | hq | ⟨b, hb, hn, hq⟩
    · exact back q (h'.give q (.inl hq))
    · exact back q (h'.give q (.inr (.inl hq)))
    · exact back q (h'.give q (.inr (.inr (.inl hq))))
    · by_cases hl : b ∈ σ1.live
      · exact up q (h.give q (.inr (.inr (.inr ⟨b, hl, hn, hq⟩))))
      · exact back q (h'.give q (.inr (.inr (.inr ⟨b, hb, hl, hq⟩))))

end

section
variable [Host] {S off : Nat} {tb : BitVec 64} {σ σ' : RtState} {M M' : BitVec 64 → Prop} {freed : List (BitVec 64 × Nat)} {m m' : MachineData} {t : Option GPowHdr}

/-- **`KeptState` after a piece of the run.** `hl`, `hx`: the linked file. `h`: the piece. `hR`: the ready state after it. `hfr`: it hands back no block of `TABLE`. `TABLE`'s bytes after
it are those before it, so the next piece can start with the `StepBase` that it gives. -/
theorem KeptState.step (K : KeptState σ tb off M t m) (B : StepBase S tb t σ m) (hl : ImageLink proveImageAll tb) (hx : ImageLink execImage tb)
    (h : KeptStep S tb σ M freed m σ' M' m') (hR : ReadyAt σ' tb (tb + addrOf workerIdDtpoffLabel) off M' m')
    (hfr : ∀ g, t = some g → ∀ b ∈ g.blocks babyTable, b ∉ freed) :
    ∃ t', KeptState σ' tb off M' t' m' ∧ StepBase S tb t' σ' m' ∧ ∀ q, TableMem t' q ↔ TableMem t q := by
  -- a byte that is not of the kept memory and that the runtime and the heap do not have is not moved
  have stay : ∀ {q}, ¬ M q → ¬ SrcByte σ m q → ¬ Moved σ M freed m q := fun h1 h2 hq ↦ by
    rcases hq with hq | hq | hq | ⟨b, hb, hq⟩
    · exact h1 hq
    · exact h2 (.inl hq)
    · exact h2 (.inr (.inl hq))
    · exact h2 (.inr (.inr ⟨b, h.live b hb, hq⟩))
  have src : ∀ q, SrcByte σ' m' q → Moved σ M freed m q ∨ SrcByte σ m q := by
    rintro q (hq | hq | ⟨b, hb, hq⟩)
    · exact .inl (h.give q (.inr (.inl hq)))
    · exact .inl (h.give q (.inr (.inr (.inl hq))))
    · by_cases hb0 : b ∈ σ.live
      · exact .inr (.inr (.inr ⟨b, hb0, hq⟩))
      · exact .inl (h.give q (.inr (.inr (.inr ⟨b, hb, hb0, hq⟩))))
  have img : ∀ {r : BitVec 64 × Nat}, r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb → ∀ q, InRange r.1 r.2 q → ¬ SrcByte σ m q := fun hr q hq ↦ by
    obtain ⟨h1, h2⟩ := K.image _ hr
    rintro (hs | hs | ⟨b, hb, hs⟩)
    · exact (h2 q hq).1 hs
    · exact isNone_not_some hs (BarFix.mapped h1 hq)
    · exact (h2 q hq).2 b hb hs
  -- the image's fixed bytes and the executor's objects keep their values
  have fix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq ↦ by
    refine h.same q ?_
    rintro (hy | hy | hy)
    · exact stay (fun hM ↦ (K.safe q hM).2.2 ⟨r, List.mem_append_left _ hr, hq⟩) (img (List.mem_append_left _ (List.mem_append_left _ hr)) q hq) hy
    · obtain ⟨w, hw, hy⟩ := stat_image hy
      rcases List.mem_append.1 hw with hw | hw
      · exact hl.link.off r hr w hw q hq hy
      · exact hl.cellsOff r (List.mem_append_left _ hr) w hw q hq hy
    · exact (B.code q hy).1 ⟨r, List.mem_append_left _ hr, hq⟩
  have exe : ∀ q, InRegions execOnly.readOnly q → ¬ Moved σ M freed m q := fun q hq ↦ stay (fun hM ↦ K.objects.1 q hM hq) fun hs ↦ K.objects.2 q hs hq
  have hsub : execOnly.Sub execImage := by
    unfold execImage
    constructor <;> exact List.subset_append_right _ _
  have fixE : ∀ r ∈ execOnly.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq ↦ by
    have hr0 : r ∈ execOnly.readOnly := by
      have h0 : execOnly.loaderWords = [] := rfl
      unfold Image.fixed at hr
      rwa [h0, List.append_nil] at hr
    have hf := hsub.fixed hr
    refine h.same q ?_
    rintro (hy | hy | hy)
    · exact exe q ⟨r, hr0, hq⟩ hy
    · obtain ⟨w, hw, hy⟩ := stat_image hy
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨l, hx', rfl⟩ := List.mem_map.1 hw
        exact hx.link.off r hf _ (List.mem_map.2 ⟨l, (Image.sub_add_left proveImage execOnly).statics (proveAll_sameRest.statics l hx'), rfl⟩) q hq hy
      · obtain ⟨l, hx', rfl⟩ := List.mem_map.1 hw
        exact hx.cellsOff r (List.mem_append_left _ hf) _ (List.mem_map.2 ⟨l, (Image.sub_add_left proveImage execOnly).locals (proveAll_sameRest.locals l hx'), rfl⟩) q hq hy
    · exact (B.code q hy).1 ⟨r, List.mem_append_right _ hr0, hq⟩
  -- `TABLE` is in its static, or in live blocks that the piece does not hand back
  have hti : (addrOf tableLabel, tableBytes) ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(tableLabel, tableBytes), by decide +kernel, rfl⟩))
  have kind : ∀ {q}, TableMem t q → InRange (addrOf tableLabel) tableBytes q ∨ ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ freed ∧ ∀ p, InRange b.1 b.2 p → ¬ M p := by
    rintro q (hq | ⟨g, rfl, b, hb, hq⟩)
    · exact .inl hq
    · obtain ⟨-, -, -, -, -, hT⟩ := id K.table
      exact .inr ⟨b, (hT.2.2.1 b hb).1, hq, hfr g rfl b hb, fun p hp hM ↦ K.tableApart p hM (.inr ⟨g, rfl, b, hb, hp⟩)⟩
  have tabStay : ∀ {q}, TableMem t q → ¬ Moved σ M freed m q := fun {q} hq hy ↦ by
    rcases hy with hy | hy | hy | ⟨c, hc, hy⟩
    · exact K.tableApart q hy hq
    · exact (B.table q hq).2.1 hy
    · exact isNone_not_some hy (B.table q hq).1
    · rcases kind hq with hs | ⟨b, hb, hs, hn, -⟩
      · exact ((K.image _ hti).2 q hs).2 c (h.live c hc) hy
      · exact hn (live_eq B.live hb (h.live c hc) hs hy ▸ hc)
  have Q : Quiet σ { σ' with tls := σ.tls, thr := σ.thr } m.dmem m'.dmem (TableMem t) := {
    threads := ⟨rfl, rfl⟩
    live := hR.live
    same := fun q hq ↦ h.same q fun hy ↦ hy.elim (tabStay hq) fun hy ↦ hy.elim (B.stat q hq) fun hy ↦ (B.code q hy).2 hq
    own := fun q hq ho ↦ tabStay hq (h.give q (.inr (.inl ho)))
    keep := fun b hb ⟨q, hq, hx⟩ ↦ (kind hq).elim (fun hs ↦ (((K.image _ hti).2 q hs).2 b hb hx).elim) fun ⟨c, hc, hx', hn, hM⟩ ↦ by
      obtain rfl := live_eq B.live hb hc hx hx'
      exact h.keep b hb hn hM
    new := fun b hb ↦ by
      by_cases hb0 : b ∈ σ.live
      · exact .inl hb0
      · exact .inr fun ⟨q, hq, hx⟩ ↦ tabStay hq (h.give q (.inr (.inr (.inr ⟨b, hb, hb0, hx⟩)))) }
  obtain ⟨t', ht, he, hto⟩ := table_of_quiet K.table B.table Q
  have hk : (keysCell tb, 24) ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb :=
    List.mem_append_right _ (List.mem_map.2 ⟨_, ready_listed.2.2.2.2.2.1, rfl⟩)
  refine ⟨t', ⟨hR.ready, hR.safe, hR.map, hR.image, hR.hole, K.file.of_same fix, K.loader.of_same fix, K.execFile.of_same fixE, ht, fun q hq hy ↦ tabStay ((he q).1 hy) (h.give q (.inl hq)),
    fun q hq hy ↦ stay (fun hM ↦ K.keys q hM hy) (img hk q hy) (h.give q (.inl hq)), fun q hq hy ↦ exe q hy (h.give q (.inl hq)),
    fun q hq hy ↦ (src q hq).elim (exe q hy) fun hs ↦ K.objects.2 q hs hy⟩, ⟨hR.live, fun q hq ↦ ?_, hto, fun q hq ↦ B.stat q ((he q).1 hq)⟩, he⟩
  rw [codeByte_rsp h.rsp] at hq
  exact ⟨(B.code q hq).1, fun hy ↦ (B.code q hq).2 ((he q).1 hy)⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptStep.of_dispatch
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptStep.trans
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.step
