module

public import ProverX64V3Clmul.Execute.Holed
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
public import ProverX64V3Clmul.Field.Inv.Call
public import ProverX64V3Clmul.Runtime.HoleCalls

/-!
# `walk::<Mem>` leaves the hole alone (x86-64)

`WalkMemSpecIn.of_holed`: `walk::<Mem>`'s contract (`WalkMemSpecIn`, with `HoleKept`) from its return
(`WalkMemRetSpecIn`) at every runtime `rt.holed H` that also owns bytes `H` of the hole
(`Execute/Holed.lean`). The loop and its handlers carry no hole: at `H` the hole's bytes
unmapped at the entry, the runtime's invariant at the return says they are unmapped still.

- `WalkMemPre.holed`: the precondition at `rt` is one at `rt.holed H`: every byte it says the runtime
  does not own is mapped, so none of `H`.
- `WalkMemRet.unholed`: the return at `rt.holed H` is one at `rt`, `H` unmapped.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)
open ProverX64V3Clmul.Field.Inv (frob_mapped)
open ProverX64V3Clmul.Runtime (mapped_byte)

public section

/-! ## The precondition's facts -/

section
variable [Kraken.Labels] {H : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {d : DataMem}
  {S : Nat}

omit [Kraken.Labels] in
theorem mapped_bytesAt {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi ↦ by rw [h i hi]; rfl

omit [Kraken.Labels] in
theorem notOwned_holed (hH : ∀ p, H p → d.get? p = none) {rs : List Region} (h : NotOwned σ rs)
    (hm : ∀ r ∈ rs, Mapped d r.1 r.2) : NotOwned (σ.holed H) rs := fun p hp ↦
  RtState.holed_not_own hH (h p hp) (let ⟨r, hr, hin⟩ := hp; mapped_byte (hm r hr) hin)

theorem constArea_holed (hH : ∀ p, H p → m.dmem.get? p = none) {a : BitVec 64} {n : Nat}
    (h : ConstArea σ m S a n) (hm : Mapped m.dmem a n) : ConstArea (σ.holed H) m S a n :=
  ⟨h.1, h.2.1, fun i hi ↦ RtState.holed_not_own hH (h.2.2 i hi) (hm i hi)⟩

theorem hintsConsts_holed (hH : ∀ p, H p → m.dmem.get? p = none) (h : HintsConsts σ m S) :
    HintsConsts (σ.holed H) m S :=
  ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, constArea_holed hH (h.1 l hl).2.2
      (mapped_bytesAt (h.1 l hl).1)⟩,
    ⟨h.2.1.1, ⟨h.2.1.2.1.1, constArea_holed hH h.2.1.2.1.2 h.2.1.2.1.1⟩, h.2.1.2.2⟩,
    constArea_holed hH h.2.2 (frob_mapped h.2.1.1)⟩

theorem errConstsAt_holed (hH : ∀ p, H p → m.dmem.get? p = none) (h : ErrConstsAt σ m S) :
    ErrConstsAt (σ.holed H) m S :=
  ⟨h.1, fun r hr ↦ constArea_holed hH (h.2 r hr) (by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact mapped_bytesAt (h.1 p hp))⟩

theorem dlogTableAt_holed (hH : ∀ p, H p → d.get? p = none) {tb : Option GPowHdr}
    (h : DlogTableAt σ d tb) : DlogTableAt (σ.holed H) d tb :=
  ⟨h.1, h.2.1, notOwned_holed hH h.2.2.1 fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact h.1, h.2.2.2.1, by cases tb <;> exact h.2.2.2.2⟩

theorem dlogTableAt_unholed {tb : Option GPowHdr} (h : DlogTableAt (σ.holed H) d tb) :
    DlogTableAt σ d tb :=
  ⟨h.1, h.2.1, fun p hp ho ↦ h.2.2.1 p hp (Or.inl ho), h.2.2.2.1, by cases tb <;> exact h.2.2.2.2⟩

theorem emptyGroupOk_holed (hH : ∀ p, H p → d.get? p = none) {ma : BitVec 64} {rs : List Region}
    (h : EmptyGroupOk σ d ma rs) : EmptyGroupOk (σ.holed H) d ma rs := fun ctrl h1 h2 ↦
  let e := h ctrl h1 h2
  ⟨e.1, e.2.1, notOwned_holed hH e.2.2.1 fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    have := mapped_bytesAt e.2.1
    rwa [List.length_replicate] at this, e.2.2.2.1, e.2.2.2.2⟩

end

/-! ## The contract -/

section
variable [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan}
  {prog : LeanIsaProgram} {x : Mem GPow × Run × Array KeccakState}
  {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {bl : List Region} {tb : Option GPowHdr}
  {m m' : MachineData} {H : BitVec 64 → Prop}

/-- What the walk writes is data memory at its entry. -/
theorem WalkMemPre.mappedW (P : WalkMemPre K rt S σ plan prog x es stop bl tb m) {p : BitVec 64}
    (hp : WalkW m bl p) : (m.dmem.get? p).isSome := by
  obtain ⟨r, hr, hin⟩ := hp
  refine mapped_byte ?_ hin
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact P.res
    · exact P.objsMapped.1
    · exact P.objsMapped.2.1
    · exact P.objsMapped.2.2
  · exact (P.live r hr).2.1

/-- **The precondition at the runtime that also owns `H`**, unmapped at the entry. -/
theorem WalkMemPre.holed (P : WalkMemPre K rt S σ plan prog x es stop bl tb m)
    (hH : ∀ p, H p → m.dmem.get? p = none) :
    WalkMemPre K (rt.holed H) S (σ.holed H) plan prog x es stop bl tb m :=
  { P with
    rt := P.rt.holed hH
    readsOk := fun p hp ↦
      let r := P.readsOk p hp
      ⟨r.1, RtState.holed_not_own hH r.2.1 r.1, r.2.2⟩
    empty := ⟨emptyGroupOk_holed hH P.empty.1, P.empty.2⟩
    live := P.live
    ro := fun r hr ↦
      let q := P.ro r hr
      ⟨q.1, q.2.1, q.2.2.1, fun i hi ↦ RtState.holed_not_own hH (q.2.2.2 i hi) (q.1 i hi)⟩
    consts := ⟨hintsConsts_holed hH P.consts.1, P.consts.2.1,
      constArea_holed hH P.consts.2.2.1 P.consts.2.1.1.1, P.consts.2.2.2⟩
    table := ⟨dlogTableAt_holed hH P.table.1, P.table.2⟩
    wOk := fun p hp ↦
      let w := P.wOk p hp
      ⟨RtState.holed_not_own hH w.1 (P.mappedW hp), w.2⟩
    errConsts := ⟨errConstsAt_holed hH P.errConsts.1, P.errConsts.2⟩ }

/-- **The return at the runtime that also owns `H`**: one at `rt`, `H` unmapped still. -/
theorem WalkMemRet.unholed (hH : ∀ p, H p → m.dmem.get? p = none)
    (h : WalkMemRet K (rt.holed H) S (σ.holed H) plan prog x es stop bl m m') :
    WalkMemRet K rt S σ plan prog x es stop bl m m' ∧ ∀ p, H p → m'.dmem.get? p = none := by
  obtain ⟨σ', bl', eb, tn, tb', hrt, hdf, hown, hls, hdj, hhd, htb, hres⟩ := h
  obtain ⟨hH', σ1, rfl, hrt1⟩ := hrt.unholed hH
  exact ⟨⟨σ1, bl', eb, tn, tb', hrt1, hdf,
    fun p hp ↦ RtState.unholed_src hH (hown p (Or.inl hp)), hls, hdj,
    fun b hb ↦ (hhd b hb).imp_right fun hd ↦ hd.unholed hH,
    fun tb ht ↦ (htb tb (dlogTableAt_holed hH ht)).imp_left dlogTableAt_unholed, hres⟩, hH'⟩

/-- **`walk::<Mem>`'s contract from its return at the runtimes that also own bytes of the hole.** -/
theorem WalkMemSpecIn.of_holed (h : ∀ H, (∀ p, H p → InHole p) → WalkMemRetSpecIn K (rt.holed H) S) :
    WalkMemSpecIn K rt S := by
  intro σ plan prog x es stop bl tb hin m P
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ plan prog x es stop bl tb hin m
    (P.holed hH)).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦ ⟨hpc, hsp, ?_⟩
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨hr, fun p hp hn ↦ Option.isNone_iff_eq_none.mpr
    (hH' p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)⟩

end

end

#guard_axioms WalkMemSpecIn.of_holed

end ProverX64V3Clmul.Execute.WalkMem
