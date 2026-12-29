module

public import ProverAsm.Layout.X64.Build.Kit
public import ProverX64V3Clmul.Runtime.HoleDispatch
import ProverAsm.Heavy

/-!
# The build leaves the hole alone

`BuildPost` states `HoleKept`; `BuildPostRt` is the rest of it. The build's cuts do not carry `HoleKept`. This module
gets it from the runtime: at `holeRt rt m.dmem`, the runtime that also owns the hole's bytes unmapped at the start `m`
(`ProverX64V3Clmul.Runtime.HoleRt`), the runtime's invariant at the end says that they are still unmapped.

- `args_only_mapped`: the arguments are determined by the bytes of `inputs` that are data memory, as they are stated
  by bytes that hold a value (`Sub`);
- `buildPre_hole`: the start's state at `rt` is one at `holeRt rt m.dmem`;
- `buildPost_unhole`: the end's `BuildPostRt` there is `BuildPost` at `rt`;
- `build_hole`: so the fragment's contract with `BuildPostRt` at each runtime of this form gives it with `BuildPost`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Build.X64
open ProverAsm.Statement (vtableRegions)
open ProverX64V3Clmul.Runtime

@[expose] public section

/-! ## The arguments in more memory -/

/-- Each byte of `d` has its value in `d'`, which may hold more. -/
def Sub (d d' : DataMem) : Prop := ∀ p v, d.get? p = some v → d'.get? p = some v

section
variable {d d' : DataMem} (h : Sub d d')
include h

theorem bytes_sub {a : BitVec 64} {bs : List UInt8} (hb : BytesAt d a bs) : BytesAt d' a bs :=
  fun i hi ↦ h _ _ (hb i hi)

theorem mapped_sub {a : BitVec 64} {n : Nat} (hm : Mapped d a n) : Mapped d' a n := fun i hi ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [h _ _ hv]
  rfl

theorem word_sub {a : BitVec 64} {n v : Nat} (hw : ProverAsm.Runtime.WordAt d a n v) :
    ProverAsm.Runtime.WordAt d' a n v := hw.of_agree fun i hi ↦ by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hw.1 i hi)
  rw [h _ _ hb, hb]

theorem usize_sub {a : BitVec 64} {n : Nat} (hu : UsizeAt d a n) : UsizeAt d' a n := ⟨hu.1, bytes_sub h hu.2⟩

theorem vec_sub {a p : BitVec 64} {n : Nat} (hv : VecAt d a p n) : VecAt d' a p n := by
  obtain ⟨cap, h1, h2, h3, h4⟩ := hv
  exact ⟨cap, usize_sub h h1, usize_sub h h2, usize_sub h h3, h4⟩

theorem cells_sub {a buf : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory} {pages : Nat → BitVec 64}
    (hc : CellsAt d a mem pages buf) : CellsAt d' a mem pages buf := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  exact ⟨h1, usize_sub h h2, vec_sub h h3, h4, fun p hp ↦
    let ⟨a1, a2, a0, a3, a4⟩ := h5 p hp
    ⟨a1, usize_sub h a2, a0, a3, fun i hi ↦ ⟨bytes_sub h (a4 i hi).1, word_sub h (a4 i hi).2⟩⟩⟩

theorem rows_sub {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {a : BitVec 64} {rows : Array α}
    (hr : ∀ a x, rowAt d a x → rowAt d' a x) (hc : RowsAt size rowAt d a rows) : RowsAt size rowAt d' a rows := by
  obtain ⟨h1, h2, cp, nc, h3, h4⟩ := hc
  refine ⟨h1, usize_sub h h2, cp, nc, vec_sub h h3, fun i hi ↦ ?_⟩
  obtain ⟨a1, a2, p, len, a3, a4, a5, a6⟩ := h4 i hi
  exact ⟨a1, a2, p, len, vec_sub h a3, a4, a5, hr _ _ a6⟩

theorem trace_sub {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat}
    (ht : TraceAt d a tr bc n) : TraceAt d' a tr bc n := by
  have hx : ∀ a r, XrowAt d a r → XrowAt d' a r := fun _ _ ⟨a1, a2, a3, a4, a5, a6⟩ ↦
    ⟨word_sub h a1, word_sub h a2, word_sub h a3, word_sub h a4, word_sub h a5, word_sub h a6⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3⟩, h7⟩, h8⟩ := ht
  exact ⟨rows_sub h hx h0, rows_sub h hx h1,
    rows_sub h (fun _ _ ⟨a1, a2, a3, a4⟩ ↦ ⟨word_sub h a1, word_sub h a2, word_sub h a3, word_sub h a4⟩) h2,
    rows_sub h (fun _ _ ⟨a1, a2, a3, a4, a5, a6⟩ ↦
      ⟨word_sub h a1, word_sub h a2, word_sub h a3, word_sub h a4, word_sub h a5, word_sub h a6⟩) h3,
    rows_sub h (fun _ _ ⟨a1, a2, a3, a4, a5, a6⟩ ↦
      ⟨word_sub h a1, word_sub h a2, word_sub h a3, word_sub h a4, word_sub h a5, word_sub h a6⟩) h4,
    rows_sub h (fun _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ↦ ⟨a1, fun j hj ↦ word_sub h (a2 j hj), a3,
      fun j hj ↦ word_sub h (a4 j hj), word_sub h a5, word_sub h a6, word_sub h a7, word_sub h a8⟩) h5,
    ⟨p, ⟨cap, usize_sub h c0, usize_sub h c1, usize_sub h c2, c3⟩, fun i hi ↦ word_sub h (h7 i hi)⟩, usize_sub h h8⟩

theorem op_sub {a : BitVec 64} {op : ProverAsm.Model.Witness.Tables.Op} (ho : OpAt d a op) : OpAt d' a op := by
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨mapped_sub h h1, h2, ?_⟩
  cases op with
  | xor => exact ⟨bytes_sub h h3.1, word_sub h h3.2.1, word_sub h h3.2.2.1, word_sub h h3.2.2.2⟩
  | mul => exact ⟨bytes_sub h h3.1, word_sub h h3.2.1, word_sub h h3.2.2.1, word_sub h h3.2.2.2⟩
  | set => exact ⟨bytes_sub h h3.1, word_sub h h3.2.1, bytes_sub h h3.2.2⟩
  | deref => exact ⟨bytes_sub h h3.1, word_sub h h3.2.1, word_sub h h3.2.2.1, word_sub h h3.2.2.2⟩
  | jump => exact ⟨bytes_sub h h3.1, word_sub h h3.2.1, word_sub h h3.2.2.1, word_sub h h3.2.2.2⟩
  | keccak mm tail b8 cap out x flags =>
    obtain ⟨a1, ⟨a2, a3⟩, a4, a5, a6, a7, a8, a9⟩ := h3
    refine ⟨bytes_sub h a1, ⟨bytes_sub h a2, ?_⟩, fun j ↦ word_sub h (a4 j), word_sub h a5, word_sub h a6,
      word_sub h a7, word_sub h a8, fun j ↦ word_sub h (a9 j)⟩
    cases hp : flags.place <;> rw [hp] at a3 <;> exact bytes_sub h a3

end

mutual

theorem coord_sub {d d' : DataMem} (h : Sub d d') {a : BitVec 64} : ∀ {c : ProverAsm.Model.Layout.Coord},
    LCoordAt d a c → LCoordAt d' a c
  | .const _, hc => by simp only [LCoordAt] at hc ⊢; exact ⟨usize_sub h hc.1, bytes_sub h hc.2⟩
  | .col _, hc => by simp only [LCoordAt] at hc ⊢; exact ⟨usize_sub h hc.1, usize_sub h hc.2⟩
  | .scaled _ _, hc => by
    simp only [LCoordAt] at hc ⊢; exact ⟨usize_sub h hc.1, usize_sub h hc.2.1, bytes_sub h hc.2.2⟩
  | .prod _ _ _, hc => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usize_sub h hc.1, usize_sub h hc.2.1, usize_sub h hc.2.2.1, bytes_sub h hc.2.2.2⟩
  | .index, hc => by simp only [LCoordAt] at hc ⊢; exact usize_sub h hc
  | .pub _, hc => by simp only [LCoordAt] at hc ⊢; exact ⟨usize_sub h hc.1, usize_sub h hc.2⟩
  | .sum _, hc => by
    simp only [LCoordAt] at hc ⊢
    obtain ⟨h1, p, h2, h3⟩ := hc
    exact ⟨usize_sub h h1, p, vec_sub h h2, coords_sub h h3⟩

theorem coords_sub {d d' : DataMem} (h : Sub d d') {p : BitVec 64} : ∀ {cs : List ProverAsm.Model.Layout.Coord},
    LCoordsAt d p cs → LCoordsAt d' p cs
  | [], _ => by simp only [LCoordsAt]
  | _ :: _, hc => by simp only [LCoordsAt] at hc ⊢; exact ⟨coord_sub h hc.1, coords_sub h hc.2⟩

end

section
variable {d d' : DataMem} (h : Sub d d')
include h

theorem layout_sub {a : BitVec 64} {L : ProverAsm.Model.Layout.LayoutRs} (hl : LayoutAt d a L) : LayoutAt d' a L := by
  have hb : ∀ {a bs}, LBlocksVecAt d a bs → LBlocksVecAt d' a bs := fun ⟨p, h1, h2⟩ ↦ ⟨p, vec_sub h h1, fun i hi ↦
    let ⟨⟨q, a1, a2⟩, a3, a4⟩ := h2 i hi
    ⟨⟨q, vec_sub h a1, coords_sub h a2⟩, usize_sub h a3, usize_sub h a4⟩⟩
  obtain ⟨h1, h2, h3, ⟨p, h4, h5⟩, h6, h7, h8, h9⟩ := hl
  refine ⟨hb h1, hb h2, hb h3, ⟨p, vec_sub h h4, fun i hi ↦ ?_⟩, usize_sub h h6, usize_sub h h7,
    fun i hi ↦ usize_sub h (h8 i hi), fun i hi ↦ usize_sub h (h9 i hi)⟩
  have := h5 i hi
  cases hp : L.placements[i] <;> rw [hp] at this
  · exact usize_sub h this
  · exact ⟨usize_sub h this.1, usize_sub h this.2.1, usize_sub h this.2.2⟩

/-- **The arguments hold in more memory.** -/
theorem args_sub {a : BuildArgs} {loc : BuildLoc} {m : MachineData} (ha : a.At loc m d) : a.At loc m d' := by
  obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, ⟨p, p1, p2⟩, ⟨b1, b2⟩, c, l⟩ := ha
  exact ⟨⟨cells_sub h e1, usize_sub h e2, usize_sub h e3, usize_sub h e4, usize_sub h e5, trace_sub h e6,
    usize_sub h e7, usize_sub h e8⟩, ⟨p, vec_sub h p1, fun i hi ↦ op_sub h (p2 i hi)⟩,
    ⟨vec_sub h b1, fun x hx l hl ↦ word_sub h (b2 x hx l hl)⟩, usize_sub h c, layout_sub h l⟩

end

/-- The arguments with only the bytes of `inputs` that are data memory in `d`. -/
def _root_.ProverAsm.Contract.Layout.BuildArgs.mappedIn (a : BuildArgs) (d : DataMem) : BuildArgs :=
  { a with inputs := fun p ↦ a.inputs p ∧ (d.get? p).isSome }

/-- **The arguments are determined by the mapped bytes of `inputs`**: a memory that agrees with `m`'s on them has a
part that agrees with it on all of `inputs`. -/
theorem args_only_mapped {a : BuildArgs} {loc : BuildLoc} {m : MachineData}
    (h : ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d) {d : DataMem}
    (hd : ∀ p, (a.mappedIn m.dmem).inputs p → d.get? p = m.dmem.get? p) : a.At loc m d := by
  classical
  let e : DataMem := d.filter fun p _ ↦ decide (¬ (a.inputs p ∧ (m.dmem.get? p).isNone))
  have he : ∀ p, e.get? p = (d.get? p).filter fun _ ↦ decide (¬ (a.inputs p ∧ (m.dmem.get? p).isNone)) := fun p ↦ by
    simp only [e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter']
  refine args_sub (d := e) (fun p v hv ↦ ?_) (h e fun p hp ↦ ?_)
  · rw [he] at hv
    exact (Option.filter_eq_some_iff.mp hv).1
  · rw [he]
    by_cases hm : (m.dmem.get? p).isNone
    · rw [Option.isNone_iff_eq_none.mp hm]
      cases d.get? p <;> simp [hp]
    · have hs : (m.dmem.get? p).isSome := by simpa [Option.isSome_iff_ne_none] using hm
      rw [hd p ⟨hp, hs⟩]
      cases hv : m.dmem.get? p with
      | none => rfl
      | some v => simp

/-! ## The start and the end -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m m' : MachineData}

/-- `RegionsRo` with the hole owned: the regions and the tables are data memory. -/
theorem regionsRo_hole {rs ts : List (BitVec 64 × Nat)} (h : RegionsRo σ m S rs ts)
    (hr : ∀ r ∈ rs, Mapped m.dmem r.1 r.2)
    (ht : ∀ t ∈ ts, Mapped m.dmem t.1 t.2) {d0 : DataMem} (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    RegionsRo (withHole σ d0) m S rs ts :=
  ⟨regions_hole h.1 hr hn, fun t htm ↦ ⟨(h.2.1 t htm).1, fun i hi ↦ not_own_withHole hn (ht t htm i hi)
      ((h.2.1 t htm).2.1 i hi),
    (h.2.1 t htm).2.2⟩, h.2.2⟩

/-- `PoolAtStart` with the hole owned. -/
theorem poolAtStart_hole {cold : Option Nat} {d d0 : DataMem} (h : PoolAtStart cold σ T pool wp cell sc d)
    (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) : PoolAtStart cold (withHole σ d0) T pool wp cell sc d := by
  cases cold with
  | none => exact poolReady_hole h hn
  | some n =>
    obtain ⟨rfl, h1, h2, h3, h4⟩ := h
    exact ⟨rfl, h1, h2, tlsScratch_hole h3 hn, h4⟩

/-- What a dispatch reads and the threads use is data memory at the start. -/
theorem poolBytes_start {cold : Option Nat} (hr : RtPre rt S σ m) (h : PoolAtStart cold σ T pool wp cell sc m.dmem)
    (hs : StartReady σ T sc.tbs m.dmem) :
    ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → (m.dmem.get? q).isSome := fun q hq ↦
        by
  cases cold with
  | none => exact poolBytes_mapped_of h hr.2.2.1.2.2 hs q hq
  | some n =>
    have n2 : ¬ 2 ≤ T := fun hT ↦ nomatch h.two hT
    rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq | hq⟩ | hq
    · exact absurd hq.1 n2
    · exact BarFix.mapped (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo) hq
    · exact BarFix.mapped h.mapped hq
    · exact BarFix.mapped h.2.2.1.1 hq
    · exact BarFix.mapped h.noPanic.1 hq
    · exact absurd hq.1 n2
    · exact (h.tlsByte hi (.inr (.inl hq))).1
    · exact absurd hq.1 n2

/-- **The start's state with the hole owned.** -/
theorem buildPre_hole {cold : Option Nat} (hS : 8 ≤ S) (h : BuildPreAt cold rt S σ T pool wp cell tb sc loc a m) :
    BuildPreAt cold (holeRt rt m.dmem) S (withHole σ m.dmem) T pool wp cell tb sc loc (a.mappedIn m.dmem) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46,
    h47, h48, h49, h50, h51⟩ := h
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  refine ⟨h1, h2, fragmentFrame_hole h3 hS h4 (poolBytes_start h4 h5 h3.2.2.2.2.1.2.2.2.2.2) hn, rtPre_withHole h4,
      poolAtStart_hole h5 hn, h6, h7, h8, h9, h10,
    fun hL d hd ↦ args_only_mapped (h11 hL) hd, fun p hp ↦ ⟨not_own_withHole hn hp.2 (h12 p hp.1).1, (h12 p hp.1).2⟩,
        h13,
    regionsRo_hole h14 (fun r hr ↦ ?_) (fun t ht ↦ (h29 t ?_).1) hn, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    ⟨fun i hi ↦ not_own_withHole hn (h25.2.1 i hi)
        (h25.1 i hi), h25.2⟩, h26, h27, h28, rodataSafe_hole h29 hn, h30, h31,
    h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46,
    fun p hp ↦ ⟨⟨(h47 p hp).1, mapped_byte h45 hp⟩, (h47 p hp).2⟩, h48, h49,
    fun d w hd hw ↦ h50 d w (fun p hp hm ↦ hd p ⟨hp, hm⟩ hm) hw, h51⟩
  · have blk : ∀ b ∈ a.taken ++ traceBlocks m.dmem (off (loc.exec m) 56), Mapped m.dmem b.1 b.2 := fun b hb ↦
      (h4.2.2.1.2.2 b (h13 b hb)).1
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨he, ⟨pb, hv, ho⟩, hb, -⟩ := h10
          simp only [buildReads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact execAt_mapped he
          · exact hb.1
          · exact vecAt_mapped hv
          · exact instrs_mapped ⟨pb, hv, ho⟩
          · exact h9.1
        · exact blk r (List.mem_append_left _ hr)
      · exact blk r (List.mem_append_right _ hr)
    · refine (h29 r ?_).1
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
      · rw [List.mem_singleton.mp hr]
        exact List.mem_append_right _ List.mem_cons_self
  · rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (List.mem_append_left _ ht)
    · rw [List.mem_singleton.mp ht]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The end's result at `rt`, the hole left alone**, from the one with the hole owned. -/
theorem buildPost_unhole
    (h : BuildPostRt (holeRt rt m.dmem) S (withHole σ m.dmem) T pool wp cell tb sc loc (a.mappedIn m.dmem) m m') :
    BuildPost rt S σ T pool wp cell tb sc loc a m m' := by
  obtain ⟨σ', chunk, h1, h2, h3, h4, h5, ⟨lines', h6, h16⟩, h7, h8, h9, h10, h11, h12, h12', hmv, h13, h14, h15⟩ := h
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  obtain ⟨σ1, rfl, h6, hn'⟩ := dispatchRt_unhole h6 hn
  exact ⟨⟨σ1, chunk, h1, h2, h3, h4, h5, ⟨lines', h6, h16⟩,
      fun q hq hm ↦ h7 q (fun hx ↦ hq (hx.imp_left (rtMem_hole hn).mp)) hm, h8,
    ⟨fun i hi ↦ not_own_of_withHole (h9.1 i hi), h9.2⟩,
    fun q hq ↦ h10 q fun hx ↦ hq (hx.imp_left (dispatchMem_unhole hn)),
    fun b hb ↦ ⟨handed_unhole hn (h11 b hb).1, (h11 b hb).2⟩, h12, h12', hmv, h13, regions_unhole h14, h15⟩,
    fun q hq hu ↦ hn' q ⟨hq, hu⟩⟩

end

/-- **The build leaves the hole alone**: its contract with `BuildPostRt` at the runtimes that own the hole's unmapped
bytes gives the one with `BuildPost` at `rt`. -/
theorem build_hole [Host] {rt : Runtime} {S : Nat} (hS : 8 ≤ S) {start stop : Int64} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc}
    (σ : RtState) (a : BuildArgs) (h : ∀ d0 σ' a', a'.layout = a.layout → (a.LanesHeld → a'.LanesHeld) →
      FragmentOrStop start stop (BuildPreAt .none (holeRt rt d0) S σ' T pool wp cell tb sc loc a')
        (BuildPostRt (holeRt rt d0) S σ' T pool wp cell tb sc loc a')) :
    FragmentOrStop start stop (BuildPreAt .none rt S σ T pool wp cell tb sc loc a)
      (BuildPost rt S σ T pool wp cell tb sc loc a) := fun m hm ↦
  (h m.dmem _ (a.mappedIn m.dmem) rfl id m (buildPre_hole hS hm)).mono fun _ hst ↦
    hst.imp_left fun ⟨hpc, hq⟩ ↦ ⟨hpc, buildPost_unhole hq⟩

end

#guard_axioms args_only_mapped
#guard_axioms buildPre_hole
#guard_axioms buildPost_unhole
#guard_axioms build_hole

end ProverAsm.Layout.X64.Build
