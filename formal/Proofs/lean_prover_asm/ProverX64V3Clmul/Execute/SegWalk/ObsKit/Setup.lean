module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
public import ProverX64V3Clmul.Execute.SegWalk.Streams
import Mathlib.Tactic.IntervalCases

/-!
# A bit or limb hint's path to its loop (x86-64): the piece and its entry

The six bit and limb handlers (`PutEach`) start alike: the hint's fields, a cell's word read by an
inlined `Segment::observe`, the bits' base. Each runs that path as a piece of `PutKit`
(`PutKit.PCtx`) over the handler's own context `c`: its cell `t`, no word (`wordOf 0`), its own
ghosts the loop's locals and the hint's fields (`obsEx`). The hint's fields are a list `fs` of
`(offset, bytes, value)`: the `i`-th is ghost `60 + i`, read from the hint (region 2, ghost 50).

- `rsH`, `frameWords`, `segWords`, `hintWords` (`ObsKit.Cuts`): the entry's regions and words;
- `X`, `obsEx`: the piece; `OPre`: the handler's precondition, the other copies of the program and
  the pc (`HintLocals2`), the hint's fields;
- `OGh`: the piece's own ghosts from the kit's (`Gh`);
- `entry_at`: the handler's entry is at an entry cut of this shape (`EntryShape`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_hint apart_shrink)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk regions_rs base_rs aligned)
open ProverAsm.Model.Execute (wordOf)

@[expose] public section

/-- **The piece's own ghosts**: the hint (`50`), `fp` (`55`), the program (`56`), the pc (`57`), the
next segment's first frame (`58`, `59`), the hint's fields (from `60`). -/
def obsEx (c : HCtx) (fs : List (Nat × Nat × Nat)) : List (Nat × BitVec 64) :=
  [(50, c.q), (55, BitVec.ofNat 64 c.fp), (56, BitVec.ofNat 64 c.prog), (57, BitVec.ofNat 64 c.pc),
    (58, BitVec.ofNat 64 c.s.seg.next.1), (59, BitVec.ofNat 64 c.s.seg.next.2)] ++
    (List.range fs.length).map fun i ↦ (60 + i, BitVec.ofNat 64 (fs.getD i (0, 0, 0)).2.2)

/-- **The piece**: the handler's context, the cell `t`, no word, its own ghosts. -/
def X (c : HCtx) (t : Nat) (fs : List (Nat × Nat × Nat)) : PCtx := ⟨c, t, wordOf 0, obsEx c fs⟩

/-- **The handler's precondition on its path to the loop**: `HandlerPre`, the other copies of the
program and the pc, the hint's fields (each at most 8 bytes, within its first `n` bytes). -/
structure OPre [Kraken.Labels] (c : HCtx) (n : Nat) (fs : List (Nat × Nat × Nat)) : Prop
    extends HandlerPre c where
  locals2 : HintLocals2 c.m0.dmem c.R c.prog c.pc
  fields : ∀ f ∈ fs, WordAt c.m0.dmem (c.q + BitVec.ofNat 64 f.1) f.2.1 f.2.2 ∧ f.2.1 ≤ 8 ∧
    f.1 + f.2.1 ≤ n
  nLe : n ≤ hintBytes

/-- **The piece's own ghosts** among a cut's. -/
structure OGh (c : HCtx) (fs : List (Nat × Nat × Nat)) (g : Nat → BitVec 64) : Prop where
  q : g 50 = c.q
  fp : g 55 = BitVec.ofNat 64 c.fp
  prog : g 56 = BitVec.ofNat 64 c.prog
  pc : g 57 = BitVec.ofNat 64 c.pc
  next1 : g 58 = BitVec.ofNat 64 c.s.seg.next.1
  next2 : g 59 = BitVec.ofNat 64 c.s.seg.next.2
  field : ∀ i (hi : i < fs.length), g (60 + i) = BitVec.ofNat 64 fs[i].2.2

/-- At the entry: the kit's facts on the entry's machine, the frame ranges `fr` the handler
writes. -/
def PE [Kraken.Labels] (c : HCtx) (t : Nat) (fs : List (Nat × Nat × Nat)) (fr : List (Nat × Nat)) :
    (Nat → BitVec 64) → MachineData → Prop :=
  PF (X c t fs) fr c.s fun _ ↦ True

/-- **An entry cut**: the frame, the segment and the hint's `n` bytes (read-only); RSP the frame,
RDI the hint, R10 the segment, R15 kept; the loop's locals, the segment's words, the hint's
fields; the bounds 16-aligned frame words `os`; no alias, nothing born. -/
structure EntryShape (E : Cut2) (n : Nat) (fs : List (Nat × Nat × Nat)) (os : List Nat) : Prop where
  rs : E.rs = rsH n
  regs : E.regs = [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0), (.r15, .var 15)]
  words : E.words = frameWords ++ segWords ++ hintWords fs
  aliases : E.aliases = []
  labels : E.labels = []
  vregs : E.vregs = []
  bounds : E.bounds = aligned os
  born : E.born = []
  ro : E.ro = [2]

end

public section

variable {c : HCtx} {t : Nat} {fs : List (Nat × Nat × Nat)}

theorem getD_lt {α : Type} {l : List α} {i : Nat} (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- In a list with distinct keys, a member's key looks up its value. -/
theorem lookup_of_nodup {β : Type} {l : List (Nat × β)} (hn : (l.map Prod.fst).Nodup)
    {p : Nat × β} (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [List.lookup]
    · have hne : (p.1 == a.1) = false :=
        beq_eq_false_iff_ne.2 fun h ↦ hn.1 (h ▸ List.mem_map_of_mem hp)
      simp only [List.lookup, hne, ih hn.2 hp]

theorem X_exOk : ExOk (X c t fs) := by
  have hnd : ((obsEx c fs).map Prod.fst).Nodup := by
    simp only [obsEx, List.map_append, List.map_cons, List.map_nil, List.map_map]
    refine List.nodup_append.2 ⟨by decide, (List.nodup_range).map (fun a b h ↦ by
      simpa using h), fun a ha b hb ↦ ?_⟩
    simp only [List.mem_map, List.mem_range, Function.comp] at hb
    obtain ⟨i, -, rfl⟩ := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  intro p hp
  refine ⟨?_, lookup_of_nodup hnd hp⟩
  simp only [X, obsEx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩ <;> dsimp only <;> omega

/-- **The piece's own ghosts**, from the kit's. -/
theorem ogh {g : Nat → BitVec 64} (hg : Gh (X c t fs) g) : OGh c fs g := by
  have e : ∀ p ∈ obsEx c fs, g p.1 = p.2 := fun p hp ↦ hg.ex p hp
  simp only [obsEx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at e
  refine ⟨e _ (.inl (.inl rfl)), e _ (.inl (.inr (.inl rfl))), e _ (.inl (.inr (.inr (.inl rfl)))),
    e _ (.inl (.inr (.inr (.inr (.inl rfl))))), e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),
    e _ (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))), fun i hi ↦ ?_⟩
  have := e _ (.inr ⟨i, hi, rfl⟩)
  rwa [getD_lt _ hi] at this

variable [Host] {k : Nat}

/-- An entry cut's region 2 is the hint. -/
theorem base_hint {B : Cut2} {n : Nat} (hrs : B.rs = rsH n) {g : Nat → BitVec 64}
    {d : MachineData} : (B.envAt k g d).base 2 = g 50 := by
  simp [Env.base, regions_rs (k := k) (B := B) (rest := [(50, n)]) (hrs.trans rfl)]

variable {n : Nat} {os : List Nat} {E : Cut2}

/-- **The entry's state matches an entry cut.** -/
theorem entry_match (H : OPre c n fs) (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (SE : EntryShape E n fs os) : Match (E.envAt k (gE (X c t fs)) c.m0) E.S c.m0 := by
  have hg : Gh (X c t fs) (gE (X c t fs)) := PutKit.gE_gh H.toHFrame X_exOk
  have ho := ogh hg
  have hS := H.on.held.full
  have L := H.locals
  have L2 := H.locals2
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := E) (rest := [(50, n)]) (SE.rs.trans rfl)
    (g := gE (X c t fs)) (d := c.m0)
  have b2 := base_hint (k := k) (B := E) SE.rs (g := gE (X c t fs)) (d := c.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  rw [ho.q] at b2
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun p hp ↦ by rw [SE.labels] at hp; cases hp)
    (fun p hp ↦ by rw [SE.aliases] at hp; cases hp) (fun p hp ↦ by rw [SE.vregs] at hp; cases hp)
    (fun p hp ↦ ?_)
  · rw [SE.regs] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf c.m0 = (E.envAt k _ c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = (E.envAt k _ c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, H.rdi]; exact (BitVec.add_zero _).symm
    · show reg c.m0 .r10 = (E.envAt k _ c.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, H.r10]; exact (BitVec.add_zero _).symm
    · exact ((PutKit.gE_fixed (X := X c t fs)).regs .r15).symm
  · rw [SE.words] at hw
    change c.m0.dmem.get? ((E.envAt k _ c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (E.envAt k _ c.m0)) i)
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · simp only [frameWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
      · rw [b0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
        show ((E.envAt k _ c.m0).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW H.hintW) (by show (gE _ 50).toNat = _; rw [ho.q])
          i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW L.fpW)
          (by show (gE _ 55).toNat = _; rw [ho.fp]
              exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW L.progW)
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW L.pcW)
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW L2.progW)
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW L2.pcW)
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
    · simp only [segWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;>
        rw [b1]
      · exact known_of_wordAt hS.seg.own.1
          (by show (gE _ 40).toNat = _; rw [hg.own0]
              exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
      · exact known_of_wordAt hS.seg.own.2.1
          (by show (gE _ 41).toNat = _; rw [hg.own1]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
      · exact known_of_wordAt hS.seg.own.2.2.1
          (by show (gE _ 42).toNat = _; rw [hg.own2]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
      · exact known_of_wordAt hS.seg.own.2.2.2
          (by show (gE _ 43).toNat = _; rw [hg.own3]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
      · exact known_of_wordAt hS.pages.1 (by show (gE _ 45).toNat = _; rw [hg.pgt]; rfl) i hi
      · exact known_of_wordAt hS.pages.2
          (by show (gE _ 46).toNat = _; rw [hg.n]
              exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
      · exact known_of_wordAt hS.seg.next.1
          (by show (gE _ 58).toNat = _; rw [ho.next1]
              exact toNat_ofNat_of_wordAt hS.seg.next.1 (by decide)) i hi
      · exact known_of_wordAt hS.seg.next.2
          (by show (gE _ 59).toNat = _; rw [ho.next2]
              exact toNat_ofNat_of_wordAt hS.seg.next.2 (by decide)) i hi
    · simp only [hintWords, List.mem_map, List.mem_range] at hw
      obtain ⟨j, hj', rfl⟩ := hw
      obtain ⟨hwf, hle, -⟩ := H.fields fs[j] (List.getElem_mem hj')
      simp only [getD_lt _ hj'] at hi ⊢
      rw [b2]
      exact known_of_wordAt hwf
        (by show (gE _ (60 + j)).toNat = _; rw [ho.field j hj']
            exact toNat_ofNat_of_wordAt hwf hle) i hi
  · rw [SE.bounds] at hp
    exact PutKit.bounds_ok H.align b0 hos p hp

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : OPre c n fs) (SE : EntryShape E n fs os) :
    (E.envAt k (gE (X c t fs)) c.m0).WFRo := by
  have hg : Gh (X c t fs) (gE (X c t fs)) := PutKit.gE_gh H.toHFrame X_exOk
  have ho := ogh hg
  have hn := H.nLe
  have hreg := regions_rs (k := k) (B := E) (rest := [(50, n)]) (SE.rs.trans rfl) (g := gE (X c t fs))
    (d := c.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, ho.q] at hreg
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := (apart_shrink H.hint.frame (n' := n) hn).symm
  have A12 := (apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self) (n' := n) hn).symm
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩,
      ⟨fun i hi ↦ H.hint.mapped i (by omega), by simp only [NoWrap] at *; omega⟩, trivial⟩) ?_
  intro r r' b b' m m' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (E.envAt k (gE (X c t fs)) c.m0).roRegions = [2] := by
    show E.ro = _; exact SE.ro
  rw [hro] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact A01 | exact A02 | exact A12 | exact A01.symm

/-- **The handler's entry is at an entry cut**, with the kit's facts. -/
theorem entry_at (H : OPre c n fs) (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (SE : EntryShape E n fs os) {fr : List (Nat × Nat)} :
    At2 k c.m0 8 (Out c) NoH E (PE c t fs fr) (gE (X c t fs)) ⟨c.m0, Host.addrOf (k + E.i)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed (X := X c t fs)
  wf := entry_wf H SE
  m := entry_match H hos SE
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b m hr _ := by
    have hg : Gh (X c t fs) (gE (X c t fs)) := PutKit.gE_gh H.toHFrame X_exOk
    have hreg := regions_rs (k := k) (B := E) (rest := [(50, n)]) (SE.rs.trans rfl) (g := gE (X c t fs))
      (d := c.m0)
    rw [hg.base, hg.sa] at hreg
    simp only [List.map_cons, List.map_nil, (ogh hg).q] at hreg
    have hr' : (E.envAt k (gE (X c t fs)) c.m0).regions[r]? = some (b, m) := hr
    rw [hreg] at hr'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact fun i hi ↦ out_hint H.toHandlerPre i (by have := H.nLe; omega)
  born r hr := by rw [show E.born = [] from SE.born] at hr; cases hr
  p := ⟨PutKit.gE_gh H.toHFrame X_exOk, H.on.df.df, PutKit.stepped_refl H.toHFrame⟩

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
